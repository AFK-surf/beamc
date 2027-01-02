//! Downward-growing, non-moving BEAM frames in Wasm linear memory.

use crate::heap::OwnedTerm;
use crate::process::{from_ctx, PendingExit, Process, ProcessCtx};
use crate::{scheduler, Eterm};
use beamc_core::abi;
use beamc_wasm_abi::{ChunkLink, FrameHeader, SITE_CHUNK_LINK, SITE_ROOT};
use core::alloc::Layout;
use core::mem::{align_of, size_of};
use core::ops::Range;
use core::ptr::NonNull;
use std::alloc::{alloc, dealloc};

const LINK_BYTES: usize = size_of::<ChunkLink>();
const ALIGN: usize = align_of::<u64>();
const STACK_INITIAL: usize = 2048;
const MAX_STACK_BYTES: usize = 64 << 20;
const MAX_SPARE_BYTES: usize = 16 << 10;

struct Chunk {
    ptr: NonNull<u8>,
    layout: Layout,
    /// Frame bytes in all older chunks, excluding unused space and links.
    below: usize,
}

// A chunk exclusively owns its allocation. Moving it between process owners
// does not change the address of any initialized frame.
unsafe impl Send for Chunk {}

impl Chunk {
    /// `None` only for a size no layout can have: memory that is not there ends the instance.
    fn allocate(bytes: usize) -> Option<Self> {
        let layout = Layout::from_size_align(bytes, ALIGN).ok()?;
        let ptr = NonNull::new(unsafe { alloc(layout) })
            .unwrap_or_else(|| crate::fatal::out_of_memory(bytes));
        Some(Self { ptr, layout, below: 0 })
    }

    fn bytes(&self) -> usize {
        self.layout.size()
    }

    fn bounds(&self) -> Range<usize> {
        let start = self.ptr.as_ptr() as usize;
        start..start + self.bytes()
    }

    fn link_sp(&self) -> usize {
        self.bounds().end - LINK_BYTES
    }
}

impl Drop for Chunk {
    fn drop(&mut self) {
        unsafe { dealloc(self.ptr.as_ptr(), self.layout) };
    }
}

/// Process-owned chunks, with the current chunk at the end and at most one
/// spare allocation of at most `MAX_SPARE_BYTES`. Every chunk owns its bytes
/// for the entire frame lifetime.
pub struct Stack {
    pub lo: usize,
    pub hi: usize,
    chunks: Vec<Chunk>,
    spare: Option<Chunk>,
    active_bytes: usize,
    max_bytes: usize,
    minimal_chunks: bool,
    retired_chunks: u64,
}

impl Stack {
    pub fn new(reserve: usize) -> Self {
        let minimal_chunks = crate::wasm::stress_stack();
        let initial = if minimal_chunks {
            LINK_BYTES
        } else {
            STACK_INITIAL
        };
        let chunk =
            Chunk::allocate(initial).unwrap_or_else(|| crate::fatal::out_of_memory(initial));
        let bounds = chunk.bounds();
        Self {
            lo: bounds.start,
            hi: bounds.end,
            chunks: vec![chunk],
            spare: None,
            active_bytes: initial,
            max_bytes: reserve.clamp(STACK_INITIAL, MAX_STACK_BYTES) & !(ALIGN - 1),
            minimal_chunks,
            retired_chunks: 0,
        }
    }

    pub(crate) fn allocated_bytes(&self) -> usize {
        self.active_bytes + self.spare.as_ref().map_or(0, Chunk::bytes)
    }

    pub(crate) fn live_bytes(&self, sp: usize) -> usize {
        let Some(chunk) = self.chunks.last() else { return 0 };
        let end = chunk.link_sp();
        if sp < chunk.bounds().start || sp > end || !sp.is_multiple_of(ALIGN) {
            return 0;
        }
        chunk.below + (end - sp)
    }

    pub(crate) fn chunk_bounds(&self) -> impl DoubleEndedIterator<Item = Range<usize>> + '_ {
        self.chunks.iter().map(Chunk::bounds)
    }

    /// Helpers returning BLOCK must keep every active chunk in place until
    /// the compiled call unwinds to run_slice. A retired chunk may contain
    /// the frame into which a suspended direct caller still has to spill.
    pub(crate) fn retired_chunks(&self) -> u64 {
        self.retired_chunks
    }

    pub(crate) fn contains_frame(&self, sp: usize) -> bool {
        self.current().bounds().contains(&sp) && sp.is_multiple_of(ALIGN)
    }

    /// Only called by the exit state machine after the process stopped.
    pub(crate) fn release_chunk(&mut self) -> bool {
        let released = self.chunks.pop().is_some();
        self.retired_chunks += u64::from(released);
        released
    }

    fn current(&self) -> &Chunk {
        self.chunks.last().expect("Wasm stack has a root chunk")
    }

    fn grow(
        &mut self,
        sp: usize,
        need: usize,
        link_cont: u32,
        replace_empty: bool,
    ) -> Option<usize> {
        let current = self.current();
        let bounds = current.bounds();
        if !bounds.contains(&sp)
            || !sp.is_multiple_of(ALIGN)
            || need == 0
            || !need.is_multiple_of(ALIGN)
        {
            return None;
        }
        let min_size = need.checked_add(LINK_BYTES)?;
        let replacing = replace_empty && self.chunks.len() > 1 && sp == current.link_sp();
        let active_without_top = if replacing {
            self.active_bytes - current.bytes()
        } else {
            self.active_bytes
        };
        let limit = self.max_bytes - active_without_top;
        if min_size > limit {
            return None;
        }
        let link = if replacing {
            let link = unsafe { (sp as *const ChunkLink).read() };
            assert_eq!(link.header.continuation, link_cont);
            link
        } else {
            ChunkLink {
                header: FrameHeader {
                    continuation: link_cont,
                    site: SITE_CHUNK_LINK,
                },
                prev_sp: sp as u32,
                reserved: 0,
            }
        };
        let preferred = if self.minimal_chunks {
            min_size
        } else {
            current.bytes().saturating_mul(2).max(min_size).min(limit)
        };
        let below = if replacing { current.below } else { self.live_bytes(sp) };
        if !replacing {
            self.chunks.try_reserve(1).ok()?;
        }
        let mut chunk = match self.spare.take() {
            Some(chunk)
                if chunk.bytes() >= min_size
                    && chunk.bytes() <= limit
                    && (!self.minimal_chunks || chunk.bytes() == min_size) =>
            {
                chunk
            }
            other => {
                drop(other);
                if !crate::scope::has_room(preferred) {
                    return None;
                }
                Chunk::allocate(preferred)?
            }
        };
        chunk.below = below;
        // Preserve the old frame until allocation succeeds. Empty top chunks
        // never accumulate when unequal-size frames tail-call one another.
        if replacing {
            self.chunks.pop();
            self.retired_chunks += 1;
        }
        let link_sp = chunk.link_sp();
        unsafe { (link_sp as *mut ChunkLink).write(link) };
        self.active_bytes = active_without_top + chunk.bytes();
        self.chunks.push(chunk);
        Some(link_sp - need)
    }

    fn shrink(&mut self, sp: usize) -> Option<u32> {
        if self.chunks.len() < 2 || sp != self.current().link_sp() {
            return None;
        }
        let link = unsafe { (sp as *const ChunkLink).read() };
        let chunk = self.chunks.pop().expect("Wasm stack link has a chunk");
        self.retired_chunks += 1;
        self.active_bytes -= chunk.bytes();
        if chunk.bytes() <= MAX_SPARE_BYTES {
            self.spare = Some(chunk);
        }
        Some(link.prev_sp)
    }
}

fn publish_bounds(p: &mut Process) {
    let bounds = p
        .stack
        .as_ref()
        .expect("compiled process stack")
        .current()
        .bounds();
    p.set_stack_lo(bounds.start);
    p.set_stack_hi(bounds.end);
    p.ctx.set_stack_limit(bounds.start as *mut u64);
}

pub(crate) fn bind_root(p: &mut Process, continuation: u32) -> u32 {
    let stack = p.stack.as_ref().expect("compiled process stack");
    assert_eq!(stack.chunks.len(), 1);
    let sp = stack.current().link_sp();
    unsafe {
        (sp as *mut FrameHeader).write(FrameHeader {
            continuation,
            site: SITE_ROOT,
        });
    }
    publish_bounds(p);
    sp as u32
}

/// The compiler calls this before writing a frame that does not fit. Zero
/// ends the process with system_limit (no catchable exception), leaving the
/// previous stack and walk anchor valid.
#[no_mangle]
pub unsafe extern "C" fn beamrt_wasm_stack_grow(
    ctx: *mut ProcessCtx,
    sp: u32,
    need: u32,
    link_cont: u32,
) -> u32 {
    grow(from_ctx(ctx), sp, need, link_cont, true)
}

/// A direct callee still has a live caller SP on the Wasm stack. Even when
/// that address names an empty chunk's link, preserve it until the callee exits.
#[no_mangle]
pub unsafe extern "C" fn beamrt_wasm_stack_grow_direct(
    ctx: *mut ProcessCtx,
    sp: u32,
    need: u32,
    link_cont: u32,
) -> u32 {
    grow(from_ctx(ctx), sp, need, link_cont, false)
}

fn grow(p: &mut Process, sp: u32, need: u32, link_cont: u32, replace_empty: bool) -> u32 {
    let result = p
        .stack
        .as_mut()
        .and_then(|s| s.grow(sp as usize, need as usize, link_cont, replace_empty));
    match result {
        Some(new_sp) => {
            publish_bounds(p);
            new_sp as u32
        }
        None => {
            if p.stack
                .as_ref()
                .is_some_and(|s| s.contains_frame(sp as usize))
            {
                p.ctx.set_saved_sp(sp as usize);
            }
            p.pending_exit = PendingExit::Some(OwnedTerm::immediate(Eterm::from_atom(
                abi::ATOM_SYSTEM_LIMIT,
            )));
            scheduler::mark_exit(p);
            0
        }
    }
}

/// The typed link continuation supplies its own link frame address and
/// forwards its result to the previous chunk's continuation at the returned SP.
#[no_mangle]
pub unsafe extern "C" fn beamrt_wasm_stack_shrink(ctx: *mut ProcessCtx, sp: u32) -> u32 {
    shrink(from_ctx(ctx), sp)
}

fn shrink(p: &mut Process, sp: u32) -> u32 {
    let previous = p.stack.as_mut().and_then(|s| s.shrink(sp as usize));
    let previous = previous.expect("shrink requires the current chunk's link frame");
    publish_bounds(p);
    previous
}

/// Pops a resumed tail site; the Rust driver does not call a link continuation
/// when forwarding directly to an x-entry.
pub(crate) fn pop_frame(p: &mut Process, sp: u32, frame_bytes: u32) -> u32 {
    let mut sp = sp.checked_add(frame_bytes).expect("Wasm tail frame bounds");
    loop {
        let stack = p.stack.as_ref().expect("compiled process stack");
        if stack.chunks.len() < 2 || sp as usize != stack.current().link_sp() {
            return sp;
        }
        sp = shrink(p, sp);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replaces_empty_link_chunk_and_reuses_shrunk_allocation() {
        let mut stack = Stack::new(64 << 10);
        let root = stack.current().link_sp();
        let first_frame = STACK_INITIAL * 2;
        let first_sp = stack.grow(root, first_frame, 17, true).unwrap();
        let first_link = first_sp + first_frame;
        assert_eq!(stack.chunks.len(), 2);
        assert_eq!(stack.live_bytes(first_sp), first_frame);

        // The large tail callee cannot fit in the empty current chunk.
        let next_frame = first_frame * 2;
        let next_sp = stack.grow(first_link, next_frame, 17, true).unwrap();
        assert_eq!(stack.chunks.len(), 2);
        let next_link = next_sp + next_frame;
        let link = unsafe { (next_link as *const ChunkLink).read() };
        assert_eq!(link.header.continuation, 17);
        assert_eq!(link.prev_sp, root as u32);
        assert_eq!(stack.live_bytes(next_sp), next_frame);

        assert_eq!(stack.shrink(next_link), Some(root as u32));
        assert_eq!(stack.grow(root, next_frame, 17, true), Some(next_sp));
    }

    #[test]
    fn replacing_empty_tail_chunk_returns_to_marked_caller() {
        let mut stack = Stack::new(64 << 10);
        let caller = stack.current().link_sp() - 32;
        let header = caller as *mut FrameHeader;
        unsafe { header.write(FrameHeader { continuation: 71, site: 1 }) };
        let frame = STACK_INITIAL * 2;
        let sp = stack.grow(caller, frame, 17, true).unwrap();
        assert_eq!(stack.live_bytes(sp), frame + 32);
        let tail = stack.grow(sp + frame, frame * 2, 17, true).unwrap();
        assert_eq!(stack.chunks.len(), 2);
        assert_eq!(stack.live_bytes(tail), frame * 2 + 32);
        assert_eq!(stack.shrink(tail + frame * 2), Some(caller as u32));
        assert_eq!(stack.live_bytes(caller), 32);
        assert_eq!(unsafe { (*header).continuation }, 71);
    }

    #[test]
    fn direct_growth_preserves_the_incoming_link() {
        let mut stack = Stack::new(64 << 10);
        let root = stack.current().link_sp();
        let first = STACK_INITIAL * 2;
        let second = first * 2;
        let caller = stack.grow(root, first, 17, false).unwrap() + first;
        let callee = stack.grow(caller, second, 17, false).unwrap() + second;
        assert_eq!(stack.chunks.len(), 3);
        assert_eq!(stack.retired_chunks(), 0);
        assert_eq!(stack.shrink(callee), Some(caller as u32));
        assert_eq!(stack.shrink(caller), Some(root as u32));
    }

    #[test]
    fn system_limit_keeps_preexisting_stack() {
        let mut stack = Stack::new(16 << 10);
        let root = stack.current().link_sp();
        let frame = STACK_INITIAL * 2;
        let sp = stack.grow(root, frame, 19, true).unwrap();
        let committed = stack.allocated_bytes();
        assert_eq!(stack.grow(sp, 16 << 10, 19, true), None);
        assert_eq!(stack.allocated_bytes(), committed);
        assert_eq!(stack.live_bytes(sp), frame);
        assert_eq!(stack.shrink(sp + frame), Some(root as u32));
    }
}
