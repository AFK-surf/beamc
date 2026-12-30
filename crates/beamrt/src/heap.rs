//! Heap memory blocks, off-heap fragments (MBUFs), term construction and deep copy.
//!
//! * [`Block`] — raw word-aligned memory (young heap, old heap, fragment chunks).
//! * [`HeapFrag`] — an off-heap fragment ("MBUF"): message payloads, BIF overflow
//!   allocations when the young heap is full, port/timer messages. A fragment owns the
//!   refc-binary / resource handles created in it (its MSO list) until it is attached to a
//!   process, at which point the GC takes over.
//! * [`TermAlloc`] — anything terms can be built into (a process heap or a fragment).
//! * [`copy_term`] — the send-path deep copy (no sharing preservation, like OTP's
//!   `copy_struct`), using a Cheney scan over the destination so it never recurses.

use crate::binary::{self, RcBinary};
use crate::scope::{self, Free, Meter, Walk};
use crate::term::{
    self, header, header_arity, header_subtag, is_header_word, Eterm, OffHeapHeader,
};
use beamc_core::abi;
use beamc_core::abi_names::term_layout::{
    REFC_BIN_BLOB, SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE,
};
use std::alloc::Layout;
use crate::sys::memory;
use std::collections::VecDeque;
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
use std::sync::Mutex;
use crate::sys::clock::Instant;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Duration;

pub(crate) mod copy;

/// Raw, uninitialised, 8-byte aligned block of `words` machine words.
pub struct Block {
    allocation: ManuallyDrop<BlockAllocation>,
}

struct BlockAllocation {
    ptr: *mut u64,
    words: usize,
}

// An allocation has one owner, including while it is cached.
unsafe impl Send for BlockAllocation {}

/// Large blocks (128 KiB and above) have their own mappings, independent of the allocator.
const POOL_MIN_WORDS: usize = 16 * 1024;
/// Each normal scheduler keeps the small end of the mapped heap ladder warm.
pub(crate) const LOCAL_MAX_BLOCK_WORDS: usize = 128 * 1024; // 1 MiB
const POOL_MAX_BLOCKS: usize = 16;
// Released Wasm blocks remain backed by linear memory until the allocator reuses
// them. Keep at most 1 MiB locally and 2 MiB shared available for exact-size reuse.
const POOL_MAX_WORDS: usize = if cfg!(target_arch = "wasm32") {
    128 * 1024
} else {
    1024 * 1024
};
const LOCAL_SIZE_COPIES: usize = 4;
/// Larger blocks are visible to every scheduler and share a single byte budget.
const SHARED_MAX_BLOCKS: usize = 32;
const SHARED_MAX_WORDS: usize = if cfg!(target_arch = "wasm32") {
    256 * 1024
} else {
    6 * 1024 * 1024
};
#[cfg(not(target_arch = "wasm32"))]
pub(crate) const LARGE_BLOCK_IDLE_MS: u64 = 250;
/// Smaller blocks of the heap-size ladder and power-of-two message fragments have a
/// per-size-class local pool (Track 12B / Wave 3D-56) so `Block::new`/`Drop` is O(1)
/// without linear scanning across mixed size classes.
#[cfg(all(test, not(target_arch = "wasm32")))]
const SMALL_POOL_MAX_BLOCKS: usize = 64;
/// Per-size-class local bucket cap (spills older half to [`SMALL_DEPOT`] in one lock).
const SMALL_CLASS_LOCAL_MAX: usize = 64;
/// ...holding at most this many words across all small size classes on one thread (256 KiB).
const SMALL_POOL_MAX_WORDS: usize = 32 * 1024;

// The small pool also reuses size-classed blocks for short-lived fragments.
const FRAG_POOL_MAX_WORDS: usize = 256;

/// Small-block slab allocator + medium-block carrier placement (Unix, non-Miri):
///
/// * `small_class` allocations up to [`SMALL_SLAB_MAX_WORDS`] (1,597 words: all 13 fragment
///   classes `4..=256` + first 5 heap ladder sizes `233..=1597`) are carved from 64 KiB-aligned
///   slabs managed per `(shard, size_class)` (`SLAB_CLASSES`, 8 shards indexed by scheduler)
///   and backed by 2 MiB-aligned anonymous carriers (`memory::alloc_small_slab`), eliminating
///   both glibc's per-page `mprotect(4096)` storm and cross-scheduler slab lock contention
///   while keeping `BlockAllocation` (16 B), `MbufHeader` (24 B), and `OwnedTerm` (16 B)
///   unchanged.
/// * Larger small-ladder sizes (`2584..=10946` words, 20–85 KiB) are placed in the runtime's
///   1 MiB page-granularity `carrier::Carriers` (`memory::binary_carriers()`), storing a
///   16-byte [`CarrierTag`] in the trailing page slack right after the `words` payload so
///   `BlockAllocation` and `MbufHeader` stay unchanged and 100k medium heaps pack into ~2,400
///   mappings (well below Linux's default `vm.max_map_count` of 65,530).
///
/// # Small-slab invariants & fragmentation bound
///
/// 1. Every slab starts with a 64-byte [`SlabHeader`] (`SMALL_SLAB_HDR_WORDS = 8`, storing its
///    immutable `cls` and `shard`); slots are placed at `8 * (SMALL_SLAB_HDR_WORDS + i * stride)`
///    where `stride` is `words` for fragment classes and `words.next_multiple_of(8)` (64-byte
///    cache-line aligned) for heap-ladder classes (`233..=1597` words), so every slot is
///    disjoint from every other live allocation and adjacent process heaps never share a
///    64-byte cache line.
/// 2. Freed slots are pushed onto their slab's intrusive LIFO freelist (every slot is at least
///    4 words = 32 bytes >= `size_of::<*mut u8>()`) and the slab is linked at the head of its
///    owning shard's `partial` list. Subsequent allocations on that shard always allocate from
///    an existing partial slab before requesting a new 64 KiB slab from the 2 MiB carrier pool.
/// 3. A slab whose `live` count drops to 0 is unlinked from `partial` and released outside
///    the shard lock to `memory::free_small_slab`, which keeps up to
///    `memory::SPARE_SLAB_CAP` (64 slabs = 4 MiB globally) warm for zero-fault LIFO reuse and
///    releases physical pages of overflow slabs with `MADV_DONTNEED`/`MADV_FREE` without
///    splitting the 2 MiB carrier VMA. Whole 2 MiB carriers are `munmap`ped once completely
///    empty beyond the 2-carrier spare budget. `alloc_info::carrier_new`/`carrier_drop`
///    accounts whole 64 KiB slabs when they enter and leave active class use.
/// 4. Fragmentation & VMA-count bound: one live block keeps its 64 KiB slab resident, so in
///    the worst case (every live block alone in its own slab) resident slab memory is at most
///    `live_blocks * SMALL_SLAB_BYTES + memory::SPARE_SLAB_CAP * SMALL_SLAB_BYTES` (plus at
///    most 1 partial slab per active `(shard, class)`). Because 32 slabs share one 2 MiB VMA
///    and freed slabs are released via `madvise` rather than per-slab `munmap`, VMA usage is
///    1 VMA per 2 MiB (nearly 128 GiB when carriers are full under Linux's default
///    `vm.max_map_count` of 65,530; less when carriers are sparse or alongside other mappings).
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const SMALL_SLAB_BYTES: usize = memory::SMALL_SLAB_BYTES;
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const SMALL_SLAB_MASK: usize = SMALL_SLAB_BYTES - 1;
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const SMALL_SLAB_WORDS: usize = SMALL_SLAB_BYTES / 8;
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const SMALL_SLAB_HDR_WORDS: usize = 8; // 64 bytes: keeps 8/16-word blocks 64 B-aligned.
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const SMALL_SLAB_MAX_WORDS: usize = 1597;
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const SLAB_SHARDS: usize = 8;
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const CARRIER_TAG_WORDS: usize = 2;

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const _: () = assert!(SLAB_SHARDS <= u8::MAX as usize && SLAB_SHARDS.is_power_of_two());
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const _: () = assert!(SMALL_CLASSES <= u8::MAX as usize);

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[repr(C)]
struct CarrierTag {
    shard: u32,
    slot: u32,
    bytes: usize,
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const _: () = assert!(core::mem::size_of::<CarrierTag>() == CARRIER_TAG_WORDS * 8);

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[repr(C, align(64))]
struct SlabHeader {
    cap: usize,
    live: usize,
    bump: usize,
    free_head: *mut u8,
    prev: *mut SlabHeader,
    next: *mut SlabHeader,
    cls: u8,
    shard: u8,
    in_partial: bool,
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
const _: () = assert!(core::mem::size_of::<SlabHeader>() == SMALL_SLAB_HDR_WORDS * 8);

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
fn small_slab_class(words: usize) -> Option<usize> {
    if words <= SMALL_SLAB_MAX_WORDS {
        small_class(words)
    } else {
        None
    }
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
fn is_carrier_class(words: usize) -> bool {
    words > SMALL_SLAB_MAX_WORDS && small_class(words).is_some()
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
struct SlabClass {
    partial_head: *mut SlabHeader,
    #[cfg(test)]
    live_slabs: usize,
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
unsafe impl Send for SlabClass {}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
impl SlabClass {
    const fn new() -> Self {
        Self {
            partial_head: core::ptr::null_mut(),
            #[cfg(test)]
            live_slabs: 0,
        }
    }

    #[inline]
    unsafe fn push_partial(&mut self, slab: *mut SlabHeader) {
        debug_assert!(!(*slab).in_partial);
        let head = self.partial_head;
        (*slab).prev = core::ptr::null_mut();
        (*slab).next = head;
        if !head.is_null() {
            (*head).prev = slab;
        }
        self.partial_head = slab;
        (*slab).in_partial = true;
    }

    #[inline]
    unsafe fn unlink_partial(&mut self, slab: *mut SlabHeader) {
        debug_assert!((*slab).in_partial);
        let prev = (*slab).prev;
        let next = (*slab).next;
        if !prev.is_null() {
            (*prev).next = next;
        } else {
            self.partial_head = next;
        }
        if !next.is_null() {
            (*next).prev = prev;
        }
        (*slab).prev = core::ptr::null_mut();
        (*slab).next = core::ptr::null_mut();
        (*slab).in_partial = false;
    }
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[repr(align(64))]
struct SlabClassSlot(Mutex<SlabClass>);

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
impl SlabClassSlot {
    const fn new() -> Self {
        Self(Mutex::new(SlabClass::new()))
    }

    #[inline]
    fn lock(&self) -> std::sync::LockResult<std::sync::MutexGuard<'_, SlabClass>> {
        self.0.lock()
    }
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
static SLAB_CLASSES: [[SlabClassSlot; SMALL_CLASSES]; SLAB_SHARDS] =
    [const { [const { SlabClassSlot::new() }; SMALL_CLASSES] }; SLAB_SHARDS];

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
fn slab_shard() -> usize {
    let idx = memory::carrier_shard();
    if idx != usize::MAX {
        return idx & (SLAB_SHARDS - 1);
    }
    thread_local! {
        static FALLBACK_SHARD: usize = {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            NEXT.fetch_add(1, Ordering::Relaxed) & (SLAB_SHARDS - 1)
        };
    }
    FALLBACK_SHARD.with(|&s| s)
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
const fn slab_slot_stride(cls: usize, words: usize) -> usize {
    if cls >= SMALL_FRAG_CLASSES {
        words.next_multiple_of(8)
    } else {
        words
    }
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
fn alloc_from_slab_in<const TRACK_ALLOC_INFO: bool>(
    sc_slot: &SlabClassSlot,
    cls: usize,
    shard: usize,
    words: usize,
    alloc_slab: impl FnOnce() -> Option<*mut u8>,
) -> Option<*mut u64> {
    let stride = slab_slot_stride(cls, words);
    {
        let mut sc = sc_slot.lock().unwrap_or_else(|e| e.into_inner());
        let slab = sc.partial_head;
        if !slab.is_null() {
            // SAFETY: `slab` is live and uniquely synchronized by `sc_slot`.
            unsafe {
                let ptr = if !(*slab).free_head.is_null() {
                    let slot = (*slab).free_head;
                    (*slab).free_head = slot.cast::<*mut u8>().read();
                    slot.cast::<u64>()
                } else {
                    let idx = (*slab).bump;
                    debug_assert!(idx < (*slab).cap);
                    (*slab).bump = idx + 1;
                    slab.cast::<u64>().add(SMALL_SLAB_HDR_WORDS + idx * stride)
                };
                (*slab).live += 1;
                if (*slab).live == (*slab).cap {
                    sc.unlink_partial(slab);
                }
                return Some(ptr);
            }
        }
    }
    let raw = alloc_slab()?;
    if TRACK_ALLOC_INFO {
        crate::alloc_info::carrier_new(SMALL_SLAB_BYTES, true);
    }
    let slab = raw.cast::<SlabHeader>();
    let cap = (SMALL_SLAB_WORDS - SMALL_SLAB_HDR_WORDS) / stride;
    debug_assert!(cap >= 1);
    // SAFETY: `raw` is a fresh `SMALL_SLAB_BYTES`-aligned mapping of `SMALL_SLAB_WORDS` words.
    let first = unsafe {
        slab.write(SlabHeader {
            cap,
            live: 1,
            bump: 1,
            free_head: core::ptr::null_mut(),
            prev: core::ptr::null_mut(),
            next: core::ptr::null_mut(),
            cls: cls as u8,
            shard: shard as u8,
            in_partial: false,
        });
        raw.cast::<u64>().add(SMALL_SLAB_HDR_WORDS)
    };
    {
        let mut sc = sc_slot.lock().unwrap_or_else(|e| e.into_inner());
        #[cfg(test)]
        {
            sc.live_slabs += 1;
        }
        if cap > 1 {
            // SAFETY: `slab` is initialized and not yet in `partial`.
            unsafe { sc.push_partial(slab) };
        }
    }
    Some(first)
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
unsafe fn free_to_slab_in<const TRACK_ALLOC_INFO: bool>(
    sc_slot: &SlabClassSlot,
    ptr: *mut u64,
    free_slab: impl FnOnce(*mut u8),
) {
    let slab = ((ptr as usize) & !SMALL_SLAB_MASK) as *mut SlabHeader;
    let empty = {
        let mut sc = sc_slot.lock().unwrap_or_else(|e| e.into_inner());
        debug_assert!((*slab).live > 0);
        (*slab).live -= 1;
        if (*slab).live == 0 {
            if (*slab).in_partial {
                sc.unlink_partial(slab);
            }
            #[cfg(test)]
            {
                sc.live_slabs -= 1;
            }
            true
        } else {
            let slot = ptr.cast::<u8>();
            slot.cast::<*mut u8>().write((*slab).free_head);
            (*slab).free_head = slot;
            if !(*slab).in_partial {
                sc.push_partial(slab);
            }
            false
        }
    };
    if empty {
        if TRACK_ALLOC_INFO {
            crate::alloc_info::carrier_drop(SMALL_SLAB_BYTES, true);
        }
        free_slab(slab as *mut u8);
    }
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
fn alloc_from_slab(cls: usize, words: usize) -> Option<*mut u64> {
    let shard = slab_shard();
    alloc_from_slab_in::<true>(
        &SLAB_CLASSES[shard][cls],
        cls,
        shard,
        words,
        memory::alloc_small_slab,
    )
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
unsafe fn free_to_slab(ptr: *mut u64) {
    let slab = ((ptr as usize) & !SMALL_SLAB_MASK) as *mut SlabHeader;
    // `cls` and `shard` are immutable for the lifetime of the slab.
    let cls = (*slab).cls as usize;
    let shard = (*slab).shard as usize;
    free_to_slab_in::<true>(&SLAB_CLASSES[shard][cls], ptr, |p| unsafe {
        memory::free_small_slab(p);
    });
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
fn alloc_from_carrier_in<const TRACK_ALLOC_INFO: bool>(
    carriers: &crate::carrier::Carriers<memory::MmapSource>,
    shard: usize,
    words: usize,
) -> Option<*mut u64> {
    let total_bytes = words.checked_add(CARRIER_TAG_WORDS)?.checked_mul(8)?;
    let run = carriers.alloc(shard, total_bytes)?;
    let ptr = run.ptr.cast::<u64>();
    // SAFETY: `run.bytes >= (words + CARRIER_TAG_WORDS) * 8` and `ptr` is page-aligned, so
    // `ptr.add(words)` is 8-byte aligned and holds `CarrierTag` outside the `[0, words)` payload.
    unsafe {
        ptr.add(words).cast::<CarrierTag>().write(CarrierTag {
            shard: run.shard,
            slot: run.slot,
            bytes: run.bytes,
        });
    }
    if TRACK_ALLOC_INFO {
        crate::alloc_info::carrier_new(run.bytes, true);
    }
    Some(ptr)
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
unsafe fn free_to_carrier_in<const TRACK_ALLOC_INFO: bool>(
    carriers: &crate::carrier::Carriers<memory::MmapSource>,
    ptr: *mut u64,
    words: usize,
) {
    let tag = ptr.add(words).cast::<CarrierTag>().read();
    if TRACK_ALLOC_INFO {
        crate::alloc_info::carrier_drop(tag.bytes, true);
    }
    carriers.free(crate::carrier::Run {
        ptr: ptr.cast::<u8>(),
        bytes: tag.bytes,
        shard: tag.shard,
        slot: tag.slot,
    });
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
fn alloc_from_carrier(words: usize) -> Option<*mut u64> {
    alloc_from_carrier_in::<true>(memory::binary_carriers(), memory::carrier_shard(), words)
}

#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
#[inline]
unsafe fn free_to_carrier(ptr: *mut u64, words: usize) {
    free_to_carrier_in::<true>(memory::binary_carriers(), ptr, words);
}

impl BlockAllocation {
    /// What is left of one that has been released.
    const NONE: Self = Self {
        ptr: core::ptr::null_mut(),
        words: 0,
    };

    fn new(words: usize) -> Self {
        let layout = Layout::array::<u64>(words).expect("heap block too large");
        #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
        let ptr = if let Some(cls) = small_slab_class(words) {
            alloc_from_slab(cls, words)
                .unwrap_or_else(|| crate::fatal::out_of_memory(layout.size()))
        } else if is_carrier_class(words) {
            alloc_from_carrier(words)
                .unwrap_or_else(|| crate::fatal::out_of_memory(layout.size()))
        } else {
            let mapped = words >= POOL_MIN_WORDS;
            let ptr = memory::alloc_block(layout, mapped);
            crate::alloc_info::carrier_new(words * 8, mapped);
            ptr
        };
        #[cfg(any(target_arch = "wasm32", miri))]
        let ptr = {
            let mapped = !cfg!(target_arch = "wasm32") && words >= POOL_MIN_WORDS;
            let ptr = memory::alloc_block(layout, mapped);
            crate::alloc_info::carrier_new(words * 8, mapped);
            ptr
        };
        Self { ptr, words }
    }

    /// [`BlockAllocation::new`], or `None` when the memory is not there (instead of ending
    /// the instance: the collector then tries an exact-size space).
    fn try_new(words: usize) -> Option<Self> {
        let layout = Layout::array::<u64>(words).ok()?;
        #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
        let ptr = if let Some(cls) = small_slab_class(words) {
            alloc_from_slab(cls, words)?
        } else if is_carrier_class(words) {
            alloc_from_carrier(words)?
        } else {
            let mapped = words >= POOL_MIN_WORDS;
            let ptr = memory::try_alloc_block(layout, mapped);
            if ptr.is_null() {
                return None;
            }
            crate::alloc_info::carrier_new(words * 8, mapped);
            ptr
        };
        #[cfg(any(target_arch = "wasm32", miri))]
        let ptr = {
            let mapped = !cfg!(target_arch = "wasm32") && words >= POOL_MIN_WORDS;
            let ptr = memory::try_alloc_block(layout, mapped);
            if ptr.is_null() {
                return None;
            }
            crate::alloc_info::carrier_new(words * 8, mapped);
            ptr
        };
        Some(Self { ptr, words })
    }
}

impl Drop for BlockAllocation {
    fn drop(&mut self) {
        if self.words == 0 {
            return;
        }
        #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
        if small_slab_class(self.words).is_some() {
            // SAFETY: every `small_slab_class` allocation came from a `SMALL_SLAB_BYTES`-aligned
            // slab whose `SlabHeader` lives at offset 0.
            unsafe { free_to_slab(self.ptr) };
            return;
        }
        #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
        if is_carrier_class(self.words) {
            // SAFETY: every `is_carrier_class` allocation came from `alloc_from_carrier(self.words)`.
            unsafe { free_to_carrier(self.ptr, self.words) };
            return;
        }
        let mapped = !cfg!(target_arch = "wasm32") && self.words >= POOL_MIN_WORDS;
        crate::alloc_info::carrier_drop(self.words * 8, mapped);
        let layout = Layout::array::<u64>(self.words).expect("layout");
        // SAFETY: this allocation uniquely owns the buffer created with this layout.
        unsafe { memory::free_block(self.ptr, layout, mapped) };
    }
}

/// Per-thread pool of freed blocks, reused by exact size (Track 9C, small blocks Track
/// 12B). A GC allocates a fresh to-space and frees the from-space every cycle; with heap
/// sizes on OTP's Fibonacci ladder the next cycle usually asks for exactly a size just
/// freed, so a steady-state GC reuses warm, already mapped memory instead of page-faulting
/// a new `mmap` (and `munmap`ping the old one, which IPIs every other scheduler for the
/// TLB shootdown) or taking the allocator's locks.
struct BlockPool {
    blocks: Vec<BlockAllocation>,
    words: usize,
}

impl BlockPool {
    const fn new() -> Self {
        BlockPool {
            blocks: Vec::new(),
            words: 0,
        }
    }
    /// A pooled block of exactly `words` words (most recently freed first).
    fn take(&mut self, words: usize) -> Option<BlockAllocation> {
        let i = self.blocks.iter().rposition(|block| block.words == words)?;
        self.words -= words;
        Some(self.blocks.swap_remove(i))
    }
    /// Keeps a freed block, moving large evictions to the shared cache.
    fn put(&mut self, block: BlockAllocation, max_blocks: usize, max_words: usize) {
        if block.words >= POOL_MIN_WORDS
            && self
                .blocks
                .iter()
                .filter(|cached| cached.words == block.words)
                .nth(LOCAL_SIZE_COPIES - 1)
                .is_some()
        {
            cache_shared_block(block);
            return;
        }
        while !self.blocks.is_empty()
            && (self.blocks.len() >= max_blocks || self.words + block.words > max_words)
        {
            let old = self.blocks.remove(0);
            self.words -= old.words;
            if old.words >= POOL_MIN_WORDS {
                cache_shared_block(old);
            }
        }
        self.words += block.words;
        crate::account::allocations::cache_push(&mut self.blocks, block);
    }
}

/// Per-thread small-block pool indexed directly by [`small_class`], giving O(1)
/// `take`/`put` and single-lock per-class handoff to [`SMALL_DEPOT`].
struct SmallBlockPool {
    buckets: [Vec<BlockAllocation>; SMALL_CLASSES],
    words: usize,
}

impl SmallBlockPool {
    const fn new() -> Self {
        Self {
            buckets: [const { Vec::new() }; SMALL_CLASSES],
            words: 0,
        }
    }

    #[inline]
    fn take(&mut self, cls: usize, words: usize) -> Option<BlockAllocation> {
        let block = self.buckets[cls].pop()?;
        debug_assert_eq!(block.words, words);
        self.words -= words;
        Some(block)
    }

    fn put(&mut self, cls: usize, block: BlockAllocation) {
        let words = block.words;
        if self.buckets[cls].len() >= SMALL_CLASS_LOCAL_MAX {
            let n = self.buckets[cls].len().div_ceil(2);
            self.words -= n * words;
            SMALL_DEPOT.put_class(cls, words, self.buckets[cls].drain(..n));
        }
        while self.words + words > SMALL_POOL_MAX_WORDS {
            let victim = self
                .buckets
                .iter()
                .enumerate()
                .filter(|(_, b)| !b.is_empty())
                .max_by_key(|(_, b)| b.len() * b[0].words)
                .map(|(i, _)| i);
            let Some(v) = victim else {
                break;
            };
            let v_words = self.buckets[v][0].words;
            let n = self.buckets[v].len().div_ceil(2);
            self.words -= n * v_words;
            SMALL_DEPOT.put_class(v, v_words, self.buckets[v].drain(..n));
        }
        self.words += words;
        crate::account::allocations::cache_push(&mut self.buckets[cls], block);
    }
}

/// Small blocks (message fragments, small heaps) travel between threads: a message is
/// allocated on the sender's scheduler and freed by the receiver's GC. Under fan-out or
/// fan-in one thread's pool only drains and another's only fills, so without a way back
/// every message cost a `malloc` on one side and a `free` on the other (contended across
/// glibc arenas). Full pools hand half their blocks to this depot, and an empty pool refills
/// up to half a pool of the size it misses. The depot has one bucket per small size class,
/// each with its own lock, word count and budget, so sizes neither contend for a lock nor
/// crowd each other out.
struct SmallDepot {
    classes: [DepotClass; SMALL_CLASSES],
}

#[repr(align(64))]
struct DepotClass {
    blocks: Mutex<Vec<BlockAllocation>>,
    /// Words parked in this class (read without the lock to skip it while empty).
    words: AtomicUsize,
}

/// Small fragment size classes (in 8-byte words): powers of two plus intermediate
/// 1.25×–1.5× midpoint classes (`12, 20, 24, 48, 96, 192`) so adding the 3-word inline
/// [`MbufHeader`] to payloads near a power-of-two boundary (e.g. 14-word 64-byte-binary
/// ETS tuples -> 17 words) rounds to `20 words` (160 B) instead of doubling to `32 words`
/// (256 B). Keeps worst-case internal fragmentation <= 33% while staying O(1).
const FRAG_SIZE_CLASSES: [usize; 13] = [4, 8, 12, 16, 20, 24, 32, 48, 64, 96, 128, 192, 256];
const SMALL_FRAG_CLASSES: usize = FRAG_SIZE_CLASSES.len();
const SMALL_CLASSES: usize = SMALL_FRAG_CLASSES + crate::process::SMALL_LADDER_SIZES;
const _: () = assert!(FRAG_SIZE_CLASSES[SMALL_FRAG_CLASSES - 1] == FRAG_POOL_MAX_WORDS);
// `process::SMALL_LADDER_SIZES` counts the ladder sizes below this threshold.
const _: () = assert!(POOL_MIN_WORDS == 16 * 1024);

/// Budget of each class (256 KiB total in Wasm, 4 MiB otherwise).
const SMALL_DEPOT_CLASS_MAX_WORDS: usize = if cfg!(target_arch = "wasm32") {
    32 * 1024
} else {
    512 * 1024
} / SMALL_CLASSES;

static SMALL_DEPOT: SmallDepot = SmallDepot {
    classes: [const {
        DepotClass {
            blocks: Mutex::new(Vec::new()),
            words: AtomicUsize::new(0),
        }
    }; SMALL_CLASSES],
};

/// Rounds a fragment request (`<= FRAG_POOL_MAX_WORDS`) up to the smallest class in
/// [`FRAG_SIZE_CLASSES`].
#[inline]
const fn round_frag_words(words: usize) -> usize {
    match words {
        0..=4 => 4,
        5..=8 => 8,
        9..=12 => 12,
        13..=16 => 16,
        17..=20 => 20,
        21..=24 => 24,
        25..=32 => 32,
        33..=48 => 48,
        49..=64 => 64,
        65..=96 => 96,
        97..=128 => 128,
        129..=192 => 192,
        _ => 256,
    }
}

/// The depot class of a pooled small block size.
#[inline]
fn small_class(words: usize) -> Option<usize> {
    match words {
        4 => return Some(0),
        8 => return Some(1),
        12 => return Some(2),
        16 => return Some(3),
        20 => return Some(4),
        24 => return Some(5),
        32 => return Some(6),
        48 => return Some(7),
        64 => return Some(8),
        96 => return Some(9),
        128 => return Some(10),
        192 => return Some(11),
        256 => return Some(12),
        _ => {}
    }
    crate::process::ladder_index(words)
        .filter(|&i| i < crate::process::SMALL_LADDER_SIZES)
        .map(|i| SMALL_FRAG_CLASSES + i)
}

impl SmallDepot {
    /// Hands a homogeneous batch of `words`-sized blocks for `cls` to the depot in a
    /// single lock acquisition. Overflow beyond the class budget is freed outside the lock.
    fn put_class(
        &self,
        cls: usize,
        words: usize,
        blocks: impl Iterator<Item = BlockAllocation>,
    ) {
        let class = &self.classes[cls];
        let mut overflow = Vec::new();
        {
            let mut parked = class.blocks.lock().unwrap_or_else(|e| e.into_inner());
            let mut cur_words = class.words.load(Ordering::Relaxed);
            for block in blocks {
                debug_assert_eq!(block.words, words);
                if cur_words + words <= SMALL_DEPOT_CLASS_MAX_WORDS {
                    crate::account::allocations::cache_push(&mut parked, block);
                    cur_words += words;
                } else {
                    overflow.push(block);
                }
            }
            class.words.store(cur_words, Ordering::Relaxed);
        }
        // Freed outside the lock.
        drop(overflow);
    }

    /// One block of `words` from `cls`, after moving up to half a local bucket more into `pool`.
    fn refill_class(
        &self,
        pool: &mut SmallBlockPool,
        cls: usize,
        words: usize,
    ) -> Option<BlockAllocation> {
        let class = &self.classes[cls];
        if class.words.load(Ordering::Relaxed) < words {
            return None;
        }
        let mut parked = class.blocks.lock().unwrap_or_else(|e| e.into_inner());
        let block = parked.pop()?;
        // At most half a local bucket, and only what fits beside the pool's other blocks:
        // a refill must not leave the bucket full, or the next free would hand half right back.
        let room_blocks = (SMALL_CLASS_LOCAL_MAX / 2).saturating_sub(pool.buckets[cls].len());
        let room_words = (SMALL_POOL_MAX_WORDS / 2).saturating_sub(pool.words) / words;
        let extra = parked.len().min(room_blocks).min(room_words);
        let start = parked.len() - extra;
        pool.words += extra * words;
        crate::account::allocations::shared(|| pool.buckets[cls].extend(parked.drain(start..)));
        class
            .words
            .fetch_sub((extra + 1) * words, Ordering::Relaxed);
        Some(block)
    }
}

/// An exact-size cache for large segments, local spillover and frees on other threads.
struct SharedBlockPool {
    blocks: VecDeque<(Instant, BlockAllocation)>,
    words: usize,
}

impl SharedBlockPool {
    fn take(&mut self, words: usize) -> Option<BlockAllocation> {
        let index = self
            .blocks
            .iter()
            .rposition(|(_, block)| block.words == words)?;
        self.words -= words;
        let block = self.blocks.remove(index).map(|(_, block)| block);
        SHARED_BLOCKS_COUNT.store(self.blocks.len(), Ordering::Release);
        block
    }

    fn put(&mut self, block: BlockAllocation) {
        self.words += block.words;
        crate::account::allocations::shared(|| self.blocks.push_back((Instant::now(), block)));
        SHARED_BLOCKS_COUNT.store(self.blocks.len(), Ordering::Release);
    }

    fn pop_oldest(&mut self) -> Option<BlockAllocation> {
        let (_, block) = self.blocks.pop_front()?;
        self.words -= block.words;
        SHARED_BLOCKS_COUNT.store(self.blocks.len(), Ordering::Release);
        Some(block)
    }
}

static SHARED_BLOCKS: Mutex<SharedBlockPool> = Mutex::new(SharedBlockPool {
    blocks: VecDeque::new(),
    words: 0,
});
static SHARED_BLOCKS_COUNT: AtomicUsize = AtomicUsize::new(0);

/// The locks of what is here for the whole runtime ([`make_lock`]).
pub(crate) fn make_locks() {
    use crate::account::allocations::make_lock;
    SMALL_DEPOT.classes.iter().for_each(|class| make_lock(&class.blocks));
    make_lock(&SHARED_BLOCKS);
    make_lock(&LITERAL_WRITER);
    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    SLAB_CLASSES.as_flattened().iter().for_each(|class| make_lock(&class.0));
}

fn cache_shared_block(block: BlockAllocation) {
    if block.words > SHARED_MAX_WORDS {
        return;
    }
    // Hold the lock only while transferring ownership. Unmapping can wait on the kernel.
    let mut evicted: [Option<BlockAllocation>; SHARED_MAX_BLOCKS] = Default::default();
    let mut shared = SHARED_BLOCKS.lock().unwrap_or_else(|e| e.into_inner());
    if block.words <= LOCAL_MAX_BLOCK_WORDS
        && shared
            .blocks
            .iter()
            .filter(|(_, cached)| cached.words == block.words)
            .nth(LOCAL_SIZE_COPIES - 1)
            .is_some()
    {
        return;
    }
    for slot in &mut evicted {
        if shared.blocks.len() < SHARED_MAX_BLOCKS && shared.words + block.words <= SHARED_MAX_WORDS
        {
            break;
        }
        *slot = shared.pop_oldest();
    }
    shared.put(block);
}

/// `(small, large)` pools of this thread.
type Pools = (SmallBlockPool, BlockPool);

thread_local! {
    static BLOCK_POOL: core::cell::RefCell<Pools> = const {
        core::cell::RefCell::new((SmallBlockPool::new(), BlockPool::new()))
    };
}

/// Returns true when this thread or the shared large-block cache currently holds cached
/// large blocks that should be reclaimed after [`LARGE_BLOCK_IDLE_MS`].
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn has_idle_large_blocks() -> bool {
    if SHARED_BLOCKS_COUNT.load(Ordering::Acquire) > 0 {
        return true;
    }
    BLOCK_POOL
        .try_with(|p| p.try_borrow().map(|p| !p.1.blocks.is_empty()).unwrap_or(false))
        .unwrap_or(false)
}

pub(crate) fn release_idle_large_blocks() {
    BLOCK_POOL.with(|p| {
        let mut pools = p.borrow_mut();
        pools.1.blocks.clear();
        pools.1.words = 0;
    });
    let mut expired: [Option<BlockAllocation>; SHARED_MAX_BLOCKS] = Default::default();
    if let Ok(mut shared) = SHARED_BLOCKS.try_lock() {
        #[cfg(not(target_arch = "wasm32"))]
        let now = Instant::now();
        for slot in &mut expired {
            #[cfg(not(target_arch = "wasm32"))]
            {
                let Some((cached_at, _)) = shared.blocks.front() else {
                    break;
                };
                if now.duration_since(*cached_at) < Duration::from_millis(LARGE_BLOCK_IDLE_MS) {
                    break;
                }
            }
            *slot = shared.pop_oldest();
            #[cfg(target_arch = "wasm32")]
            if slot.is_none() {
                break;
            }
        }
    }
}

const fn frag_block_words(words: usize) -> usize {
    if words <= FRAG_POOL_MAX_WORDS { round_frag_words(words) } else { words }
}

impl Block {
    pub fn new(words: usize) -> Self {
        let block = Self::new_uncounted(words);
        crate::account::block_new(block.words() * 8);
        block
    }

    /// [`Block::new`], or `None` instead of ending the instance when the memory is not
    /// there: the collector tries a growth-sized space first, then an exact-size one.
    pub fn try_new(words: usize) -> Option<Self> {
        #[cfg(test)]
        if crate::fatal::fail_next::take(words.saturating_mul(8)) {
            return None;
        }
        let block = Self::new_uncounted_with::<true>(words, true)?;
        crate::account::block_new(block.words() * 8);
        Some(block)
    }

    fn new_uncounted(words: usize) -> Self {
        Self::new_uncounted_with::<true>(words, false).expect("infallible block allocation")
    }

    fn new_uncounted_with<const PREPAY: bool>(words: usize, fallible: bool) -> Option<Self> {
        let words = words.max(1);
        let large = words >= POOL_MIN_WORDS;
        if large {
            // Uninterrupted callers go on to fill it. The copy cursor charges
            // for the words it actually writes, one slice at a time.
            if PREPAY {
                scope::pass(words);
            }
            if words <= LOCAL_MAX_BLOCK_WORDS {
                let reused = BLOCK_POOL
                    .try_with(|p| p.try_borrow_mut().ok()?.1.take(words))
                    .ok()
                    .flatten();
                if let Some(allocation) = reused {
                    crate::alloc_info::mseg_request(true);
                    return Some(Block {
                        allocation: ManuallyDrop::new(allocation),
                    });
                }
            }
        } else if let Some(cls) = small_class(words) {
            let reused = BLOCK_POOL
                .try_with(|p| {
                    let mut p = p.try_borrow_mut().ok()?;
                    p.0.take(cls, words)
                        .or_else(|| SMALL_DEPOT.refill_class(&mut p.0, cls, words))
                })
                .ok()
                .flatten();
            if let Some(allocation) = reused {
                return Some(Block {
                    allocation: ManuallyDrop::new(allocation),
                });
            }
        }
        let shared = if large && words <= SHARED_MAX_WORDS {
            SHARED_BLOCKS
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take(words)
        } else {
            None
        };
        let reused = shared.is_some();
        let allocation = match shared {
            Some(allocation) => allocation,
            None if fallible => BlockAllocation::try_new(words)?,
            None => BlockAllocation::new(words),
        };
        if large {
            crate::alloc_info::mseg_request(reused);
        }
        Some(Block {
            allocation: ManuallyDrop::new(allocation),
        })
    }
    fn new_fragment<const PREPAY: bool>(words: usize) -> Self {
        let words = frag_block_words(words);
        if PREPAY {
            Self::new(words)
        } else {
            let block = Self::new_uncounted_with::<false>(words, false).expect("infallible block allocation");
            crate::account::block_new(block.words() * size_of::<u64>());
            block
        }
    }
    #[inline]
    pub fn start(&self) -> *mut u64 {
        self.allocation.ptr
    }
    #[inline]
    pub fn end(&self) -> *mut u64 {
        unsafe { self.start().add(self.words()) }
    }
    #[inline]
    pub fn words(&self) -> usize {
        self.allocation.words
    }
    /// Releases whole unused pages at the end of an owned mapping without moving its prefix.
    /// The retained block stays in the mapped size classes so deallocation still uses munmap.
    #[cold]
    #[inline(never)]
    pub(crate) fn shrink_mapped(&mut self, words: usize) {
        let old_words = self.words();
        let words = crate::process::next_heap_size(words.max(POOL_MIN_WORDS));
        if words >= old_words {
            return;
        }
        // SAFETY: the caller keeps every live word in the prefix and this Block
        // uniquely owns the mapping.
        if unsafe { memory::shrink_block(self.start(), old_words * 8, words * 8) } {
            let delta = (words as i64 - old_words as i64) * 8;
            crate::alloc_info::block_resized(delta, true);
            self.allocation.words = words;
        }
    }

    /// Unmaps an oversized block (`> LOCAL_MAX_BLOCK_WORDS`, i.e. > 1 MiB) immediately
    /// without parking it in `SHARED_BLOCKS`. Leaves `<= 1 MiB` blocks untouched so
    /// `Block::drop` keeps thread-local `BLOCK_POOL` and `SmallBlockPool` warm for
    /// steady-state GC and high-churn workers.
    pub(crate) fn release_large_in_place(&mut self) {
        if self.words() > LOCAL_MAX_BLOCK_WORDS {
            drop(self.take_allocation());
        }
    }

    /// What takes the place of a block that is given back: it has no memory.
    pub(crate) const fn released() -> Self {
        Block { allocation: ManuallyDrop::new(BlockAllocation::NONE) }
    }

    /// Whether the block is large enough to be a mapping of its own.
    pub(crate) fn is_mapping(&self) -> bool {
        self.words() >= POOL_MIN_WORDS
    }

    /// Leaves the block to a pool that has room for it without another having to go; whether one
    /// had. Its pages stay mapped, so this takes the same time whatever its size.
    pub(crate) fn give_to_pool(&mut self) -> bool {
        let words = self.words();
        if words <= LOCAL_MAX_BLOCK_WORDS && crate::scheduler::on_normal_scheduler() {
            let taken = BLOCK_POOL.try_with(|p| {
                let Ok(mut pools) = p.try_borrow_mut() else { return false };
                let pool = &mut pools.1;
                let same = pool.blocks.iter().filter(|cached| cached.words == words).count();
                let room = same < LOCAL_SIZE_COPIES
                    && pool.blocks.len() < POOL_MAX_BLOCKS
                    && pool.words + words <= POOL_MAX_WORDS;
                if room {
                    pool.put(self.take_allocation(), POOL_MAX_BLOCKS, POOL_MAX_WORDS);
                }
                room
            });
            if taken == Ok(true) {
                return true;
            }
        }
        let mut shared = SHARED_BLOCKS.lock().unwrap_or_else(|e| e.into_inner());
        let same = || shared.blocks.iter().filter(|(_, cached)| cached.words == words).count();
        let room = shared.blocks.len() < SHARED_MAX_BLOCKS
            && shared.words + words <= SHARED_MAX_WORDS
            && (words > LOCAL_MAX_BLOCK_WORDS || same() < LOCAL_SIZE_COPIES);
        if room {
            shared.put(self.take_allocation());
        }
        room
    }

    /// Takes the memory out of the block, which is no longer on the account then.
    fn take_allocation(&mut self) -> BlockAllocation {
        // SAFETY: what is put in its place has no words, which `Block::drop` leaves alone.
        let allocation = unsafe { ManuallyDrop::take(&mut self.allocation) };
        self.allocation = ManuallyDrop::new(BlockAllocation::NONE);
        crate::account::block_drop(allocation.words * 8);
        allocation
    }

    /// Gives back a part of a block that nothing refers to any more, about `most` bytes of it. A
    /// block that is dropped after some steps gives back what is left.
    ///
    /// The kernel takes time for each page it takes back, so a mapping loses pages at its end,
    /// and stays of a size that is a mapping of its own: the last step gives back what is left.
    /// Where a mapping cannot shrink (Wasm: the allocator, which takes no time for the pages),
    /// the first step does.
    pub(crate) fn release_step(&mut self, most: usize) -> Returned {
        let words = self.words();
        if !self.is_mapping() {
            drop(core::mem::replace(self, Block::released()));
            return Returned { done: true, bytes: 0 };
        }
        let step = return_step(most) / 8;
        let kept = words.saturating_sub(step);
        // SAFETY: nothing refers to the block, whose mapping this uniquely owns.
        if kept >= POOL_MIN_WORDS && unsafe { memory::shrink_block(self.start(), words * 8, kept * 8) } {
            crate::alloc_info::block_resized(-((step * 8) as i64), true);
            self.allocation.words = kept;
            return Returned { done: false, bytes: step * 8 };
        }
        drop(self.take_allocation());
        Returned { done: true, bytes: if cfg!(target_arch = "wasm32") { 0 } else { words * 8 } }
    }

    /// Drops the block without parking oversized mappings (`> LOCAL_MAX_BLOCK_WORDS`)
    /// in `SHARED_BLOCKS`. Used for outgrown heap rungs, retired major-GC old
    /// generations, and exiting processes so dead multi-MiB mappings do not stay
    /// resident and inflate peak RSS (`VmHWM`), while `<= 1 MiB` blocks stay pooled.
    pub(crate) fn drop_large_now(mut self) {
        self.release_large_in_place();
    }

    #[inline]
    pub fn contains(&self, addr: usize) -> bool {
        addr >= self.start() as usize && addr < self.end() as usize
    }
}

impl Drop for Block {
    #[inline]
    fn drop(&mut self) {
        if self.words() != 0 {
            self.give_back();
        }
    }
}

impl Block {
    /// The end of a block that has memory.
    #[inline(never)]
    fn give_back(&mut self) {
        let words = self.words();
        crate::account::block_drop(words * 8);
        // SAFETY: this is the only move out of the allocation, and Block has no other users.
        let mut allocation = Some(unsafe { ManuallyDrop::take(&mut self.allocation) });
        let large = words >= POOL_MIN_WORDS;
        if large {
            // Dirty and external threads may sleep indefinitely without the idle callback.
            if words <= LOCAL_MAX_BLOCK_WORDS && crate::scheduler::on_normal_scheduler() {
                let _ = BLOCK_POOL.try_with(|p| {
                    if let Ok(mut pools) = p.try_borrow_mut() {
                        let block = allocation.take().unwrap();
                        pools.1.put(block, POOL_MAX_BLOCKS, POOL_MAX_WORDS);
                    }
                });
            }
            if let Some(block) = allocation {
                cache_shared_block(block);
            }
        } else if let Some(cls) = small_class(words) {
            let _ = BLOCK_POOL.try_with(|p| {
                if let Ok(mut pools) = p.try_borrow_mut() {
                    let block = allocation.take().unwrap();
                    pools.0.put(cls, block);
                }
            });
        }
    }
}

/// Something terms can be allocated into.
pub trait TermAlloc {
    /// Allocates `words` uninitialised words. Never triggers a GC.
    fn alloc_words(&mut self, words: usize) -> *mut u64;
    /// Borrows space at the young heap top without changing the published heap.
    #[cfg(any(target_arch = "wasm32", test))]
    fn reserve_bignum(&mut self, _max_limbs: usize) -> Option<BignumSlot<'_>> {
        None
    }

    /// Registers a freshly built refc-binary / resource object (header address) so its
    /// off-heap reference is released when the object dies.
    fn track_offheap(&mut self, obj: *mut u64);
}

/// 8-byte tagged-pointer MSO list stored inline in [`MbufHeader`]:
/// - `null`: empty (no off-heap objects).
/// - non-null, bit 0 == `0`: single `>= 2`-byte aligned `*mut u64` off-heap object header.
/// - non-null, bit 0 == `1`: tagged `Box<ManyMso>` pointer (`raw | 1`) for `>= 2` entries.
///
/// Using an 8-byte tagged pointer alongside `u32` word counts shrinks [`MbufHeader`] from
/// 48 bytes (6 words) to 24 bytes (3 words), keeping small 9–13 word ETS/message fragments
/// inside the 16-word (128 B) power-of-two slab class instead of spilling to 32 words (256 B).
#[repr(transparent)]
struct CompactFragMso(*mut u64);

/// `repr(C)`: `tools/machev-probe` reads the list at the start of it.
#[repr(C)]
struct ManyMso {
    objects: Vec<*mut u64>,
    /// `offheap_binary_words` of all that were put in, for who receives them.
    binary_words: usize,
}

const COMPACT_MSO_MANY_TAG: usize = 1;

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<CompactFragMso>() == 8);
    assert!(core::mem::align_of::<CompactFragMso>() == 8);
    assert!(core::mem::align_of::<ManyMso>() >= 2);
};

impl CompactFragMso {
    const EMPTY: Self = Self(core::ptr::null_mut());

    #[inline]
    fn is_many(&self) -> bool {
        !self.0.is_null() && ((self.0 as usize) & COMPACT_MSO_MANY_TAG) != 0
    }

    #[inline]
    fn many_ptr(&self) -> *const ManyMso {
        self.0
            .cast::<u8>()
            .wrapping_sub(COMPACT_MSO_MANY_TAG)
            .cast::<ManyMso>()
    }

    #[inline]
    fn many_ptr_mut(&mut self) -> *mut ManyMso {
        self.0
            .cast::<u8>()
            .wrapping_sub(COMPACT_MSO_MANY_TAG)
            .cast::<ManyMso>()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        if self.0.is_null() {
            true
        } else if self.is_many() {
            unsafe { (*self.many_ptr()).objects.is_empty() }
        } else {
            false
        }
    }

    #[inline]
    fn len(&self) -> usize {
        if self.0.is_null() {
            0
        } else if self.is_many() {
            unsafe { (*self.many_ptr()).objects.len() }
        } else {
            1
        }
    }

    #[inline]
    fn as_slice(&self) -> &[*mut u64] {
        if self.0.is_null() {
            &[]
        } else if self.is_many() {
            unsafe { (*self.many_ptr()).objects.as_slice() }
        } else {
            core::slice::from_ref(&self.0)
        }
    }

    /// `offheap_binary_words` of them all.
    #[inline]
    fn binary_words(&self) -> usize {
        if self.is_many() {
            unsafe { (*self.many_ptr()).binary_words }
        } else {
            // SAFETY: it is the header of a live object.
            unsafe { self.0.as_ref() }.map_or(0, |obj| unsafe { offheap_binary_words(obj) })
        }
    }

    #[inline]
    fn push(&mut self, obj: *mut u64) {
        assert!(
            !obj.is_null() && ((obj as usize) & COMPACT_MSO_MANY_TAG) == 0,
            "CompactFragMso entry must be non-null and >= 2-byte aligned"
        );
        if self.0.is_null() {
            self.0 = obj;
        } else if self.is_many() {
            unsafe {
                let many = &mut *self.many_ptr_mut();
                many.objects.push(obj);
                many.binary_words = many.binary_words.saturating_add(offheap_binary_words(obj));
            }
        } else {
            let first = self.0;
            // SAFETY: both are the headers of live objects.
            let binary_words = unsafe { offheap_binary_words(first).saturating_add(offheap_binary_words(obj)) };
            let raw = Box::into_raw(Box::new(ManyMso { objects: vec![first, obj], binary_words }));
            assert!(
                ((raw as usize) & COMPACT_MSO_MANY_TAG) == 0,
                "Box<ManyMso> must be >= 2-byte aligned"
            );
            self.0 = raw
                .cast::<u8>()
                .wrapping_add(COMPACT_MSO_MANY_TAG)
                .cast::<u64>();
        }
    }

    fn with_capacity(count: usize) -> Self {
        if count <= 1 {
            return Self::EMPTY;
        }
        let raw = Box::into_raw(Box::new(ManyMso { objects: Vec::with_capacity(count), binary_words: 0 }));
        Self(raw.cast::<u8>().wrapping_add(COMPACT_MSO_MANY_TAG).cast::<u64>())
    }

    fn pop(&mut self) -> Option<*mut u64> {
        if self.is_many() {
            return unsafe { (*self.many_ptr_mut()).objects.pop() };
        }
        let ptr = core::mem::replace(&mut self.0, core::ptr::null_mut());
        (!ptr.is_null()).then_some(ptr)
    }

    #[inline]
    fn take(&mut self) -> Self {
        core::mem::replace(self, Self::EMPTY)
    }

    #[inline]
    fn drain_into(mut self, dst: &mut Vec<*mut u64>) {
        let raw = core::mem::replace(&mut self.0, core::ptr::null_mut());
        if raw.is_null() {
            return;
        }
        if ((raw as usize) & COMPACT_MSO_MANY_TAG) != 0 {
            let mut boxed: Box<ManyMso> = unsafe {
                Box::from_raw(
                    raw.cast::<u8>()
                        .wrapping_sub(COMPACT_MSO_MANY_TAG)
                        .cast::<ManyMso>(),
                )
            };
            dst.append(&mut boxed.objects);
        } else {
            dst.push(raw);
        }
    }

    #[inline]
    fn into_frag_mso(mut self) -> FragMso {
        let raw = core::mem::replace(&mut self.0, core::ptr::null_mut());
        if raw.is_null() {
            FragMso::Empty
        } else if ((raw as usize) & COMPACT_MSO_MANY_TAG) != 0 {
            let boxed: Box<ManyMso> = unsafe {
                Box::from_raw(
                    raw.cast::<u8>()
                        .wrapping_sub(COMPACT_MSO_MANY_TAG)
                        .cast::<ManyMso>(),
                )
            };
            FragMso::Many(Box::new(boxed.objects))
        } else {
            FragMso::One(raw)
        }
    }

    fn heap_bytes(&self) -> usize {
        if self.is_many() {
            let many = unsafe { &*self.many_ptr() };
            core::mem::size_of::<ManyMso>() + many.objects.capacity() * core::mem::size_of::<*mut u64>()
        } else {
            0
        }
    }
}

impl Drop for CompactFragMso {
    #[inline]
    fn drop(&mut self) {
        if self.is_many() {
            let ptr = self.many_ptr_mut();
            self.0 = core::ptr::null_mut();
            unsafe { drop(Box::from_raw(ptr)) };
        }
    }
}

/// Inline header at the start of every MBUF block allocation (`MBUF_HDR_WORDS` words).
/// Payload terms begin immediately at `hdr.cast::<u64>().add(MBUF_HDR_WORDS)`.
///
/// Chunks in a [`HeapFrag`] form an intrusive circular singly-linked list pointed to by
/// `HeapFrag.tail`, giving O(1) bump allocation on the tail chunk, O(1) FIFO-preserving
/// `absorb` / `attach_frag` splice (even for multi-chunk fragments), and an 8-byte
/// `HeapFrag` (shrinking `OwnedTerm` to 16 B and `Signal` / `mailbox::Node` into a single
/// 64-byte cache line) with zero auxiliary `Vec`/`Box` allocations.
#[repr(C)]
struct MbufHeader {
    next: *mut MbufHeader,
    /// Total words of the underlying `BlockAllocation` (including `MBUF_HDR_WORDS`).
    alloc_words: u32,
    /// Payload words used in this chunk (excluding `MBUF_HDR_WORDS`).
    used_words: u32,
    /// Off-heap MSO entries owned by this chunk (transferred to `ProcHeap.mso` by a collection).
    mso: CompactFragMso,
}

const MBUF_HDR_WORDS: usize = core::mem::size_of::<MbufHeader>() / core::mem::size_of::<u64>();

const _: () = {
    assert!(core::mem::align_of::<MbufHeader>() <= core::mem::align_of::<u64>());
    assert!(core::mem::size_of::<MbufHeader>().is_multiple_of(core::mem::size_of::<u64>()));
};

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<MbufHeader>() == 24);
    assert!(core::mem::align_of::<MbufHeader>() == 8);
    assert!(MBUF_HDR_WORDS == 3);
};

impl MbufHeader {
    #[inline]
    fn alloc(payload_words: usize) -> *mut Self {
        Self::allocate::<true>(payload_words)
    }

    fn allocate<const PREPAY: bool>(payload_words: usize) -> *mut Self {
        let total_words = payload_words
            .checked_add(MBUF_HDR_WORDS)
            .expect("heap fragment size overflow");
        let block = Block::new_fragment::<PREPAY>(total_words);
        let alloc_words = u32::try_from(block.words())
            .expect("MbufHeader alloc_words exceeds u32::MAX");
        let ptr = block.start();
        // SAFETY: `block` is uniquely owned and forgotten so ownership of `(ptr, alloc_words)`
        // transfers to the returned `MbufHeader` (reconstructed on drop/clear via `into_block_allocation`).
        // `ptr` is 8-byte aligned (>= align_of::<MbufHeader>()) and spans `alloc_words` writable words.
        core::mem::forget(block);
        let hdr = ptr.cast::<MbufHeader>();
        unsafe {
            hdr.write(MbufHeader {
                next: hdr,
                alloc_words,
                used_words: 0,
                mso: CompactFragMso::EMPTY,
            });
        }
        hdr
    }

    #[inline]
    unsafe fn data_start(hdr: *const Self) -> *mut u64 {
        hdr.cast::<u64>().add(MBUF_HDR_WORDS).cast_mut()
    }

    #[inline]
    unsafe fn payload_cap(hdr: *const Self) -> usize {
        (*hdr).alloc_words as usize - MBUF_HDR_WORDS
    }

    /// Releases any remaining MSO references while the chunk's payload is still live,
    /// drops `mso` (freeing any `CompactFragMso` `Box<Vec>`), and returns the raw
    /// `BlockAllocation` for pooling/deallocation.
    #[inline]
    unsafe fn into_block_allocation(hdr: *mut Self) -> BlockAllocation {
        let alloc_words = (*hdr).alloc_words as usize;
        let mso = (*hdr).mso.take();
        if !mso.is_empty() {
            for &obj in mso.as_slice() {
                release_offheap_obj(obj);
            }
        }
        drop(mso);
        BlockAllocation {
            ptr: hdr.cast::<u64>(),
            words: alloc_words,
        }
    }
}

/// Where [`HeapFrag::next_offheap`] has got to.
#[derive(Clone, Copy)]
pub(crate) struct OffheapAt {
    chunk: *const MbufHeader,
    next: usize,
}

// SAFETY: it is used with the fragment it points into, which only one thread has at a time.
unsafe impl Send for OffheapAt {}

impl Default for OffheapAt {
    fn default() -> Self {
        Self { chunk: core::ptr::null(), next: 0 }
    }
}

/// Off-heap fragment (MBUF): an 8-byte pointer to the tail of an intrusive circular
/// singly-linked list of [`MbufHeader`] chunks (`null_mut()` when empty).
#[repr(transparent)]
pub struct HeapFrag {
    tail: *mut MbufHeader,
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<HeapFrag>() == 8);
    assert!(core::mem::size_of::<OwnedTerm>() == 16);
};

/// Inline small-vector for fragment MSO entries: avoids a `Vec` heap allocation for
/// messages carrying 0, 1, or 2 off-heap binaries/resources (the vast majority of sends),
/// while boxing the rare `Many` overflow.
#[allow(clippy::box_collection)]
pub enum FragMso {
    Empty,
    One(*mut u64),
    Two([*mut u64; 2]),
    Many(Box<Vec<*mut u64>>),
}

impl FragMso {
    #[inline]
    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty) || matches!(self, Self::Many(v) if v.is_empty())
    }

    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Two(_) => 2,
            Self::Many(v) => v.len(),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[*mut u64] {
        match self {
            Self::Empty => &[],
            Self::One(p) => core::slice::from_ref(p),
            Self::Two(pair) => pair.as_slice(),
            Self::Many(v) => v.as_slice(),
        }
    }

    #[inline]
    pub fn push(&mut self, obj: *mut u64) {
        match self {
            Self::Empty => *self = Self::One(obj),
            Self::One(a) => *self = Self::Two([*a, obj]),
            Self::Two([a, b]) => *self = Self::Many(Box::new(vec![*a, *b, obj])),
            Self::Many(v) => v.push(obj),
        }
    }

    pub fn append(&mut self, other: &mut Self) {
        match core::mem::replace(other, Self::Empty) {
            Self::Empty => {}
            Self::One(a) => self.push(a),
            Self::Two([a, b]) => {
                self.push(a);
                self.push(b);
            }
            Self::Many(mut v) => match self {
                Self::Empty => *self = Self::Many(v),
                Self::One(a) => {
                    let mut out = Vec::with_capacity(1 + v.len());
                    out.push(*a);
                    out.append(&mut v);
                    *self = Self::Many(Box::new(out));
                }
                Self::Two([a, b]) => {
                    let mut out = Vec::with_capacity(2 + v.len());
                    out.push(*a);
                    out.push(*b);
                    out.append(&mut v);
                    *self = Self::Many(Box::new(out));
                }
                Self::Many(cur) => cur.append(&mut v),
            },
        }
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn drain_into(self, dst: &mut Vec<*mut u64>) {
        match self {
            Self::Empty => {}
            Self::One(a) => dst.push(a),
            Self::Two([a, b]) => {
                dst.push(a);
                dst.push(b);
            }
            Self::Many(mut v) => dst.append(&mut v),
        }
    }
}

impl FragMso {
    pub(crate) fn pop(&mut self) -> Option<*mut u64> {
        match self {
            Self::Empty => None,
            Self::One(a) => {
                let last = *a;
                *self = Self::Empty;
                Some(last)
            }
            Self::Two([a, b]) => {
                let last = *b;
                *self = Self::One(*a);
                Some(last)
            }
            Self::Many(v) => v.pop(),
        }
    }
}

/// What a process received, giving up its off-heap references one at a time.
pub(crate) struct OffheapTaker {
    frag: HeapFrag,
    /// The chunk whose references are taken; null once all are.
    at: *mut MbufHeader,
}

impl OffheapTaker {
    pub(crate) fn new(frag: HeapFrag) -> Self {
        let at = if frag.tail.is_null() { frag.tail } else { unsafe { (*frag.tail).next } };
        OffheapTaker { frag, at }
    }

    /// The next reference, whose owner is the caller from now on. `None` after each chunk, and
    /// when [`Self::is_done`].
    pub(crate) fn next(&mut self) -> Option<*mut u64> {
        // SAFETY: `at` is null or a chunk of the fragment, which this owns.
        let chunk = unsafe { self.at.as_mut() }?;
        let object = chunk.mso.pop();
        if object.is_none() {
            drop(chunk.mso.take());
            self.at = if self.at == self.frag.tail { core::ptr::null_mut() } else { chunk.next };
        }
        object
    }

    pub(crate) fn is_done(&self) -> bool {
        self.at.is_null()
    }

    /// The fragment, with the references that were not taken.
    pub(crate) fn into_frag(self) -> HeapFrag {
        self.frag
    }
}

/// What [`HeapFrag::receive`] found.
#[derive(Default)]
pub(crate) struct Received {
    pub(crate) words: usize,
    pub(crate) chunks: usize,
    pub(crate) offheap: usize,
    pub(crate) binary_words: usize,
}

/// A place in a [`HeapFrag`] that is still growing; see [`HeapFrag::take_new`].
pub(crate) struct FragCursor {
    /// Null before the first chunk.
    chunk: *mut MbufHeader,
    /// Payload words of `chunk` that are behind this place.
    words: usize,
}

impl FragCursor {
    pub(crate) const START: Self = FragCursor {
        chunk: core::ptr::null_mut(),
        words: 0,
    };
}

struct FragRanges<'a> {
    cur: *const MbufHeader,
    tail: *const MbufHeader,
    _marker: core::marker::PhantomData<&'a HeapFrag>,
}

impl Iterator for FragRanges<'_> {
    type Item = (usize, usize);
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.cur.is_null() {
            return None;
        }
        let hdr = self.cur;
        self.cur = if hdr == self.tail {
            core::ptr::null()
        } else {
            unsafe { (*hdr).next }
        };
        let start = unsafe { MbufHeader::data_start(hdr) } as usize;
        let used = unsafe { (*hdr).used_words as usize };
        Some((start, start + used * 8))
    }
}

// Each `HeapFrag` uniquely owns its circular chain of `MbufHeader` chunks and their MSO
// entries; ownership transfers across threads only by move (`OwnedTerm` / `Signal`).
unsafe impl Send for HeapFrag {}

impl Default for HeapFrag {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// A small block has no user code to run once its MSO list is empty.
/// Keep ownership until the batch is charged back, then borrow the pool
/// just once. No batch holds more than one local bucket's worth of blocks.
pub(crate) struct SmallReturns {
    blocks: [Option<BlockAllocation>; SMALL_CLASS_LOCAL_MAX],
    words: usize,
    count: usize,
}

impl SmallReturns {
    pub(crate) fn new() -> Self {
        Self { blocks: [const { None }; SMALL_CLASS_LOCAL_MAX], words: 0, count: 0 }
    }

    #[inline]
    fn push(&mut self, allocation: BlockAllocation) {
        self.words += allocation.words;
        self.blocks[self.count] = Some(allocation);
        self.count += 1;
        if self.count == self.blocks.len() {
            self.flush();
        }
    }

    #[inline(never)]
    fn flush(&mut self) {
        let blocks = &mut self.blocks[..self.count];
        crate::account::blocks_dropped(self.words * 8, self.count);
        let _ = BLOCK_POOL.try_with(|pool| {
            if let Ok(mut pools) = pool.try_borrow_mut() {
                for slot in blocks {
                    let block = slot.take().unwrap();
                    if let Some(class) = small_class(block.words) {
                        pools.0.put(class, block);
                    }
                }
            }
        });
        // With an unavailable pool any leftovers drop on reuse or
        // at the end of the slice, like an uncached BlockAllocation.
        self.words = 0;
        self.count = 0;
    }
}

impl Drop for SmallReturns {
    fn drop(&mut self) {
        if self.count != 0 {
            self.flush();
        }
    }
}

impl HeapFrag {
    #[inline]
    pub const fn new() -> Self {
        HeapFrag {
            tail: core::ptr::null_mut(),
        }
    }

    #[inline]
    pub fn with_capacity(words: usize) -> Self {
        if words > 0 {
            HeapFrag {
                tail: MbufHeader::alloc(words),
            }
        } else {
            Self::new()
        }
    }

    /// Prepend a run of values directly in the free space of this
    /// fragment. Stop at the first item needing a copy or a new chunk.
    /// Only the cells actually written become part of the fragment.
    #[inline]
    pub(crate) fn prepend<T>(&mut self, items: &[T], mut tail: Eterm, value: impl Fn(&T) -> Option<Eterm>) -> (Eterm, usize) {
        // SAFETY: this fragment alone owns the tail chunk. The slice
        // limits the loop to the number of complete cells available.
        // No pointer escapes until both words of every cell are set.
        unsafe {
            let chunk = self.tail;
            if chunk.is_null() {
                return (tail, 0);
            }
            let used = (*chunk).used_words as usize;
            let room = (MbufHeader::payload_cap(chunk) - used) / 2;
            let p = MbufHeader::data_start(chunk).add(used);
            let mut n = 0;
            for item in items.iter().rev().take(room) {
                let Some(head) = value(item) else { break };
                let cell = p.add(2 * n);
                *cell = head.0;
                *cell.add(1) = tail.0;
                tail = Eterm::make_cons(cell);
                n += 1;
            }
            (*chunk).used_words = (used + 2 * n).try_into().expect("cells fit in the chunk");
            (tail, n)
        }
    }

    /// A single small block without an off-heap list has bounded drop
    /// cost. Do not walk the chain even to decide how to dispose of it.
    #[inline]
    pub(crate) fn small_drop(&self) -> bool {
        if self.tail.is_null() {
            return true;
        }
        // SAFETY: a nonempty fragment owns its circular list of chunks.
        let tail = unsafe { &*self.tail };
        tail.next == self.tail && tail.alloc_words <= 128 && tail.mso.is_empty()
    }

    /// Return a bounded, single allocation in place. On success the
    /// ordinary Drop sees an empty fragment, on failure nothing changed.
    #[inline]
    pub(crate) fn clear_small(&mut self, batch: Option<&mut SmallReturns>) -> bool {
        if !self.small_drop() {
            return false;
        }
        let tail = core::mem::replace(&mut self.tail, core::ptr::null_mut());
        if !tail.is_null() {
            // SAFETY: the sole chunk has no MSOs and ownership just
            // moved out of self. No cleanup pass over the list is needed.
            let allocation = unsafe { MbufHeader::into_block_allocation(tail) };
            match batch {
                Some(batch) => batch.push(allocation),
                None => drop(Block { allocation: ManuallyDrop::new(allocation) }),
            }
        }
        true
    }

    /// Reserves and accounts for the full payload of a single exact-sized copy.
    #[inline]
    fn for_copy(words: usize) -> (Self, *mut u64) {
        let tail = MbufHeader::alloc(words);
        unsafe {
            (*tail).used_words = u32::try_from(words).expect("heap fragment copy is too large");
            (Self { tail }, MbufHeader::data_start(tail))
        }
    }

    /// Total payload words in use across all chunks.
    #[inline]
    pub fn used_words(&self) -> usize {
        if self.tail.is_null() {
            return 0;
        }
        unsafe {
            let head = (*self.tail).next;
            if head == self.tail {
                return (*self.tail).used_words as usize;
            }
            let mut sum = 0usize;
            let mut cur = head;
            loop {
                sum += (*cur).used_words as usize;
                if cur == self.tail {
                    break;
                }
                cur = (*cur).next;
            }
            sum
        }
    }

    pub(crate) fn allocated_bytes(&self) -> usize {
        if self.tail.is_null() {
            return 0;
        }
        unsafe {
            let mut bytes = 0usize;
            let mut cur = (*self.tail).next;
            loop {
                bytes += (*cur).alloc_words as usize * 8 + (*cur).mso.heap_bytes();
                if cur == self.tail {
                    break;
                }
                cur = (*cur).next;
            }
            bytes
        }
    }

    /// True only when this fragment is in the exact `HeapFrag::default()` state
    /// (null pointer, no chunk or MSO heap allocations, safe to overwrite via `ptr::write`).
    #[inline]
    pub fn is_default(&self) -> bool {
        self.tail.is_null()
    }

    /// Address ranges `[start, start+used)` of all chunks in FIFO allocation order.
    #[inline]
    pub fn ranges(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let cur = if self.tail.is_null() {
            core::ptr::null()
        } else {
            unsafe { (*self.tail).next as *const MbufHeader }
        };
        FragRanges {
            cur,
            tail: self.tail,
            _marker: core::marker::PhantomData,
        }
    }

    /// `(start, used words)` of every chunk in FIFO allocation order.
    pub fn chunks_info(&self) -> Vec<(*mut u64, usize)> {
        if self.tail.is_null() {
            return Vec::new();
        }
        let mut out = Vec::new();
        unsafe {
            let mut cur = (*self.tail).next;
            loop {
                out.push((MbufHeader::data_start(cur), (*cur).used_words as usize));
                if cur == self.tail {
                    break;
                }
                cur = (*cur).next;
            }
        }
        out
    }

    /// The words allocated since `at` was last moved, in FIFO order, and moves `at` past them;
    /// `None` when there are none. One call returns words of one chunk only.
    ///
    /// The collector asks after every object it finds, so the place is a pointer to the chunk:
    /// looking a chunk up by its number would walk the list from its head each time.
    ///
    /// # Safety
    ///
    /// `at` must be [`FragCursor::START`] or have been used with this fragment only, and the
    /// fragment must have done nothing but allocate since then.
    #[inline]
    pub(crate) unsafe fn take_new(&self, at: &mut FragCursor) -> Option<(*mut u64, *mut u64)> {
        if self.tail.is_null() {
            return None;
        }
        unsafe {
            if at.chunk.is_null() {
                at.chunk = (*self.tail).next;
            }
            loop {
                let used = (*at.chunk).used_words as usize;
                if at.words < used {
                    let start = MbufHeader::data_start(at.chunk);
                    let from = start.add(at.words);
                    at.words = used;
                    return Some((from, start.add(used)));
                }
                // Only the last chunk can grow.
                if at.chunk == self.tail {
                    return None;
                }
                at.chunk = (*at.chunk).next;
                at.words = 0;
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn chunk(&self, index: usize) -> Option<(*mut u64, usize)> {
        if self.tail.is_null() {
            return None;
        }
        unsafe {
            let mut cur = (*self.tail).next;
            let mut i = 0usize;
            loop {
                if i == index {
                    return Some((MbufHeader::data_start(cur), (*cur).used_words as usize));
                }
                if cur == self.tail {
                    return None;
                }
                cur = (*cur).next;
                i += 1;
            }
        }
    }

    pub fn contains(&self, addr: usize) -> bool {
        self.ranges().any(|(s, e)| addr >= s && addr < e)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.tail.is_null()
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn chunk_count(&self) -> usize {
        if self.tail.is_null() {
            return 0;
        }
        unsafe {
            let head = (*self.tail).next;
            if head == self.tail {
                return 1;
            }
            let mut count = 0usize;
            let mut cur = head;
            loop {
                count += 1;
                if cur == self.tail {
                    break;
                }
                cur = (*cur).next;
            }
            count
        }
    }

    #[cfg(test)]
    pub(crate) fn mso_len(&self) -> usize {
        if self.tail.is_null() {
            return 0;
        }
        unsafe {
            let mut len = 0usize;
            let mut cur = (*self.tail).next;
            loop {
                len += (*cur).mso.len();
                if cur == self.tail {
                    break;
                }
                cur = (*cur).next;
            }
            len
        }
    }

    #[cfg(test)]
    pub(crate) fn mso_heap_bytes(&self) -> usize {
        if self.tail.is_null() {
            return 0;
        }
        unsafe {
            let mut bytes = 0usize;
            let mut cur = (*self.tail).next;
            loop {
                bytes += (*cur).mso.heap_bytes();
                if cur == self.tail {
                    break;
                }
                cur = (*cur).next;
            }
            bytes
        }
    }

    /// Releases attached blocks in a single TLS `BLOCK_POOL` borrow.
    /// Their off-heap references have already been transferred to the process.
    pub(crate) fn clear_attached_chunks(&mut self) {
        let tail = core::mem::replace(&mut self.tail, core::ptr::null_mut());
        if tail.is_null() {
            return;
        }
        let head = unsafe { (*tail).next };
        if head == tail {
            debug_assert!(unsafe { (*tail).mso.is_empty() });
            let allocation = unsafe { MbufHeader::into_block_allocation(tail) };
            drop(Block {
                allocation: ManuallyDrop::new(allocation),
            });
            return;
        }
        // Break the cycle at `tail` so we walk `head ..= tail` cleanly.
        unsafe { (*tail).next = core::ptr::null_mut() };
        let on_normal = crate::scheduler::on_normal_scheduler();
        let mut shared_overflow: Vec<BlockAllocation> = Vec::new();
        let mut cur = head;
        let batched = BLOCK_POOL
            .try_with(|p| {
                let Ok(mut pools) = p.try_borrow_mut() else {
                    return false;
                };
                while !cur.is_null() {
                    let next = unsafe { (*cur).next };
                    debug_assert!(unsafe { (*cur).mso.is_empty() });
                    let allocation = unsafe { MbufHeader::into_block_allocation(cur) };
                    let words = allocation.words;
                    crate::account::block_drop(words * 8);
                    if words >= POOL_MIN_WORDS {
                        if on_normal && words <= LOCAL_MAX_BLOCK_WORDS {
                            pools.1.put(allocation, POOL_MAX_BLOCKS, POOL_MAX_WORDS);
                        } else {
                            shared_overflow.push(allocation);
                        }
                    } else if let Some(cls) = small_class(words) {
                        pools.0.put(cls, allocation);
                    } else {
                        drop(allocation);
                    }
                    cur = next;
                }
                true
            })
            .unwrap_or(false);
        for block in shared_overflow {
            cache_shared_block(block);
        }
        if !batched {
            while !cur.is_null() {
                let next = unsafe { (*cur).next };
                let allocation = unsafe { MbufHeader::into_block_allocation(cur) };
                drop(Block {
                    allocation: ManuallyDrop::new(allocation),
                });
                cur = next;
            }
        }
    }

    #[inline]
    fn splice_tail(&mut self, other_tail: *mut MbufHeader) {
        if self.tail.is_null() {
            self.tail = other_tail;
        } else {
            unsafe {
                let self_head = (*self.tail).next;
                let other_head = (*other_tail).next;
                (*self.tail).next = other_head;
                (*other_tail).next = self_head;
                self.tail = other_tail;
            }
        }
    }

    /// Takes the MSO of a newly prepared single-block spawn argument without
    /// visiting it. The collector updates these headers in its own MSO list.
    pub(crate) fn take_spawn_mso(&mut self) -> Vec<*mut u64> {
        if self.tail.is_null() {
            return Vec::new();
        }
        unsafe {
            debug_assert_eq!((*self.tail).next, self.tail);
            match (*self.tail).mso.take().into_frag_mso() {
                FragMso::Empty => Vec::new(),
                FragMso::One(obj) => vec![obj],
                FragMso::Two(pair) => pair.into(),
                FragMso::Many(objs) => *objs,
            }
        }
    }

    /// Moves `other`'s chunks and MSO entries into `self` in O(1), preserving FIFO order.
    /// Before passing the result to `receive`, bound the number of inputs spliced together.
    #[inline]
    pub fn absorb(&mut self, mut other: HeapFrag) {
        let other_tail = core::mem::replace(&mut other.tail, core::ptr::null_mut());
        if other_tail.is_null() {
            return;
        }
        self.splice_tail(other_tail);
    }

    /// Moves `other`, a message, into `self`, what a process received, and says what is in it. The
    /// off-heap references stay with its chunks until a collection takes them ([`Self::take_mso_into`]).
    ///
    /// This looks at each chunk, at once, which is little work:
    /// - What is written into one fragment comes to no more than 32 chunks: each has room for at
    ///   least twice as much as the one before it ([`Self::alloc_words_slow`]), counted in a `u32`.
    /// - Fragments are put together ([`Self::absorb`]) in twos: a trace message and what it tells
    ///   of, the answer to a spawn and its tag, the reason of a `DOWN` and its tag. Only `ets` joins more, one for each row: those its
    ///   caller has paid for in this turn (`prepend_rows`), or 128 at most (the reply of a `Batch`).
    /// - What a NIF or `dist` puts together (`nif::heap::HeapArena`) is no fragment: each
    ///   `enif_send` copies the term into a new one.
    #[inline]
    pub(crate) fn receive(&mut self, mut other: HeapFrag) -> Received {
        let tail = core::mem::replace(&mut other.tail, core::ptr::null_mut());
        let mut received = Received::default();
        // SAFETY: the chunks are `other`'s, whose they are no more; what they list is alive.
        let Some(last) = (unsafe { tail.as_ref() }) else {
            return received;
        };
        let mut chunk = last;
        loop {
            received.chunks += 1;
            received.words += chunk.used_words as usize;
            if !chunk.mso.is_empty() {
                received.offheap += chunk.mso.len();
                received.binary_words = received.binary_words.saturating_add(chunk.mso.binary_words());
            }
            chunk = unsafe { &*chunk.next };
            if core::ptr::eq(chunk, last) {
                break;
            }
        }
        // As for `is_lent`, the loan is the last.
        if let Some(&obj) = last.mso.as_slice().last() {
            let obj = Eterm::make_boxed(obj);
            if obj.resource_ref().is_some() {
                crate::scope::received(obj);
            }
        }
        self.splice_tail(tail);
        received
    }

    /// Hands all off-heap references over to `mso`.
    pub(crate) fn take_mso_into(&mut self, mso: &mut Vec<*mut u64>) {
        let Some(last) = (unsafe { self.tail.as_ref() }) else {
            return;
        };
        let mut chunk = last.next;
        loop {
            // SAFETY: a chunk of this fragment, which is borrowed for this.
            unsafe {
                (*chunk).mso.take().drain_into(mso);
                if chunk == self.tail {
                    return;
                }
                chunk = (*chunk).next;
            }
        }
    }

    /// The off-heap objects of every chunk.
    #[cfg(test)]
    pub(crate) fn offheap(&self) -> impl Iterator<Item = *mut u64> + '_ {
        let mut left = self.chunks();
        let mut objects: core::slice::Iter<'_, *mut u64> = [].iter();
        core::iter::from_fn(move || loop {
            if let Some(&obj) = objects.next() {
                return Some(obj);
            }
            objects = left.next()?.mso.as_slice().iter();
        })
    }

    /// The next of them, or `Some(None)` where another chunk begins. Nothing is put in or taken out between the calls
    /// with one `at`.
    pub(crate) fn next_offheap(&self, at: &mut OffheapAt) -> Option<Option<*mut u64>> {
        if self.tail.is_null() {
            return None;
        }
        // SAFETY: the chunks are this fragment's, and still those that it had.
        let chunk = unsafe { &*if at.chunk.is_null() { (*self.tail).next } else { at.chunk } };
        let found = chunk.mso.as_slice().get(at.next).copied();
        if found.is_some() {
            *at = OffheapAt { chunk, next: at.next + 1 };
        } else if core::ptr::eq(chunk, self.tail) {
            return None;
        } else {
            *at = OffheapAt { chunk: chunk.next, next: 0 };
        }
        Some(found)
    }

    #[cfg(test)]
    fn chunks(&self) -> impl Iterator<Item = &MbufHeader> + '_ {
        // SAFETY: the chunks are this fragment's.
        let last = unsafe { self.tail.as_ref() };
        let mut next = last.map(|last| unsafe { &*last.next });
        core::iter::from_fn(move || {
            let chunk = next?;
            next = (!core::ptr::eq(chunk, last?)).then(|| unsafe { &*chunk.next });
            Some(chunk)
        })
    }

    /// Relocates a small single-chunk fragment (`<= 64` words) directly onto `p`'s young heap
    /// when `p` uses an on-heap mailbox, has no `max_heap_size` cap, and has enough free young
    /// space, then immediately returns the fragment's `Block` to the thread-local pool.
    ///
    /// Keeps `p.heap.frags` empty for steady-state small-message actors, eliminating `attach_frag`,
    /// multi-range `from`-space sorting/binary-search during minor GC, and 64-block GC drop bursts.
    #[inline]
    pub(crate) fn try_relocate_into_young(
        &mut self,
        root: Eterm,
        p: &mut crate::process::Process,
    ) -> Option<Eterm> {
        let mut single = [root];
        if self.try_relocate_batch_into_young(&mut single, p) {
            Some(single[0])
        } else {
            None
        }
    }

    /// Relocates a small single-chunk fragment (`<= 64` words) onto `p`'s young heap and rebases
    /// all `roots` in place. Returns `false` (leaving `self`, `roots`, and `p` untouched) if the
    /// fragment is empty, multi-chunk, larger than `RELOCATE_MSG_MAX_WORDS`, or does not fit in
    /// `p`'s currently free young space.
    #[inline]
    pub(crate) fn try_relocate_batch_into_young(
        &mut self,
        roots: &mut [Eterm],
        p: &mut crate::process::Process,
    ) -> bool {
        const RELOCATE_MSG_MAX_WORDS: usize = 64;
        let tail = self.tail;
        if tail.is_null() {
            return false;
        }
        unsafe {
            if (*tail).next != tail {
                return false;
            }
            let used_words = (*tail).used_words as usize;
            if used_words == 0 || used_words > RELOCATE_MSG_MAX_WORDS {
                return false;
            }
            let used_bytes = used_words * core::mem::size_of::<u64>();
            let dst = p.ctx.heap_top();
            let avail_bytes = (p.ctx.heap_limit() as usize).saturating_sub(dst as usize);
            if used_bytes > avail_bytes {
                return false;
            }

            let src = MbufHeader::data_start(tail);
            let src_addr = src as usize;
            let dst_addr = dst as usize;
            let delta = dst_addr.wrapping_sub(src_addr);

            core::ptr::copy_nonoverlapping(src, dst, used_words);
            p.ctx.set_heap_top(dst.add(used_words));

            let rebase = |slot: &mut u64| {
                let raw = *slot;
                let tag = raw & abi::TAG_PRIMARY_MASK;
                if tag == abi::TAG_PRIMARY_LIST || tag == abi::TAG_PRIMARY_BOXED {
                    let addr = (raw - tag) as usize;
                    if addr.wrapping_sub(src_addr) < used_bytes {
                        *slot = (addr.wrapping_add(delta) as u64) | tag;
                    }
                }
            };
            scan_range_with(dst, dst.add(used_words), rebase);
            for root in roots {
                rebase(&mut root.0);
            }

            if !(*tail).mso.is_empty() {
                let objects = (*tail).mso.take();
                let mut charged_words = 0usize;
                for &obj in objects.as_slice() {
                    let offset = (obj as usize).wrapping_sub(src_addr);
                    debug_assert!(offset < used_bytes);
                    let moved = dst.cast::<u8>().add(offset).cast::<u64>();
                    charged_words = charged_words.saturating_add(offheap_binary_words(moved));
                    p.heap.mso.push(moved);
                }
                if charged_words != 0 {
                    p.heap.charge_bin_vheap_words(charged_words);
                    if p.heap.binary_gc_due() {
                        p.ctx.set_heap_limit(p.ctx.heap_top());
                    }
                }
                drop(objects);
            }

            self.tail = core::ptr::null_mut();
            let allocation = MbufHeader::into_block_allocation(tail);
            drop(Block {
                allocation: ManuallyDrop::new(allocation),
            });
            true
        }
    }

    /// Is it of a message from another scope that was not received yet? The loan is the last
    /// object put into it.
    pub(crate) fn is_lent(&self) -> bool {
        // SAFETY: the fragment's chunks and the objects it tracks are live.
        let last = unsafe { self.tail.as_ref() }.and_then(|tail| tail.mso.as_slice().last());
        last.is_some_and(|&obj| crate::scope::is_loan(Eterm::make_boxed(obj)))
    }

    /// Takes all MSO entries across all chunks (ownership of off-heap refs moves to caller).
    pub fn take_mso(&mut self) -> FragMso {
        if self.tail.is_null() {
            return FragMso::Empty;
        }
        unsafe {
            let head = (*self.tail).next;
            if head == self.tail {
                return (*self.tail).mso.take().into_frag_mso();
            }
            let mut out = FragMso::Empty;
            let mut cur = head;
            loop {
                if !(*cur).mso.is_empty() {
                    let mut chunk_mso = (*cur).mso.take().into_frag_mso();
                    out.append(&mut chunk_mso);
                }
                if cur == self.tail {
                    break;
                }
                cur = (*cur).next;
            }
            out
        }
    }

    #[cold]
    fn alloc_words_slow(&mut self, words: usize) -> *mut u64 {
        let prev = if self.tail.is_null() {
            0
        } else {
            unsafe { MbufHeader::payload_cap(self.tail) }
        };
        // At least doubled, which [`Self::receive`] relies on: so few chunks are looked at in one go.
        let size = words.max(prev.saturating_mul(2)).max(16);
        let used_u32 = u32::try_from(words).expect("MbufHeader used_words exceeds u32::MAX");
        let hdr = MbufHeader::alloc(size);
        unsafe {
            (*hdr).used_words = used_u32;
            if self.tail.is_null() {
                (*hdr).next = hdr;
                self.tail = hdr;
            } else {
                (*hdr).next = (*self.tail).next;
                (*self.tail).next = hdr;
                self.tail = hdr;
            }
            MbufHeader::data_start(hdr)
        }
    }

    fn drop_non_empty(&mut self) {
        let tail = core::mem::replace(&mut self.tail, core::ptr::null_mut());
        let head = unsafe { (*tail).next };
        if head == tail {
            // A single chunk cannot reference another chunk in this
            // fragment. Release its MSOs and storage in one pass.
            // SAFETY: we took the entire live chain out of self above.
            let allocation = unsafe { MbufHeader::into_block_allocation(head) };
            drop(Block { allocation: ManuallyDrop::new(allocation) });
            return;
        }
        unsafe { (*tail).next = core::ptr::null_mut() };
        // Pass 1: release all off-heap MSO references (and drop any `CompactFragMso` storage)
        // across the entire chain while every chunk's payload is still live. This eliminates
        // any implicit requirement that a tracked object header live in the same chunk as its
        // MSO slot.
        let mut cur = head;
        while !cur.is_null() {
            let mso = unsafe { (*cur).mso.take() };
            if !mso.is_empty() {
                for &obj in mso.as_slice() {
                    unsafe { release_offheap_obj(obj) };
                }
            }
            drop(mso);
            cur = unsafe { (*cur).next };
        }
        // Pass 2: return every chunk's `BlockAllocation` now that all MSOs are empty.
        let mut cur = head;
        while !cur.is_null() {
            let next = unsafe { (*cur).next };
            let allocation = unsafe { MbufHeader::into_block_allocation(cur) };
            drop(Block {
                allocation: ManuallyDrop::new(allocation),
            });
            cur = next;
        }
    }
}

/// What a step of giving dead memory back came to.
pub(crate) struct Returned {
    /// Nothing is left.
    pub(crate) done: bool,
    /// What went back to the system, which takes time for each page: 0.06 to 0.2 ms for 1 MiB on
    /// Linux.
    pub(crate) bytes: usize,
}

const MIN_RETURN: usize = 64 * 1024;

/// The bytes that a step asked for about `most` gives back: a multiple of every page size, so that
/// each step gives something back, and at most 1 MiB.
fn return_step(most: usize) -> usize {
    most.clamp(MIN_RETURN, 1 << 20) & !(MIN_RETURN - 1)
}

/// [`Block::release_step`] for the memory of a `Vec` whose elements are gone already.
///
/// The system allocators shrink a large allocation where it is (glibc and musl: `mremap`), and
/// the account follows the allocation's size. Only what is left at the end, at most a step, may
/// be moved or be freed as a whole.
pub(crate) fn release_vec_step<T>(vec: &mut Vec<T>, most: usize) -> Returned {
    // Even the smallest step must give back at least one element.
    const { assert!(size_of::<T>() <= MIN_RETURN) }
    assert!(vec.is_empty(), "a vec is given back with elements in it");
    let capacity = vec.capacity();
    let step = return_step(most) / size_of::<T>().max(1);
    if size_of::<T>() == 0 || capacity <= step {
        *vec = Vec::new();
        return Returned { done: true, bytes: capacity * size_of::<T>() };
    }
    vec.shrink_to(capacity - step);
    Returned { done: false, bytes: (capacity - vec.capacity()) * size_of::<T>() }
}

/// Releases a dead fragment in two passes so MSO pointers may still refer
/// to headers in earlier chunks while the first pass is running.
pub(crate) struct FragmentCleanup {
    fragment: HeapFrag,
    scan: *mut MbufHeader,
    /// A chunk already taken off the list, a large one that is given back in steps.
    chunk: Option<Block>,
}

// SAFETY: scan is an interior pointer into the uniquely owned, non-moving fragment.
unsafe impl Send for FragmentCleanup {}

impl FragmentCleanup {
    /// Gives back a block of a heap that nothing refers to any more, like the chunk of a fragment.
    pub(crate) fn block(mut block: Block) -> Self {
        if !block.is_mapping() || block.give_to_pool() {
            block = Block::released();
        }
        Self { fragment: HeapFrag::new(), scan: core::ptr::null_mut(), chunk: Some(block) }
    }

    pub(crate) fn new(fragment: HeapFrag) -> Self {
        let scan = if fragment.tail.is_null() {
            fragment.tail
        } else {
            unsafe { (*fragment.tail).next }
        };
        Self { fragment, scan, chunk: None }
    }

    pub(crate) fn run(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        while *budget != 0 {
            let returned = self.step(budget.saturating_mul(bytes_per_work));
            *budget = budget.saturating_sub(1 + returned.bytes / bytes_per_work);
            if returned.done {
                return true;
            }
        }
        false
    }

    /// Releases one reference, or gives back one chunk or about `most` bytes of a large one.
    pub(crate) fn step(&mut self, most: usize) -> Returned {
        let mut bytes = 0;
        if let Some(chunk) = &mut self.chunk {
            let returned = chunk.release_step(most);
            bytes = returned.bytes;
            if returned.done {
                self.chunk = None;
            }
        } else if !self.scan.is_null() {
            unsafe {
                if let Some(obj) = (*self.scan).mso.pop() {
                    release_offheap_obj(obj);
                } else if self.scan == self.fragment.tail {
                    self.scan = core::ptr::null_mut();
                } else {
                    self.scan = (*self.scan).next;
                }
            }
        } else if !self.fragment.tail.is_null() {
            let allocation = unsafe {
                let tail = self.fragment.tail;
                let head = (*tail).next;
                if head == tail {
                    self.fragment.tail = core::ptr::null_mut();
                } else {
                    (*tail).next = (*head).next;
                }
                MbufHeader::into_block_allocation(head)
            };
            let mut chunk = Block { allocation: ManuallyDrop::new(allocation) };
            if chunk.is_mapping() && !chunk.give_to_pool() {
                self.chunk = Some(chunk);
            }
        } else {
            return Returned { done: true, bytes: 0 };
        }
        Returned { done: false, bytes }
    }
}

impl<A: TermAlloc + ?Sized> TermAlloc for &mut A {
    #[inline]
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        (**self).alloc_words(words)
    }

    #[cfg(any(target_arch = "wasm32", test))]
    #[inline]
    fn reserve_bignum(&mut self, max_limbs: usize) -> Option<BignumSlot<'_>> {
        (**self).reserve_bignum(max_limbs)
    }

    #[inline]
    fn track_offheap(&mut self, obj: *mut u64) {
        (**self).track_offheap(obj);
    }
}

impl TermAlloc for HeapFrag {
    #[inline]
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        if !self.tail.is_null() {
            unsafe {
                let used = (*self.tail).used_words as usize;
                if let Some(next_used) = used.checked_add(words) {
                    if next_used <= MbufHeader::payload_cap(self.tail) {
                        let next_used_u32 = u32::try_from(next_used)
                            .expect("MbufHeader used_words exceeds u32::MAX");
                        let p = MbufHeader::data_start(self.tail).add(used);
                        (*self.tail).used_words = next_used_u32;
                        return p;
                    }
                }
            }
        }
        self.alloc_words_slow(words)
    }

    #[inline]
    fn track_offheap(&mut self, obj: *mut u64) {
        assert!(
            !self.tail.is_null(),
            "track_offheap called on empty HeapFrag"
        );
        unsafe { (*self.tail).mso.push(obj) };
    }
}

impl Drop for HeapFrag {
    #[inline]
    fn drop(&mut self) {
        if !self.tail.is_null() {
            self.drop_non_empty();
        }
    }
}

/// The off-heap header referenced by a refc-binary or resource heap object.
///
/// # Safety
/// `obj` must point at the header word of a live `HDR_REFC_BIN` / `HDR_RESOURCE_BIN` object.
pub unsafe fn offheap_of(obj: *const u64) -> *mut OffHeapHeader {
    offheap_of_with_subtag(obj, header_subtag(*obj))
}

#[inline]
unsafe fn offheap_of_with_subtag(obj: *const u64, subtag: u64) -> *mut OffHeapHeader {
    if subtag == abi::HDR_REFC_BIN {
        *obj.add(2) as *mut OffHeapHeader
    } else {
        *obj.add(1) as *mut OffHeapHeader
    }
}

/// Virtual heap words charged by a live refc binary or resource (its payload and the
/// storage the payload owns); other off-heap objects are tracked for reference counting
/// without charging the binary heap.
pub(crate) unsafe fn offheap_binary_words(obj: *const u64) -> usize {
    let bytes = match header_subtag(*obj) {
        abi::HDR_REFC_BIN => Eterm::make_boxed(obj).word(0) as usize,
        abi::HDR_RESOURCE_BIN => {
            let hdr = offheap_of_with_subtag(obj, abi::HDR_RESOURCE_BIN)
                .cast::<crate::nif::resource::ResourceHdr>();
            (*hdr).size.saturating_add((*hdr).owned_bytes)
        }
        _ => 0,
    };
    bytes / std::mem::size_of::<Eterm>()
}

/// `(identity, byte size, reference count)` of a refc binary MSO entry, for
/// `process_info(Pid, binary)`; None for other off-heap objects (resources).
///
/// # Safety
/// `obj` must be a live MSO entry of the inspected process.
pub(crate) unsafe fn refc_binary_info(obj: *const u64) -> Option<(usize, usize, usize)> {
    if header_subtag(*obj) != abi::HDR_REFC_BIN {
        return None;
    }
    let oh = offheap_of_with_subtag(obj, abi::HDR_REFC_BIN);
    let size = Eterm::make_boxed(obj).word(0) as usize;
    Some((oh as usize, size, (*oh).refc().load(Ordering::Relaxed)))
}

/// Increments an off-heap reference count.
///
/// # Safety
/// `oh` must be a live off-heap object.
pub unsafe fn offheap_incref(oh: *mut OffHeapHeader) {
    (*oh).refc().fetch_add(1, Ordering::Relaxed);
}

/// Decrements an off-heap reference count, destroying the object at zero.
///
/// # Safety
/// `oh` must be a live off-heap object and the caller must own one reference.
pub unsafe fn offheap_decref(oh: *mut OffHeapHeader) {
    if (*oh).refc().fetch_sub(1, Ordering::Release) == 1 {
        std::sync::atomic::fence(Ordering::Acquire);
        OffHeapHeader::destroy(oh);
    }
}

/// Releases the off-heap reference held by heap object `obj`.
///
/// # Safety
/// `obj` must be an MSO-tracked object still owning its reference.
pub unsafe fn release_offheap_obj(obj: *mut u64) {
    offheap_decref(offheap_of(obj));
}

// ------------------------------------------------------------------------------------------
// Literal areas: static constant pools emitted by the compiler. Never copied or collected.
// ------------------------------------------------------------------------------------------

struct LiteralArea {
    start: usize,
    end: usize,
    next: Option<&'static LiteralArea>,
}

// Literal pools live for the life of the process. Keep their descriptors for that
// long too, so readers can follow a published list without locking or reclamation.
// Static AOT programs register at most two areas (read-only + materialized storage):
// when both segments live in the image `.rodata`, the `[LITERAL_MIN, LITERAL_MAX)`
// bounding box rejects heap pointers in two integer comparisons; when `storage_base`
// is `mmap`'d across the heap address space, the two inline slots still avoid
// pointer-chasing heap-allocated `LiteralArea` nodes.
static LITERAL_MIN: AtomicUsize = AtomicUsize::new(usize::MAX);
static LITERAL_MAX: AtomicUsize = AtomicUsize::new(0);
// Bounds of the literal flat maps whose keys are out of order, empty when there are none (the usual
// case: `erlc` writes the keys in order). `flatmap_put1_thunk` leaves the maps between them to the
// slow path, which orders the copy. Only ever widened, before a map of the area can be reached.
pub(crate) static UNORDERED_LITERAL_MIN: AtomicUsize = AtomicUsize::new(usize::MAX);
pub(crate) static UNORDERED_LITERAL_MAX: AtomicUsize = AtomicUsize::new(0);
static INLINE_LITERALS: [(AtomicUsize, AtomicUsize); 2] = [
    (AtomicUsize::new(0), AtomicUsize::new(0)),
    (AtomicUsize::new(0), AtomicUsize::new(0)),
];
static LITERALS: AtomicPtr<LiteralArea> = AtomicPtr::new(core::ptr::null_mut());
static LITERAL_WRITER: Mutex<()> = Mutex::new(());
static LITERAL_BYTES: AtomicUsize = AtomicUsize::new(0);

/// The registered literal areas (`rt_calls`).
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn literal_areas() -> Vec<(usize, usize)> {
    // SAFETY: descriptors are never freed.
    let first = unsafe { LITERALS.load(Ordering::Acquire).as_ref() };
    let linked = std::iter::successors(first, |area| area.next).map(|area| (area.start, area.end));
    let inline = INLINE_LITERALS.iter().map(|(start, end)| (start.load(Ordering::Acquire), end.load(Ordering::Acquire)));
    linked.chain(inline).filter(|(start, end)| start < end).collect()
}

/// Bytes of the registered literal areas.
pub(crate) fn literal_bytes() -> usize {
    LITERAL_BYTES.load(Ordering::Relaxed)
}

/// Registers a read-only literal area `[start, start+len_bytes)` (compiled constant pool). Any of its
/// maps may be out of order: for a program's own areas see [`register_program_literals`].
pub fn register_literal_area(start: usize, len_bytes: usize) {
    add_literal_area(start, len_bytes);
    if let Some(end) = start.checked_add(len_bytes) {
        widen_unordered_literals(start, end);
    }
}

/// Registers the literal areas `(start, length in bytes)` of a program and finds the flat maps in
/// them whose keys are out of order.
///
/// # Safety
/// Each area is mapped, 8-byte aligned and holds whole literal objects one after the other; the
/// program's atoms are registered (they order atom keys).
pub(crate) unsafe fn register_program_literals(areas: &[(usize, usize)]) {
    // All of them first: a key in one area can be a literal of another.
    for &(start, len) in areas {
        add_literal_area(start, len);
    }
    for &(start, len) in areas {
        if let Some((min, max)) = unsafe { unordered_literal_maps(start, start + len) } {
            widen_unordered_literals(min, max);
        }
    }
}

fn widen_unordered_literals(start: usize, end: usize) {
    if start < end {
        UNORDERED_LITERAL_MIN.fetch_min(start, Ordering::Release);
        UNORDERED_LITERAL_MAX.fetch_max(end, Ordering::Release);
    }
}

/// The bounds of the flat maps in `[start, end)` whose keys are out of order; the whole range when
/// it does not divide into objects.
///
/// # Safety
/// As for [`register_program_literals`].
pub(crate) unsafe fn unordered_literal_maps(start: usize, end: usize) -> Option<(usize, usize)> {
    let (mut at, mut found) = (start, None);
    while at < end {
        let word = unsafe { *(at as *const u64) };
        // A cons cell has no header word.
        let words = if is_header_word(word) { 1 + header_arity(word) } else { 2 };
        let Some(next) = words.checked_mul(8).and_then(|n| at.checked_add(n)).filter(|&n| n <= end) else {
            return Some((start, end));
        };
        if is_header_word(word)
            && header_subtag(word) == abi::HDR_MAP
            && !crate::map::flat_keys_in_order(Eterm::make_boxed(at as *const u64))
        {
            found = Some((found.map_or(at, |(min, _)| min), next));
        }
        at = next;
    }
    found
}

fn add_literal_area(start: usize, len_bytes: usize) {
    let Some(end) = start.checked_add(len_bytes).filter(|&end| end > start) else {
        return;
    };
    let _writer = LITERAL_WRITER.lock().unwrap_or_else(|e| e.into_inner());
    LITERAL_BYTES.fetch_add(len_bytes, Ordering::Relaxed);
    let mut stored_inline = false;
    for (slot_start, slot_end) in &INLINE_LITERALS {
        if slot_end.load(Ordering::Relaxed) == 0 {
            slot_start.store(start, Ordering::Relaxed);
            slot_end.store(end, Ordering::Release);
            stored_inline = true;
            break;
        }
    }
    if !stored_inline {
        let next = unsafe { LITERALS.load(Ordering::Relaxed).as_ref() };
        let area = Box::new(LiteralArea { start, end, next });
        LITERALS.store(Box::into_raw(area), Ordering::Release);
    }
    LITERAL_MIN.fetch_min(start, Ordering::Release);
    LITERAL_MAX.fetch_max(end, Ordering::Release);
}

#[cold]
#[inline(never)]
fn is_literal_chain(addr: usize, mut area: Option<&LiteralArea>) -> bool {
    while let Some(range) = area {
        if addr >= range.start && addr < range.end {
            return true;
        }
        area = range.next;
    }
    false
}

#[inline]
fn is_literal_in_bounds(addr: usize) -> bool {
    let e0 = INLINE_LITERALS[0].1.load(Ordering::Acquire);
    if e0 != 0 && addr >= INLINE_LITERALS[0].0.load(Ordering::Relaxed) && addr < e0 {
        return true;
    }
    let e1 = INLINE_LITERALS[1].1.load(Ordering::Acquire);
    if e1 != 0 && addr >= INLINE_LITERALS[1].0.load(Ordering::Relaxed) && addr < e1 {
        return true;
    }
    let overflow = LITERALS.load(Ordering::Acquire);
    if overflow.is_null() {
        return false;
    }
    is_literal_chain(addr, unsafe { overflow.as_ref() })
}

#[inline]
pub fn is_literal(addr: usize) -> bool {
    let max = LITERAL_MAX.load(Ordering::Acquire);
    let min = LITERAL_MIN.load(Ordering::Acquire);
    if addr >= max || addr < min {
        return false;
    }
    is_literal_in_bounds(addr)
}

/// Read-only bounding-box snapshot of registered literal ranges for a single term traversal.
///
/// Any term already held by the caller can only reference literal areas whose
/// `register_literal` published with `Release` before the term was constructed,
/// so capturing `(min, span)` once with `Acquire` at traversal entry rejects
/// non-literal heap pointers in two register instructions without per-child
/// atomic loads, falling back to `is_literal_in_bounds` only when an address
/// lies within `[min, max)`.
#[derive(Clone, Copy)]
pub(crate) struct LiteralSnapshot {
    min: usize,
    span: usize,
}

impl LiteralSnapshot {
    #[inline(always)]
    fn capture() -> Self {
        // Even if a concurrent `register_literal_area` is mid-way between its `fetch_min`
        // and `fetch_max` updates, the caller's already-constructed term cannot reference
        // that in-flight literal area; both bounds already enclose every previously
        // published area because `LITERAL_MIN` only decreases and `LITERAL_MAX` only increases.
        let max = LITERAL_MAX.load(Ordering::Acquire);
        let min = LITERAL_MIN.load(Ordering::Acquire);
        if max <= min {
            Self { min: 0, span: 0 }
        } else {
            Self {
                min,
                span: max - min,
            }
        }
    }

    #[inline(always)]
    fn is_literal(&self, addr: usize) -> bool {
        if addr.wrapping_sub(self.min) >= self.span {
            return false;
        }
        is_literal_in_bounds(addr)
    }

    #[inline(always)]
    fn needs_copy(&self, t: Eterm) -> bool {
        (t.is_cons() || t.is_boxed()) && !self.is_literal(t.ptr_addr())
    }
}

#[cfg(test)]
mod literal_tests {
    use super::*;

    #[test]
    fn literal_ranges_keep_gaps_and_publish_concurrent_registrations() {
        const FIRST: usize = 0x1000;
        const SECOND: usize = 0x2000;
        let first = || {
            register_literal_area(FIRST, 0x100);
            register_literal_area(FIRST + 0x20, 0x20);
        };
        let second = || register_literal_area(SECOND, 0x100);
        #[cfg(not(target_arch = "wasm32"))]
        std::thread::scope(|threads| {
            threads.spawn(first);
            threads.spawn(second);
        });
        #[cfg(target_arch = "wasm32")]
        {
            first();
            second();
        }
        // Cover production `is_literal`, `is_literal_in_bounds`, and `LiteralSnapshot`
        // across inline slots 0/1, gaps, overflow chain, and out-of-bounds addresses.
        const THIRD: usize = 0x3000;
        register_literal_area(THIRD, 0x80);
        let snap = LiteralSnapshot::capture();
        for addr in [FIRST, FIRST + 0xff, SECOND, SECOND + 0xff, THIRD, THIRD + 0x7f] {
            assert!(is_literal(addr));
            assert!(is_literal_in_bounds(addr));
            assert!(snap.is_literal(addr));
        }
        for addr in [
            FIRST - 1,
            FIRST + 0x100,
            SECOND - 1,
            SECOND + 0x100,
            THIRD - 1,
            THIRD + 0x80,
        ] {
            assert!(!is_literal(addr));
            assert!(!is_literal_in_bounds(addr));
            assert!(!snap.is_literal(addr));
        }
    }
}

// ------------------------------------------------------------------------------------------
// Construction helpers
// ------------------------------------------------------------------------------------------

/// A copy of `tuple` with element `index` (0-based, in range) replaced by `value`, and
/// `extra` appended: `setelement/3` and `append_element/2` without a temporary buffer.
pub fn copy_tuple_with<A: TermAlloc + ?Sized>(
    a: &mut A,
    tuple: Eterm,
    replace: Option<(usize, Eterm)>,
    extra: Option<Eterm>,
) -> Eterm {
    let elems = tuple.tuple_elems();
    let n = elems.len() + usize::from(extra.is_some());
    let p = a.alloc_words(1 + n);
    unsafe {
        *p = header(abi::HDR_TUPLE, n);
        core::ptr::copy_nonoverlapping(elems.as_ptr().cast::<u64>(), p.add(1), elems.len());
        if let Some((i, v)) = replace {
            *p.add(1 + i) = v.0;
        }
        if let Some(v) = extra {
            *p.add(n) = v.0;
        }
    }
    Eterm::make_boxed(p)
}

/// Split a signed or unsigned 64-bit microsecond count into the Erlang timestamp fields.
pub(crate) fn timestamp_parts(micros: i128) -> [i64; 3] {
    const MICROS_PER_SECOND: i128 = 1_000_000;
    const SECONDS_PER_MEGASECOND: i128 = 1_000_000;
    let seconds = micros / MICROS_PER_SECOND;
    [
        (seconds / SECONDS_PER_MEGASECOND) as i64,
        (seconds % SECONDS_PER_MEGASECOND) as i64,
        (micros % MICROS_PER_SECOND) as i64,
    ]
}

const fn tuple_header(arity: usize) -> u64 {
    header(abi::HDR_TUPLE, arity)
}

pub fn make_tuple<A: TermAlloc + ?Sized>(a: &mut A, elems: &[Eterm]) -> Eterm {
    let p = a.alloc_words(1 + elems.len());
    unsafe {
        *p = tuple_header(elems.len());
        for (i, e) in elems.iter().enumerate() {
            *p.add(1 + i) = e.0;
        }
    }
    Eterm::make_boxed(p)
}

/// `{A, B, {A, B, ... Last}}` of so many pairs, in one piece.
pub(crate) fn make_pair_chain<A: TermAlloc + ?Sized>(a: &mut A, pairs: &[(Eterm, Eterm)], last: Eterm) -> Eterm {
    const LINK: usize = 4;
    if pairs.is_empty() {
        return last;
    }
    let mut link = a.alloc_words(LINK * pairs.len());
    let mut out = last;
    for &(first, second) in pairs.iter().rev() {
        // SAFETY: there are as many words for each.
        unsafe {
            link.cast::<[u64; LINK]>().write([header(abi::HDR_TUPLE, LINK - 1), first.0, second.0, out.0]);
            out = Eterm::make_boxed(link);
            link = link.add(LINK);
        }
    }
    out
}

/// An unpublished tuple whose slots are initialized in bounded batches.
pub(crate) struct TupleBuilder {
    tuple: Eterm,
    arity: usize,
    filled: usize,
}

impl TupleBuilder {
    /// The caller keeps the process heap live and non-moving until `finish`.
    pub(crate) fn new(p: &mut impl TermAlloc, arity: usize) -> Self {
        Self::of(p, tuple_header(arity), arity)
    }

    /// The same for what is laid out as a tuple, but for its `header`.
    pub(crate) fn of(p: &mut impl TermAlloc, header: u64, arity: usize) -> Self {
        let ptr = p.alloc_words(arity + 1);
        unsafe { ptr.write(header) };
        Self {
            tuple: Eterm::make_boxed(ptr),
            arity,
            filled: 0,
        }
    }

    pub(crate) fn push(&mut self, value: Eterm) {
        assert!(self.filled < self.arity);
        unsafe { self.tuple.boxed_ptr().add(self.filled + 1).write(value.0) };
        self.filled += 1;
    }

    pub(crate) fn extend(&mut self, values: &[Eterm]) {
        assert!(values.len() <= self.remaining());
        let to = unsafe { self.tuple.boxed_ptr().add(self.filled + 1) };
        unsafe { core::ptr::copy_nonoverlapping(values.as_ptr().cast::<u64>(), to, values.len()) };
        self.filled += values.len();
    }

    pub(crate) fn replace(&mut self, index: usize, value: Eterm) -> bool {
        if index >= self.filled {
            return false;
        }
        unsafe { self.tuple.boxed_ptr().add(index + 1).write(value.0) };
        true
    }

    pub(crate) fn filled(&self) -> usize {
        self.filled
    }

    pub(crate) fn remaining(&self) -> usize {
        self.arity - self.filled
    }

    pub(crate) fn finish(self) -> Eterm {
        assert_eq!(self.filled, self.arity);
        self.tuple
    }
}

pub fn make_cons<A: TermAlloc + ?Sized>(a: &mut A, head: Eterm, tail: Eterm) -> Eterm {
    let p = a.alloc_words(2);
    unsafe {
        *p = head.0;
        *p.add(1) = tail.0;
    }
    Eterm::make_cons(p)
}

/// Builds a proper list `[e0, e1, ...]` with tail `tail`.
pub fn make_list_with_tail<A: TermAlloc + ?Sized>(
    a: &mut A,
    elems: &[Eterm],
    tail: Eterm,
) -> Eterm {
    if elems.is_empty() {
        return tail;
    }
    let p = a.alloc_words(2 * elems.len());
    unsafe {
        for (i, e) in elems.iter().enumerate() {
            let c = p.add(2 * i);
            *c = e.0;
            *c.add(1) = if i + 1 == elems.len() {
                tail.0
            } else {
                Eterm::make_cons(p.add(2 * (i + 1))).0
            };
        }
    }
    Eterm::make_cons(p)
}

/// Copies the first `len` cells of `list` (which must have at least that many) into one
/// fresh block, ending in `tail`: the `++` copy, one pass, no temporary buffer.
pub fn copy_list_prefix<A: TermAlloc + ?Sized>(
    a: &mut A,
    list: Eterm,
    len: usize,
    tail: Eterm,
) -> Eterm {
    if len == 0 {
        return tail;
    }
    let p = a.alloc_words(2 * len);
    let mut src = list;
    unsafe {
        for i in 0..len {
            debug_assert!(src.is_cons());
            let c = p.add(2 * i);
            *c = src.head().0;
            *c.add(1) = if i + 1 == len {
                tail.0
            } else {
                Eterm::make_cons(p.add(2 * (i + 1))).0
            };
            src = src.tail();
        }
    }
    Eterm::make_cons(p)
}

/// Builds a list front to back while its elements are produced. The destination
/// must remain live and non-moving until `finish` (including across BIF traps).
pub struct ListBuilder {
    head: Eterm,
    last: Eterm,
}

impl Default for ListBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ListBuilder {
    pub fn new() -> Self {
        Self {
            head: Eterm::NIL,
            last: Eterm::NIL,
        }
    }
    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.head.is_nil()
    }

    pub fn push<A: TermAlloc + ?Sized>(&mut self, a: &mut A, elem: Eterm) {
        self.extend(a, &[elem]);
    }
    pub fn extend<A: TermAlloc + ?Sized>(&mut self, a: &mut A, elems: &[Eterm]) {
        if elems.is_empty() {
            return;
        }
        let first = make_list(a, elems);
        self.append(first, elems.len());
    }
    pub(crate) fn extend_bytes<A: TermAlloc + ?Sized>(&mut self, a: &mut A, bytes: &[u8]) {
        if !bytes.is_empty() {
            let first = make_bytelist(a, bytes);
            self.append(first, bytes.len());
        }
    }
    /// `first` is a new list of `len` elements, whose cells are in one allocation in their order.
    fn append(&mut self, first: Eterm, len: usize) {
        if self.last.is_nil() {
            self.head = first;
        } else {
            unsafe { *self.last.cons_ptr().add(1) = first.0 };
        }
        self.last = Eterm::make_cons(unsafe { first.cons_ptr().add(2 * (len - 1)) });
    }
    /// The list built so far, ending in `tail`.
    pub fn finish(self, tail: Eterm) -> Eterm {
        if self.last.is_nil() {
            return tail;
        }
        unsafe { *self.last.cons_ptr().add(1) = tail.0 };
        self.head
    }
}

pub fn make_list<A: TermAlloc + ?Sized>(a: &mut A, elems: &[Eterm]) -> Eterm {
    make_list_with_tail(a, elems, Eterm::NIL)
}

pub fn make_float<A: TermAlloc + ?Sized>(a: &mut A, f: f64) -> Eterm {
    let p = a.alloc_words(2);
    unsafe {
        *p = header(abi::HDR_FLOAT, 1);
        *p.add(1) = f.to_bits();
    }
    Eterm::make_boxed(p)
}

pub fn make_int<A: TermAlloc + ?Sized>(a: &mut A, v: i64) -> Eterm {
    match Eterm::from_small(v) {
        Some(t) => t,
        None => make_bignum(a, v < 0, &[v.unsigned_abs()]),
    }
}

pub fn make_int_i128<A: TermAlloc + ?Sized>(a: &mut A, v: i128) -> Eterm {
    if v >= term::MIN_SMALL as i128 && v <= term::MAX_SMALL as i128 {
        return Eterm::small(v as i64);
    }
    let m = v.unsigned_abs();
    make_bignum(a, v < 0, &[m as u64, (m >> 64) as u64])
}

pub fn make_uint<A: TermAlloc + ?Sized>(a: &mut A, v: u64) -> Eterm {
    if v <= term::MAX_SMALL as u64 {
        Eterm::small(v as i64)
    } else {
        make_bignum(a, false, &[v])
    }
}

fn bignum_header(negative: bool, limbs: usize) -> u64 {
    header(
        if negative {
            abi::HDR_BIGNUM_NEG
        } else {
            abi::HDR_BIGNUM_POS
        },
        limbs,
    )
}

/// An unpublished bignum, initialized a small block at a time.
pub(crate) struct BignumBuilder {
    term: Eterm,
    count: usize,
    filled: usize,
}

impl BignumBuilder {
    pub(crate) fn new(a: &mut impl TermAlloc, neg: bool, count: usize) -> Self {
        let ptr = a.alloc_words(1 + count);
        unsafe { ptr.write(bignum_header(neg, count)) };
        Self {
            term: Eterm::make_boxed(ptr),
            count,
            filled: 0,
        }
    }

    pub(crate) fn extend(&mut self, limbs: &[u64]) -> bool {
        assert_eq!(limbs.len(), self.count);
        let end = (self.filled + 64).min(self.count);
        self.write_limbs(&limbs[self.filled..end])
    }

    pub(crate) fn write_limbs(&mut self, limbs: &[u64]) -> bool {
        assert!(limbs.len() <= self.count - self.filled);
        // The builder is unpublished and its backing heap stays fixed.
        unsafe {
            core::ptr::copy_nonoverlapping(
                limbs.as_ptr(),
                self.term.boxed_ptr().add(1 + self.filled),
                limbs.len(),
            )
        };
        self.filled += limbs.len();
        self.filled == self.count
    }

    pub(crate) fn finish(self) -> Eterm {
        assert_eq!(self.count, self.filled);
        self.term
    }
}

/// An unpublished span at the young heap top. Dropping it leaves the heap
/// unchanged. Finishing commits only the initialized words of a boxed result.
#[cfg(any(target_arch = "wasm32", test))]
pub struct BignumSlot<'a> {
    ctx: &'a mut crate::process::ProcessCtx,
    max_limbs: usize,
}

#[cfg(any(target_arch = "wasm32", test))]
impl<'a> BignumSlot<'a> {
    /// SAFETY: top through limit must be writable space in the process's
    /// current young heap and unavailable to other allocators during the borrow.
    #[inline]
    pub(crate) unsafe fn reserve(
        ctx: &'a mut crate::process::ProcessCtx,
        max_limbs: usize,
    ) -> Option<Self> {
        let available = (ctx.heap_limit() as usize).checked_sub(ctx.heap_top() as usize)? / 8;
        (max_limbs < available).then_some(Self { ctx, max_limbs })
    }

    #[inline]
    pub(crate) fn limbs(&mut self) -> &mut [core::mem::MaybeUninit<u64>] {
        // SAFETY: reserve checked space for a header and max_limbs; the
        // exclusive borrow keeps the allocation unpublished and stable.
        unsafe {
            core::slice::from_raw_parts_mut(self.ctx.heap_top().add(1).cast(), self.max_limbs)
        }
    }

    /// SAFETY: every limb in 0..initialized must have been written.
    #[inline]
    pub(crate) unsafe fn finish(self, neg: bool, initialized: usize) -> Eterm {
        assert!(initialized <= self.max_limbs);
        let top = self.ctx.heap_top();
        let mut limbs = unsafe { core::slice::from_raw_parts(top.add(1), initialized) };
        while let Some((&0, rest)) = limbs.split_last() {
            limbs = rest;
        }
        let small = match limbs {
            [] => Some(Eterm::small(0)),
            [m] => i64::try_from(*m).ok().and_then(|magnitude| {
                Eterm::from_small(if neg { -magnitude } else { magnitude })
            }),
            _ => None,
        };
        if let Some(small) = small {
            return small;
        }
        let len = limbs.len();
        unsafe {
            top.write(bignum_header(neg, len));
            self.ctx.set_heap_top(top.add(1 + len));
        }
        Eterm::make_boxed(top)
    }
}

/// Builds an integer from sign + little-endian magnitude, normalizing to a small if it fits.
pub fn make_bignum<A: TermAlloc + ?Sized>(a: &mut A, neg: bool, limbs: &[u64]) -> Eterm {
    let mut n = limbs.len();
    while n > 0 && limbs[n - 1] == 0 {
        n -= 1;
    }
    if n == 0 {
        return Eterm::small(0);
    }
    if n == 1 {
        let m = limbs[0];
        if !neg && m <= term::MAX_SMALL as u64 {
            return Eterm::small(m as i64);
        }
        if neg && m <= (1u64 << 59) {
            return Eterm::small((m as i64).wrapping_neg());
        }
    }
    let p = a.alloc_words(1 + n);
    unsafe {
        *p = bignum_header(neg, n);
        core::ptr::copy_nonoverlapping(limbs.as_ptr(), p.add(1), n);
    }
    Eterm::make_boxed(p)
}

pub fn make_ref<A: TermAlloc + ?Sized>(a: &mut A, id: u64, owner_pid: u64) -> Eterm {
    let p = a.alloc_words(3);
    unsafe {
        *p = header(abi::HDR_REF, 2);
        *p.add(1) = id;
        *p.add(2) = owner_pid;
    }
    Eterm::make_boxed(p)
}

pub fn make_export<A: TermAlloc + ?Sized>(a: &mut A, m: Eterm, f: Eterm, arity: u32) -> Eterm {
    let p = a.alloc_words(4);
    unsafe {
        *p = header(abi::HDR_EXPORT, 3);
        *p.add(1) = m.0;
        *p.add(2) = f.0;
        *p.add(3) = Eterm::small(arity as i64).0;
    }
    Eterm::make_boxed(p)
}

/// Builds a closure object referencing `entry` with the given free variables.
pub fn make_fun<A: TermAlloc + ?Sized>(
    a: &mut A,
    entry: *const term::FunEntry,
    free: &[Eterm],
) -> Eterm {
    let p = alloc_fun(a, entry, free.len());
    unsafe {
        for (i, v) in free.iter().enumerate() {
            *p.add(2 + i) = v.0;
        }
    }
    Eterm::make_boxed(p)
}

#[inline]
fn alloc_fun<A: TermAlloc + ?Sized>(
    a: &mut A,
    entry: *const term::FunEntry,
    nfree: usize,
) -> *mut u64 {
    let p = a.alloc_words(2 + nfree);
    unsafe {
        *p = header(abi::HDR_FUN, 1 + nfree);
        *p.add(1) = entry as u64;
    }
    p
}

#[inline]
pub(crate) fn make_fun_from_x(
    process: &mut crate::process::Process,
    entry: *const term::FunEntry,
    nfree: usize,
) -> Eterm {
    assert!(nfree <= abi::CTX_X_MAX_ARGS);
    let p = alloc_fun(process, entry, nfree);
    if nfree == 0 {
        return Eterm::make_boxed(p);
    }
    let inline = nfree.min(abi::CTX_X_REG_COUNT);
    // Process heap allocation can spill into a fragment, but cannot collect
    // or relocate the inline/overflow register storage. The new object is
    // disjoint from both register banks.
    unsafe {
        let dest = p.add(2);
        core::ptr::copy_nonoverlapping(process.ctx.x_regs.as_ptr(), dest, inline);
        if nfree > inline {
            core::ptr::copy_nonoverlapping(process.ctx.x_extra(), dest.add(inline), nfree - inline);
        }
    }
    Eterm::make_boxed(p)
}

/// Builds a binary: heap binary when `<= 64` bytes, otherwise a refc binary.
pub fn make_binary<A: TermAlloc + ?Sized>(a: &mut A, bytes: &[u8]) -> Eterm {
    if bytes.len() <= term::HEAP_BIN_LIMIT {
        let (term, dst) = crate::binary::alloc_heap_binary(a, bytes.len());
        if !bytes.is_empty() {
            unsafe {
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len());
            }
        }
        term
    } else {
        make_refc_binary(a, RcBinary::from_slice_inline(bytes), bytes.len())
    }
}

/// Wraps an owned `RcBinary` (one reference transferred) into a ProcBin heap object.
pub fn make_refc_binary<A: TermAlloc + ?Sized>(
    a: &mut A,
    rc: *mut RcBinary,
    byte_size: usize,
) -> Eterm {
    let p = a.alloc_words(3);
    unsafe {
        *p = header(abi::HDR_REFC_BIN, 2);
        *p.add(1) = byte_size as u64;
        *p.add(REFC_BIN_BLOB) = rc as u64;
    }
    a.track_offheap(p);
    Eterm::make_boxed(p)
}

/// [`make_refc_binary`] for a binary `byte_size` bytes long whose allocator is charged only
/// `charged_bytes` of it (an in-place append charges the bytes it adds). The ProcBin is
/// registered at `charged_bytes`, then given its real size. That relies on every allocator
/// reading the size word either inside `track_offheap` (a process charges it there) or only
/// after this returns (a fragment is charged when a process absorbs it, for the full size).
pub(crate) fn make_refc_binary_charged<A: TermAlloc + ?Sized>(
    a: &mut A,
    rc: *mut RcBinary,
    byte_size: usize,
    charged_bytes: usize,
) -> Eterm {
    let binary = make_refc_binary(a, rc, charged_bytes);
    // SAFETY: `binary` is the ProcBin just built, its size word right after the header.
    unsafe { *binary.boxed_ptr().add(1) = byte_size as u64 };
    binary
}

/// Builds a tuple and its referenced ProcBin in a single allocation. Registering the
/// binary can tighten a process's heap limit, so both objects must be reserved first.
pub(crate) fn make_refc_binary_pair<A: TermAlloc + ?Sized>(
    a: &mut A,
    owned: crate::binary::OwnedRcBinary,
    byte_size: usize,
    immediate: Eterm,
    binary_first: bool,
) -> Eterm {
    let base = a.alloc_words(6);
    let mut pair = Bump {
        cur: base,
        end: unsafe { base.add(6) },
        remaining: 6,
        alloc: a,
    };
    let binary = make_refc_binary(&mut pair, owned.into_raw(), byte_size);
    let fields = if binary_first {
        [binary, immediate]
    } else {
        [immediate, binary]
    };
    make_tuple(&mut pair, &fields)
}

/// Builds a binary from an owned `Vec` without copying when it is large.
pub fn make_binary_from_vec<A: TermAlloc + ?Sized>(a: &mut A, v: Vec<u8>) -> Eterm {
    if v.len() <= term::HEAP_BIN_LIMIT {
        make_binary(a, &v)
    } else {
        let n = v.len();
        make_refc_binary(a, RcBinary::from_vec(v), n)
    }
}

/// Sub-binary `[bit_offset, bit_offset + bit_size)` of a heap/refc binary `orig`.
pub fn make_sub_binary<A: TermAlloc + ?Sized>(
    a: &mut A,
    orig: Eterm,
    bit_offset: u64,
    bit_size: u64,
) -> Eterm {
    let p = a.alloc_words(4);
    unsafe {
        *p = header(abi::HDR_SUB_BIN, 3);
        *p.add(SUB_BIN_SIZE) = bit_size;
        *p.add(SUB_BIN_OFFSET) = bit_offset;
        *p.add(SUB_BIN_ORIG) = orig.0;
    }
    Eterm::make_boxed(p)
}

/// Erlang charlist (list of Unicode code points).
pub fn make_charlist<A: TermAlloc + ?Sized>(a: &mut A, s: &str) -> Eterm {
    let elems: Vec<Eterm> = s.chars().map(|c| Eterm::small(c as i64)).collect();
    make_list(a, &elems)
}

pub fn make_bytelist<A: TermAlloc + ?Sized>(a: &mut A, bytes: &[u8]) -> Eterm {
    if bytes.is_empty() {
        return Eterm::NIL;
    }
    let base = a.alloc_words(bytes.len() * 2);
    for (i, &c) in bytes.iter().enumerate() {
        unsafe {
            let cell = base.add(i * 2);
            *cell = Eterm::small(c as i64).0;
            *cell.add(1) = if i + 1 < bytes.len() {
                Eterm::make_cons(base.add((i + 1) * 2)).0
            } else {
                Eterm::NIL.0
            };
        }
    }
    Eterm::make_cons(base)
}

// ------------------------------------------------------------------------------------------
// Deep copy (send path)
// ------------------------------------------------------------------------------------------

#[inline]
fn needs_copy(t: Eterm) -> bool {
    (t.is_cons() || t.is_boxed()) && !is_literal(t.ptr_addr())
}

/// Payload indices that hold terms. Map metadata is a small integer or a raw
/// key count in a read-only literal, and fun entry pointers are also raw words.
#[inline]
fn boxed_child_words(header: u64) -> core::ops::Range<usize> {
    match header_subtag(header) {
        abi::HDR_TUPLE
        | abi::HDR_NATIVE_RECORD
        | abi::HDR_EXPORT
        | abi::HDR_EXT_PID
        | abi::HDR_EXT_PORT
        | abi::HDR_EXT_REF => 0..header_arity(header),
        abi::HDR_MAP | abi::HDR_FUN => 1..header_arity(header),
        abi::HDR_SUB_BIN => 2..3,
        _ => 0..0,
    }
}

#[inline]
fn boxed_children(t: Eterm, header: u64) -> &'static [u64] {
    &t.payload()[boxed_child_words(header)]
}

/// Visits the direct term children of an object without modifying its storage.
pub(crate) fn for_each_child(t: Eterm, mut visit: impl FnMut(Eterm)) {
    if t.is_cons() {
        visit(t.head());
        visit(t.tail());
    } else if t.is_boxed() {
        for &word in boxed_children(t, t.header()) {
            visit(Eterm(word));
        }
    }
}

#[derive(Clone, Copy)]
enum SizeFrame {
    Term(Eterm),
    Children(&'static [u64]),
}

/// The size of a term too large for its scope (`scope::meter`), here and below, with or without
/// more added: nothing can be made of that size.
const REFUSED: usize = 1 << (usize::BITS - 2);

/// Number of words `copy_term` will allocate for `t` (no sharing preservation).
pub fn size_of_term(t: Eterm) -> usize {
    copy_words(t).unwrap_or(0)
}

/// [`size_of_term`], or `None` if `t` is too large for its scope: then a copy is [`stub`]'s, in all
/// that follow.
pub(crate) fn copy_words(t: Eterm) -> Option<usize> {
    if !t.is_cons() && !t.is_boxed() {
        return Some(0);
    }
    let lits = LiteralSnapshot::capture();
    let words = size_term_from(t, 0, &lits);
    (words < REFUSED).then_some(words)
}

/// Stands for a copy of `t` that would be too large. The scope is ending, and the caller finds the
/// kind of term it expects: a tuple of that arity, a map, a list.
#[cold]
pub(crate) fn stub<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A) -> Eterm {
    let confined = scope::confined().expect("the root scope refuses no copy");
    (confined.stub)(t, &mut &mut *a)
}

pub(crate) fn stub_of(t: Eterm, a: &mut dyn TermAlloc) -> Eterm {
    if t.is_tuple() {
        let elems: Vec<_> = t.tuple_elems().iter().map(|e| if e.is_immed() { *e } else { Eterm::NIL }).collect();
        return make_tuple(a, &elems);
    }
    if t.is_map() {
        return crate::map::empty(a);
    }
    Eterm::NIL
}

#[inline]
fn size_term_from(t: Eterm, total: usize, lits: &LiteralSnapshot) -> usize {
    size_from::<false>(t, total, lits, 0)
}

#[inline]
fn size_from<const BOUNDED: bool>(t: Eterm, mut total: usize, lits: &LiteralSnapshot, most: usize) -> usize {
    if !lits.needs_copy(t) {
        return total;
    }
    if t.is_cons() {
        let mut list = t;
        loop {
            if lits.needs_copy(list.head()) {
                return size_nested::<BOUNDED>(list, &[], total, lits, most);
            }
            total += 2;
            if BOUNDED && total > most {
                return REFUSED;
            }
            list = list.tail();
            if !lits.needs_copy(list) {
                return total;
            }
            if !list.is_cons() {
                return size_boxed::<BOUNDED>(list, total, lits, most);
            }
        }
    }
    size_boxed::<BOUNDED>(t, total, lits, most)
}

#[inline]
fn size_boxed<const BOUNDED: bool>(t: Eterm, total: usize, lits: &LiteralSnapshot, most: usize) -> usize {
    let header = t.header();
    size_children::<BOUNDED>(boxed_children(t, header), total + 1 + header_arity(header), lits, most)
}

#[inline]
fn size_children<const BOUNDED: bool>(mut children: &'static [u64], mut total: usize, lits: &LiteralSnapshot, most: usize) -> usize {
    if BOUNDED && total > most {
        return REFUSED;
    }
    while let Some((&word, rest)) = children.split_first() {
        let child = Eterm(word);
        if lits.needs_copy(child) {
            if child.is_cons() {
                return size_nested::<BOUNDED>(child, rest, total, lits, most);
            }
            let header = child.header();
            if !boxed_child_words(header).is_empty() {
                return size_nested::<BOUNDED>(child, rest, total, lits, most);
            }
            total += 1 + header_arity(header);
            if BOUNDED && total > most {
                return REFUSED;
            }
        }
        children = rest;
    }
    total
}

#[inline]
fn size_nested<const BOUNDED: bool>(
    t: Eterm, siblings: &'static [u64], total: usize, lits: &LiteralSnapshot, most: usize,
) -> usize {
    if BOUNDED {
        size_walk(t, siblings, total, lits, CopyLimit(most - total))
    } else {
        size_compound(t, siblings, total, lits)
    }
}

#[inline(never)]
fn size_compound(t: Eterm, siblings: &'static [u64], total: usize, lits: &LiteralSnapshot) -> usize {
    match scope::confined() {
        None => size_walk(t, siblings, total, lits, Free),
        Some(confined) => (confined.size)(t, siblings, total, lits),
    }
}

/// Goes through no more words than these.
struct CopyLimit(usize);

impl Walk for CopyLimit {
    #[inline(always)]
    fn goes(&mut self, words: usize) -> bool {
        let left = self.0.checked_sub(words);
        self.0 = left.unwrap_or(0);
        left.is_some()
    }
}

#[inline]
pub(crate) fn copy_words_bounded(term: Eterm, most: usize) -> Option<usize> {
    if term.is_immed() {
        return Some(0);
    }
    let words = size_from::<true>(term, 0, &LiteralSnapshot::capture(), most);
    (words < REFUSED).then_some(words)
}

/// [`size_compound`] in a scope with a limit.
pub(crate) fn size_metered(t: Eterm, siblings: &'static [u64], total: usize, lits: &LiteralSnapshot) -> usize {
    size_walk(t, siblings, total, lits, Meter::new())
}

fn size_walk<W: Walk>(
    t: Eterm,
    mut siblings: &'static [u64],
    mut total: usize,
    lits: &LiteralSnapshot,
    mut walk: W,
) -> usize {
    let mut stack = term::InlineStack::new();
    let mut cur = t;
    loop {
        if lits.needs_copy(cur) {
            if cur.is_cons() {
                total += 2;
                if !walk.goes(2) {
                    return REFUSED;
                }
                let head = cur.head();
                let tail = cur.tail();
                if lits.needs_copy(head) {
                    // Immediate tails need no space and no continuation.
                    if tail.is_cons() || tail.is_boxed() {
                        if !siblings.is_empty() {
                            stack.push(SizeFrame::Children(siblings));
                            siblings = &[];
                        }
                        stack.push(SizeFrame::Term(tail));
                    }
                    cur = head;
                } else {
                    cur = tail;
                }
                continue;
            }
            let hdr = cur.header();
            total += 1 + header_arity(hdr);
            if !walk.goes(1 + header_arity(hdr)) {
                return REFUSED;
            }
            if let Some((&first, rest)) = boxed_children(cur, hdr).split_first() {
                if !rest.is_empty() {
                    // Keep one cursor per level even for wide tuples and flatmaps.
                    if !siblings.is_empty() {
                        stack.push(SizeFrame::Children(siblings));
                    }
                    siblings = rest;
                }
                cur = Eterm(first);
                continue;
            }
        }
        if siblings.is_empty() {
            match stack.pop() {
                Some(SizeFrame::Term(next)) => {
                    cur = next;
                    continue;
                }
                Some(SizeFrame::Children(next)) => siblings = next,
                None => return total,
            }
        }
        cur = Eterm(siblings[0]);
        siblings = &siblings[1..];
    }
}

/// Retains and registers an off-heap reference if `dest` is a copied `HDR_REFC_BIN` or
/// `HDR_RESOURCE_BIN` header.
///
/// # Safety
/// `dest` must point at a freshly copied canonical boxed header word.
pub(crate) unsafe fn retain_copied_offheap<A: TermAlloc + ?Sized>(a: &mut A, dest: *mut u64) {
    retain_copied_offheap_with_header(a, dest, *dest);
}

#[inline]
fn is_offheap_subtag(subtag: u64) -> bool {
    matches!(subtag, abi::HDR_REFC_BIN | abi::HDR_RESOURCE_BIN)
}

#[inline]
unsafe fn retain_copied_offheap_with_header<A: TermAlloc + ?Sized>(
    a: &mut A,
    dest: *mut u64,
    header: u64,
) {
    let st = header_subtag(header);
    if is_offheap_subtag(st) {
        offheap_incref(offheap_of_with_subtag(dest, st));
        a.track_offheap(dest);
    }
}

#[cold]
#[inline(never)]
unsafe fn copy_words_bulk(src: *const u64, dst: *mut u64, words: usize) {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, words) };
}

const INLINE_BOXED_WORDS: usize = 8;

/// Copies a boxed heap object of `n` words (`n >= 1`) whose header word was already loaded.
/// Small objects (`n <= 8`: floats, 2..7-tuples, refs, refc/sub binaries, small maps) copy
/// inline without a dynamic `libc memmove`/`memcpy` call; larger objects call the cold bulk
/// helper so register allocation in hot loops (`Collector::scan`, `plan_fragment_copy`) is not
/// polluted by `memcpy` clobbers.
///
/// # Safety
/// - `n >= 1` and `header == *src`.
/// - `src` and `dst` must be 8-byte aligned, valid for reads/writes of `n` `u64` words, and
///   non-overlapping.
#[inline(always)]
pub(crate) unsafe fn copy_boxed_words(src: *const u64, dst: *mut u64, header: u64, n: usize) {
    unsafe { copy_boxed_words_or(src, dst, header, n, || copy_words_bulk(src.add(1), dst.add(1), n - 1)) }
}

/// [`copy_boxed_words`] with `bulk` to see to all but the header of an object of more than 8 words.
///
/// # Safety
/// As [`copy_boxed_words`].
#[inline(always)]
pub(crate) unsafe fn copy_boxed_words_or(
    src: *const u64,
    dst: *mut u64,
    header: u64,
    n: usize,
    bulk: impl FnOnce(),
) {
    debug_assert!(n >= 1);
    unsafe {
        *dst = header;
        match n {
            1 => {}
            2 => {
                *dst.add(1) = *src.add(1);
            }
            3 => {
                *dst.add(1) = *src.add(1);
                *dst.add(2) = *src.add(2);
            }
            4 => {
                *dst.add(1) = *src.add(1);
                *dst.add(2) = *src.add(2);
                *dst.add(3) = *src.add(3);
            }
            5..=INLINE_BOXED_WORDS => {
                *dst.add(1) = *src.add(1);
                *dst.add(2) = *src.add(2);
                *dst.add(3) = *src.add(3);
                *dst.add(4) = *src.add(4);
                if n >= 6 {
                    *dst.add(5) = *src.add(5);
                }
                if n >= 7 {
                    *dst.add(6) = *src.add(6);
                }
                if n >= 8 {
                    *dst.add(7) = *src.add(7);
                }
            }
            _ => bulk(),
        }
    }
}

/// Copies one object shallowly into `a` (children still point at the source).
pub(crate) fn copy_shallow<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A) -> Eterm {
    if !needs_copy(t) {
        return t;
    }
    copy_shallow_unchecked(t, a)
}

#[inline(always)]
fn copy_shallow_with<A: TermAlloc + ?Sized>(
    t: Eterm,
    a: &mut A,
    lits: &LiteralSnapshot,
) -> Eterm {
    if !lits.needs_copy(t) {
        return t;
    }
    copy_shallow_unchecked(t, a)
}

fn copy_shallow_unchecked<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A) -> Eterm {
    unsafe {
        if t.is_cons() {
            let p = a.alloc_words(2);
            let src = t.cons_ptr();
            *p = *src;
            *p.add(1) = *src.add(1);
            return Eterm::make_cons(p);
        }
        let src = t.boxed_ptr();
        let header = *src;
        let n = 1 + header_arity(header);
        let p = a.alloc_words(n);
        copy_boxed_words(src, p, header, n);
        retain_copied_offheap_with_header(a, p, header);
        Eterm::make_boxed(p)
    }
}

/// Cheney-scans `[from, to)` (freshly copied words) fixing children via `fix`.
///
/// # Safety
/// The range must contain well-formed copied objects.
#[inline(always)]
pub(crate) unsafe fn scan_range_with<F: FnMut(&mut u64)>(from: *mut u64, to: *mut u64, mut fix: F) {
    unsafe {
        scan_range_while(from, to, |child| {
            fix(child);
            true
        })
    };
}

/// [`scan_range_with`] until `fix` returns `false` for a child, or an object ends at `to` or past
/// it; where the scan goes on. That may be in the middle of a tuple: what is left of it are terms,
/// and read like those of cons cells. Any other object has few children, and is left at its end.
///
/// # Safety
/// The range must contain well-formed copied objects, or start where a scan of them stopped.
#[inline(always)]
pub(crate) unsafe fn scan_range_while<F: FnMut(&mut u64) -> bool>(
    from: *mut u64,
    to: *mut u64,
    mut fix: F,
) -> *mut u64 {
    let mut p = from;
    while p < to {
        let w = *p;
        if is_header_word(w) {
            let arity = header_arity(w);
            let subtag = header_subtag(w);
            if subtag == abi::HDR_TUPLE {
                let mut child = p.add(1);
                let end = child.add(arity);
                while child < end {
                    let go = fix(&mut *child);
                    child = child.add(1);
                    if !go {
                        return child;
                    }
                }
            } else {
                let slots = boxed_child_words(w);
                if !slots.is_empty() {
                    let mut child = p.add(1 + slots.start);
                    let end = p.add(1 + slots.end);
                    let mut go = true;
                    while child < end {
                        go &= fix(&mut *child);
                        child = child.add(1);
                    }
                    if !go {
                        return p.add(1 + arity);
                    }
                }
            }
            p = p.add(1 + arity);
        } else {
            let go = fix(&mut *p);
            p = p.add(1);
            if !go {
                break;
            }
        }
    }
    p
}

/// Dynamic-dispatch wrapper over [`scan_range_with`] for non-GC callers.
///
/// # Safety
/// The range must contain well-formed copied objects.
pub(crate) unsafe fn scan_range(from: *mut u64, to: *mut u64, fix: &mut dyn FnMut(&mut u64)) {
    scan_range_with(from, to, fix);
}

/// Deep-copies `t` into a single pre-sized fragment.
pub fn copy_to_frag(t: Eterm) -> (Eterm, HeapFrag) {
    if !t.is_cons() && !t.is_boxed() {
        return (t, HeapFrag::new());
    }
    let lits = LiteralSnapshot::capture();
    if !lits.needs_copy(t) {
        return (t, HeapFrag::new());
    }
    if t.is_boxed() {
        if let Some(res) = try_copy_flat_tuple(t, &lits, None) {
            return res;
        }
    } else if let Some(res) = try_copy_flat_list(t, &lits, None) {
        return res;
    }
    if let Some(rest) = linear_cons_rest(t, &lits) {
        return copy_to_frag_sized(t, size_term_from(rest, 4, &lits), &lits);
    }
    plan_fragment_copy::<false>(t, &lits, 0).unwrap()
}

/// Upper bound (words) for O(1) in-lock copying via [`try_copy_small_owned`].
const SMALL_OWNED_COPY_MAX_WORDS: usize = 128;

/// Maximum cons-cell length for the O(1) flat-list fast path (`try_copy_flat_list`,
/// e.g. `[<<8B>>, sub_bin_1KiB]` or `[<<8B>> | sub_bin_1KiB]`).
const FLAT_LIST_MAX_LEN: usize = 8;

/// Strictly O(1) bounded (`<= 8` flat tuple/list elements, `<= 128` words / 1 KiB) two-pass
/// bounded, single-allocation copy safe to run under a shared registry shard read lock. Returns
/// `None` for long lists, maps, nested tuples, or larger terms so callers release the read lock
/// before deep-copying.
#[inline]
pub(crate) fn try_copy_small_owned(t: Eterm) -> Option<OwnedTerm> {
    if !t.is_boxed() && !t.is_cons() {
        return None;
    }
    let lits = LiteralSnapshot::capture();
    if !lits.needs_copy(t) {
        return Some(OwnedTerm::immediate(t));
    }
    let (term, frag) = if t.is_boxed() {
        try_copy_flat_tuple(t, &lits, Some(SMALL_OWNED_COPY_MAX_WORDS))?
    } else {
        try_copy_flat_list(t, &lits, Some(SMALL_OWNED_COPY_MAX_WORDS))?
    };
    Some(OwnedTerm { term, frag })
}

/// Like the flat tuple case of try_copy_small_owned, but always give
/// ETS a mutable root tuple even when the input is a literal.
pub(crate) fn try_copy_row(t: Eterm) -> Option<(Eterm, HeapFrag)> {
    let lits = LiteralSnapshot::capture();
    try_copy_flat_tuple(t, &lits, Some(SMALL_OWNED_COPY_MAX_WORDS))
        .or_else(|| plan_fragment_copy::<true>(t, &lits, SMALL_OWNED_COPY_MAX_WORDS))
}

/// Word count needed to copy a single flat leaf term (`immediate`, literal, `HeapBin`,
/// `RefcBin`, `Ref`, `Float`, `BigInt`, or 1-hop `SubBin`), or `None` if compound/unsupported.
#[inline]
fn flat_leaf_words(e: Eterm, lits: &LiteralSnapshot) -> Option<usize> {
    if !lits.needs_copy(e) {
        return Some(0);
    }
    if !e.is_boxed() {
        return None;
    }
    let ehdr = e.header();
    match header_subtag(ehdr) {
        abi::HDR_HEAP_BIN
        | abi::HDR_REFC_BIN
        | abi::HDR_REF
        | abi::HDR_FLOAT
        | abi::HDR_BIGNUM_POS
        | abi::HDR_BIGNUM_NEG => Some(1 + header_arity(ehdr)),
        abi::HDR_SUB_BIN => {
            let n = 1 + header_arity(ehdr);
            debug_assert!(n > SUB_BIN_ORIG);
            let orig = e.word_term(SUB_BIN_ORIG - 1);
            if !lits.needs_copy(orig) {
                return Some(n);
            }
            if !orig.is_boxed() {
                return None;
            }
            let ohdr = orig.header();
            let osub = header_subtag(ohdr);
            if osub == abi::HDR_HEAP_BIN || osub == abi::HDR_REFC_BIN {
                Some(n + 1 + header_arity(ohdr))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Copies a single flat leaf term validated by [`flat_leaf_words`] into `*cursor`, advancing
/// `*cursor` and tracking any `RefcBin` MSO entry in `alloc`.
///
/// # Safety
/// `*cursor` must have at least `flat_leaf_words(e, lits)` writable words inside `alloc`.
#[inline]
unsafe fn copy_flat_leaf<A: TermAlloc + ?Sized>(
    e: Eterm,
    lits: &LiteralSnapshot,
    cursor: &mut *mut u64,
    alloc: &mut A,
) -> u64 {
    if !lits.needs_copy(e) {
        return e.0;
    }
    let src = e.boxed_ptr();
    let ehdr = *src;
    let n = 1 + header_arity(ehdr);
    let sub = header_subtag(ehdr);
    let elem_dst = *cursor;
    copy_boxed_words(src, elem_dst, ehdr, n);
    *cursor = elem_dst.add(n);
    if sub == abi::HDR_REFC_BIN {
        offheap_incref(offheap_of_with_subtag(elem_dst, abi::HDR_REFC_BIN));
        alloc.track_offheap(elem_dst);
    } else if sub == abi::HDR_SUB_BIN {
        let orig = Eterm(*src.add(SUB_BIN_ORIG));
        if lits.needs_copy(orig) {
            let osrc = orig.boxed_ptr();
            let ohdr = *osrc;
            let on = 1 + header_arity(ohdr);
            let orig_dst = *cursor;
            copy_boxed_words(osrc, orig_dst, ohdr, on);
            if header_subtag(ohdr) == abi::HDR_REFC_BIN {
                offheap_incref(offheap_of_with_subtag(orig_dst, abi::HDR_REFC_BIN));
                alloc.track_offheap(orig_dst);
            }
            *elem_dst.add(SUB_BIN_ORIG) = Eterm::make_boxed(orig_dst).0;
            *cursor = orig_dst.add(on);
        }
    }
    Eterm::make_boxed(elem_dst).0
}

/// Word count needed to copy a flat cons list of `1..=FLAT_LIST_MAX_LEN` cells whose elements
/// (and optional improper tail) are flat leaves validated by [`flat_leaf_words`].
#[inline]
fn flat_list_words(mut cur: Eterm, lits: &LiteralSnapshot) -> Option<(usize, usize)> {
    let mut len = 0usize;
    let mut total = 0usize;
    while cur.is_cons() && lits.needs_copy(cur) {
        if len >= FLAT_LIST_MAX_LEN {
            return None;
        }
        total += 2 + flat_leaf_words(cur.head(), lits)?;
        len += 1;
        cur = cur.tail();
    }
    if len == 0 {
        return None;
    }
    total += flat_leaf_words(cur, lits)?;
    Some((len, total))
}

/// Copies a flat cons list validated by [`flat_list_words`] into `*cursor`, advancing `*cursor`.
///
/// # Safety
/// `*cursor` must have at least `total_words` writable words inside `frag`.
#[inline]
unsafe fn copy_flat_list_into(
    mut cur: Eterm,
    len: usize,
    lits: &LiteralSnapshot,
    cursor: &mut *mut u64,
    frag: &mut HeapFrag,
) -> u64 {
    let cells_base = *cursor;
    *cursor = cells_base.add(2 * len);
    for i in 0..len {
        let head = cur.head();
        cur = cur.tail();
        let cell = cells_base.add(2 * i);
        *cell = copy_flat_leaf(head, lits, cursor, frag);
        *cell.add(1) = if i + 1 < len {
            Eterm::make_cons(cells_base.add(2 * (i + 1))).0
        } else {
            copy_flat_leaf(cur, lits, cursor, frag)
        };
    }
    Eterm::make_cons(cells_base).0
}

/// Two-pass bounded, single-allocation fast path for small flat cons lists (`1..=8` cells,
/// proper or leaf-tailed) such as 2-segment iolists `[<<8B>>, sub_bin_1KiB]` or
/// `[<<8B>> | sub_bin_1KiB]`, bypassing the 112-entry `plan_fragment_copy` stack table.
#[inline(never)]
fn try_copy_flat_list(
    t: Eterm,
    lits: &LiteralSnapshot,
    max_words: Option<usize>,
) -> Option<(Eterm, HeapFrag)> {
    let (len, total_words) = flat_list_words(t, lits)?;
    if max_words.is_some_and(|limit| total_words > limit) {
        return None;
    }
    let (mut frag, base) = HeapFrag::for_copy(total_words);
    let mut cursor = base;
    // SAFETY: `base` has `total_words` writable words inside `frag`'s single chunk.
    let copied = unsafe { copy_flat_list_into(t, len, lits, &mut cursor, &mut frag) };
    debug_assert_eq!(cursor, unsafe { base.add(total_words) });
    Some((Eterm(copied), frag))
}

/// Word count needed to copy a small flat tuple (arity 1..=8) whose elements are flat leaves
/// validated by [`flat_leaf_words`], or `None` if compound/unsupported.
#[inline]
fn flat_tuple_words(t: Eterm, lits: &LiteralSnapshot) -> Option<usize> {
    if !t.is_tuple() {
        return None;
    }
    let hdr = t.header();
    let arity = header_arity(hdr);
    if arity == 0 || arity > 8 {
        return None;
    }
    let mut total_words = 1 + arity;
    for &e in t.tuple_elems() {
        if !e.is_immed() {
            total_words += flat_leaf_words(e, lits)?;
        }
    }
    Some(total_words)
}

/// Copies a small flat tuple validated by [`flat_tuple_words`] into `*cursor`, advancing `*cursor`.
///
/// # Safety
/// `*cursor` must have at least `flat_tuple_words(t, lits)` writable words inside `alloc`.
#[inline]
unsafe fn copy_flat_tuple_into<A: TermAlloc + ?Sized>(
    t: Eterm,
    lits: &LiteralSnapshot,
    cursor: &mut *mut u64,
    alloc: &mut A,
) -> u64 {
    let hdr = t.header();
    let arity = header_arity(hdr);
    let elems = t.tuple_elems();
    let base = *cursor;
    *base = hdr;
    *cursor = base.add(1 + arity);
    for (i, &e) in elems.iter().enumerate() {
        *base.add(1 + i) = if e.is_immed() { e.0 } else { copy_flat_leaf(e, lits, cursor, alloc) };
    }
    Eterm::make_boxed(base).0
}

/// Word count needed to copy either a flat leaf or a small flat tuple (arity 1..=8).
#[inline]
fn flat_item_words(t: Eterm, lits: &LiteralSnapshot) -> Option<usize> {
    if !lits.needs_copy(t) {
        return Some(0);
    }
    if t.is_tuple() {
        flat_tuple_words(t, lits)
    } else {
        flat_leaf_words(t, lits)
    }
}

/// Copies a term validated by [`flat_item_words`] into `*cursor`, advancing `*cursor`.
///
/// # Safety
/// `*cursor` must have at least `flat_item_words(t, lits)` writable words inside `alloc`.
#[inline]
unsafe fn copy_flat_item_into<A: TermAlloc + ?Sized>(
    t: Eterm,
    lits: &LiteralSnapshot,
    cursor: &mut *mut u64,
    alloc: &mut A,
) -> u64 {
    if !lits.needs_copy(t) {
        return t.0;
    }
    if t.is_tuple() {
        copy_flat_tuple_into(t, lits, cursor, alloc)
    } else {
        copy_flat_leaf(t, lits, cursor, alloc)
    }
}

/// Single-pass fast path for small flat tuples (arity 1..=8) whose elements are
/// immediates, literals, flat leaf boxed terms (`Ref`, `Float`, `BigInt`, `HeapBin`,
/// `ProcBin`), or 1-hop `SubBin`s rooted in a literal, `HeapBin`, or `ProcBin`
/// (e.g. `{Tag, From, Ref, Slice}`, `{Ref, Reply}`, `{msg, Topic, Bin}`), bypassing
/// the 112-entry `plan_fragment_copy` stack table.
#[inline]
fn try_copy_flat_tuple(
    t: Eterm,
    lits: &LiteralSnapshot,
    max_words: Option<usize>,
) -> Option<(Eterm, HeapFrag)> {
    let total_words = flat_tuple_words(t, lits)?;
    if max_words.is_some_and(|limit| total_words > limit) {
        return None;
    }
    let (mut frag, base) = HeapFrag::for_copy(total_words);
    let mut cursor = base;
    // SAFETY: `base` has `total_words` writable words inside `frag`'s single chunk.
    let copied = unsafe { copy_flat_tuple_into(t, lits, &mut cursor, &mut frag) };
    debug_assert_eq!(cursor, unsafe { base.add(total_words) });
    Some((Eterm(copied), frag))
}

/// Two consecutive copied cons cells with shared or immediate heads can use
/// the existing linear sizer without storing a plan entry for each cell.
#[inline]
fn linear_cons_rest(t: Eterm, lits: &LiteralSnapshot) -> Option<Eterm> {
    if t.is_cons() && !lits.needs_copy(t.head()) {
        let next = t.tail();
        if next.is_cons() && lits.needs_copy(next) && !lits.needs_copy(next.head()) {
            return Some(next.tail());
        }
    }
    None
}

fn copy_to_frag_sized(t: Eterm, size: usize, lits: &LiteralSnapshot) -> (Eterm, HeapFrag) {
    if size >= REFUSED {
        let mut frag = HeapFrag::new();
        return (stub(t, &mut frag), frag);
    }
    let mut frag = HeapFrag::with_capacity(size);
    let root = copy_sized_term_with(t, &mut frag, size, lits);
    debug_assert_eq!(frag.used_words(), size);
    (root, frag)
}

#[inline]
fn copy_sized_for_plan<const BOUNDED: bool>(t: Eterm, words: usize, lits: &LiteralSnapshot) -> Option<(Eterm, HeapFrag)> {
    if BOUNDED {
        if words >= REFUSED {
            return None;
        }
        let mut frag = HeapFrag { tail: MbufHeader::allocate::<false>(words) };
        let term = copy_sized_term_with(t, &mut frag, words, lits);
        Some((term, frag))
    } else {
        Some(copy_to_frag_sized(t, words, lits))
    }
}

/// Records each small message object's destination while sizing the copy. Once
/// the exact space is reserved, the copy can install references without walking
/// or reclassifying children again. If the plan fills, finish sizing only the
/// child ranges it has not visited, then use the streaming copier.
fn plan_fragment_copy<const BOUNDED: bool>(
    t: Eterm, lits: &LiteralSnapshot, most: usize,
) -> Option<(Eterm, HeapFrag)> {
    use core::mem::MaybeUninit;

    // Match the fragment pool ceiling so medium-sized OTP/broker messages
    // (tuples/records/maps with up to 112 sub-objects, including embedded lists)
    // copy in a single pass instead of overflowing to two-pass `size_compound` + `copy_sized_term`.
    const MAX_WORDS: usize = FRAG_POOL_MAX_WORDS;
    const _: () = assert!(MAX_WORDS <= u16::MAX as usize);
    const MAX_ENTRIES: usize = 112;

    #[derive(Clone, Copy)]
    struct Object {
        term: Eterm,
        words: u16,
        start: u16,
        link: u16,
    }

    #[inline(always)]
    fn object_words(term: Eterm) -> usize {
        if term.is_cons() {
            2
        } else {
            1 + header_arity(term.header())
        }
    }

    #[inline(always)]
    fn object_children(term: Eterm) -> (&'static [u64], usize) {
        if term.is_cons() {
            // SAFETY: a cons has exactly two live term slots.
            (unsafe { core::slice::from_raw_parts(term.cons_ptr(), 2) }, 0)
        } else {
            let slots = boxed_child_words(term.header());
            let first = 1 + slots.start;
            (&term.payload()[slots], first)
        }
    }

    let root_words = object_words(t);
    if BOUNDED && root_words > most {
        return None;
    }
    if root_words > MAX_WORDS {
        let words = size_children::<BOUNDED>(object_children(t).0, root_words, lits, most);
        return copy_sized_for_plan::<BOUNDED>(t, words, lits);
    }
    let mut entries = [MaybeUninit::<Object>::uninit(); MAX_ENTRIES];
    entries[0].write(Object {
        term: t,
        words: root_words as u16,
        start: 0,
        link: 0,
    });
    let mut words = root_words;
    let mut tail = 1;
    let mut head = 0;
    while head < tail {
        // Entries are initialized before extending tail.
        let entry = unsafe { entries[head].assume_init_read() };
        let (children, first_slot) = object_children(entry.term);
        for (slot, &word) in children.iter().enumerate() {
            let child = Eterm(word);
            if !lits.needs_copy(child) {
                continue;
            }
            let next_words = object_words(child);
            let next_start = words;
            words += next_words;
            if BOUNDED && words > most {
                return None;
            }
            if tail < MAX_ENTRIES && words <= MAX_WORDS {
                entries[tail].write(Object {
                    term: child,
                    words: next_words as u16,
                    start: next_start as u16,
                    link: (entry.start as usize + first_slot + slot) as u16,
                });
                tail += 1;
                continue;
            }
            words = size_children::<BOUNDED>(object_children(child).0, words, lits, most);
            // Earlier slots and queued object headers are already counted.
            words = size_children::<BOUNDED>(&children[slot + 1..], words, lits, most);
            for queued in &entries[head + 1..tail] {
                // SAFETY: all entries before tail have been initialized.
                let queued = unsafe { queued.assume_init_read() };
                words = size_children::<BOUNDED>(object_children(queued.term).0, words, lits, most);
            }
            return copy_sized_for_plan::<BOUNDED>(t, words, lits);
        }
        head += 1;
    }

    let (mut frag, base) = HeapFrag::for_copy(words);
    let mut copied = t;
    // SAFETY: every copied object and every link occupies its assigned space
    // in this fragment. Input objects remain live and separate during the copy.
    unsafe {
        for (index, slot) in entries[..tail].iter().enumerate() {
            let entry = slot.assume_init_read();
            let dest = base.add(entry.start as usize);
            let term = if entry.term.is_cons() {
                let src = entry.term.cons_ptr();
                *dest = *src;
                *dest.add(1) = *src.add(1);
                Eterm::make_cons(dest)
            } else {
                let src = entry.term.boxed_ptr();
                let header = *src;
                copy_boxed_words(src, dest, header, entry.words as usize);
                retain_copied_offheap_with_header(&mut frag, dest, header);
                Eterm::make_boxed(dest)
            };
            if index == 0 {
                copied = term;
            } else {
                base.add(entry.link as usize).write(term.0);
            }
        }
    }
    Some((copied, frag))
}

#[inline]
fn copy_term_with_lits<A: TermAlloc + ?Sized>(
    t: Eterm,
    a: &mut A,
    lits: &LiteralSnapshot,
    words: impl FnOnce() -> usize,
) -> Eterm {
    if !t.is_cons() && !t.is_boxed() {
        return t;
    }
    if !lits.needs_copy(t) {
        return t;
    }
    if let Some(words) = flat_item_words(t, lits) {
        let base = a.alloc_words(words);
        let mut cursor = base;
        // SAFETY: `base` has `words` writable words allocated from `a`.
        let copied = unsafe { copy_flat_item_into(t, lits, &mut cursor, a) };
        debug_assert_eq!(cursor, unsafe { base.add(words) });
        return Eterm(copied);
    }
    copy_sized_term_with(t, a, words(), lits)
}

/// The child's heap was sized by `copy_words`. Keep the flat copy path,
/// but never walk a compound argument a second time to size it.
pub(crate) fn copy_sized_arg(t: Eterm, a: &mut impl TermAlloc, words: usize) -> Eterm {
    if words == 0 {
        return t;
    }
    if t.is_boxed() && words == 1 + header_arity(t.header()) {
        // The exact count fits in the root object. Every child is shareable.
        return copy_shallow_unchecked(t, a);
    }
    copy_term_with_lits(t, a, &LiteralSnapshot::capture(), || words)
}

/// Deep-copies `t` into `a`. The allocator must hand out one contiguous region for the
/// whole copy (pre-size it with [`size_of_term`]), which both fragments and process heaps do
/// once capacity is reserved.
pub fn copy_term<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A) -> Eterm {
    if !t.is_cons() && !t.is_boxed() {
        return t;
    }
    let lits = LiteralSnapshot::capture();
    copy_term_with_lits(t, a, &lits, || size_term_from(t, 0, &lits))
}

/// Copies a slice/iterator of terms into a newly constructed proper list in `a` under a single
/// `LiteralSnapshot`, using the flat-item fast path per element without forcing a large upfront
/// multi-object `alloc_words` that could spill the entire list out of the young heap's tail.
pub(crate) fn copy_term_list<A: TermAlloc + ?Sized>(
    terms: impl DoubleEndedIterator<Item = Eterm> + ExactSizeIterator,
    a: &mut A,
) -> Eterm {
    if terms.len() == 0 {
        return Eterm::NIL;
    }
    let lits = LiteralSnapshot::capture();
    let mut list = Eterm::NIL;
    for t in terms.rev() {
        let copied = copy_term_with_lits(t, a, &lits, || size_term_from(t, 0, &lits));
        list = make_cons(a, copied, list);
    }
    list
}

/// Copies a term using the exact word count returned by `size_of_term`.
pub(crate) fn copy_sized_term<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A, size: usize) -> Eterm {
    if size == 0 {
        return t;
    }
    let lits = LiteralSnapshot::capture();
    copy_sized_term_with(t, a, size, &lits)
}

/// [`copy_sized_term`] for what is a tuple most often, and not a large one.
#[inline]
pub(crate) fn copy_sized_tuple<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A, size: usize) -> Eterm {
    // It is all there is to copy if no more was counted.
    if t.is_tuple() && size == 1 + t.arity() {
        return make_tuple(a, t.tuple_elems());
    }
    copy_sized_term(t, a, size)
}

/// Identifies the term fields in one complete copied object.
#[inline(always)]
unsafe fn copied_object_slots(object: *mut u64) -> (*mut u64, *mut u64, usize) {
    let word = unsafe { *object };
    if is_header_word(word) {
        let next = unsafe { object.add(1 + header_arity(word)) };
        let slots = boxed_child_words(word);
        (next, unsafe { object.add(1 + slots.start) }, slots.len())
    } else {
        (unsafe { object.add(2) }, object, 2)
    }
}

fn copy_sized_term_with<A: TermAlloc + ?Sized>(
    t: Eterm,
    a: &mut A,
    size: usize,
    lits: &LiteralSnapshot,
) -> Eterm {
    if size == 0 {
        return t;
    }
    if size >= REFUSED {
        return stub(t, a);
    }
    // Reserve the region up front, then hand out slices of it from a bump allocator.
    let base = a.alloc_words(size);
    let mut bump = Bump {
        cur: base,
        end: unsafe { base.add(size) },
        remaining: size,
        alloc: a,
    };
    let root = copy_shallow_with(t, &mut bump, lits);
    unsafe {
        let mut scan = base;
        while scan < bump.cur {
            let (next, fields, count) = copied_object_slots(scan);
            scan = next;
            let children = std::slice::from_raw_parts_mut(fields, count);
            for slot in children {
                let child = Eterm(*slot);
                if !child.is_immed() {
                    *slot = copy_shallow_with(child, &mut bump, lits).0;
                }
            }
        }
    }
    debug_assert_eq!(bump.cur, bump.end);
    root
}

struct Bump<'a, A: ?Sized> {
    cur: *mut u64,
    end: *mut u64,
    remaining: usize,
    alloc: &'a mut A,
}
impl<A: TermAlloc + ?Sized> TermAlloc for Bump<'_, A> {
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        let p = self.cur;
        self.remaining = self
            .remaining
            .checked_sub(words)
            .expect("copy_term size mismatch");
        self.cur = unsafe { p.add(words) };
        p
    }
    fn track_offheap(&mut self, obj: *mut u64) {
        self.alloc.track_offheap(obj);
    }
}

/// A message/term with the fragment that owns its storage.
pub struct OwnedTerm {
    pub term: Eterm,
    pub frag: HeapFrag,
}

unsafe impl Send for OwnedTerm {}

impl OwnedTerm {
    /// Gets the term while retaining its fragment in closure captures.
    pub(crate) fn term(&self) -> Eterm {
        self.term
    }

    pub fn immediate(t: Eterm) -> Self {
        debug_assert!(!needs_copy(t));
        OwnedTerm {
            term: t,
            frag: HeapFrag::new(),
        }
    }
    /// Wraps a term already allocated on the receiver's own heap (no external fragment).
    /// Caller MUST only push this into a mailbox using `MessageQueueData::OnHeap`.
    pub(crate) fn on_receiver_heap(term: Eterm) -> Self {
        OwnedTerm {
            term,
            frag: HeapFrag::new(),
        }
    }
    /// Deep-copies `t`.
    #[inline]
    pub fn copy_of(t: Eterm) -> Self {
        if t.is_immed() {
            return Self::immediate(t);
        }
        let (term, frag) = copy_to_frag(t);
        OwnedTerm { term, frag }
    }
    /// Uses the ordinary small-copy planner without switching to its unbounded fallback.
    pub(crate) fn try_copy_message(t: Eterm, most: usize) -> Option<Self> {
        let lits = LiteralSnapshot::capture();
        if !lits.needs_copy(t) {
            return Some(Self::immediate(t));
        }
        let limit = most.min(FRAG_POOL_MAX_WORDS);
        if t.is_boxed() {
            if let Some(owned) = Self::try_copy_single_box(t, limit) {
                return Some(owned);
            }
        }
        let limit = Some(limit);
        let (term, frag) = if t.is_cons() {
            try_copy_flat_list(t, &lits, limit)
        } else {
            try_copy_flat_tuple(t, &lits, limit)
        }.or_else(|| {
            if let Some(rest) = linear_cons_rest(t, &lits) {
                let words = size_from::<true>(rest, 4, &lits, most);
                if words > most {
                    return None;
                }
                return copy_sized_for_plan::<true>(t, words, &lits);
            }
            plan_fragment_copy::<true>(t, &lits, most)
        })?;
        Some(Self { term, frag })
    }

    /// Copies a box whose fields need no relocation. The payload bound also
    /// bounds inspection of its term slots.
    fn try_copy_single_box(t: Eterm, limit: usize) -> Option<Self> {
        const _: () = assert!(abi::TAG_PRIMARY_IMMED == abi::TAG_PRIMARY_MASK);
        let header = t.header();
        let words = 1 + header_arity(header);
        if words > limit {
            return None;
        }
        let children = &t.payload()[boxed_child_words(header)];
        let (groups, rest) = children.as_chunks::<4>();
        if !groups.iter().all(|&[a, b, c, d]| Eterm(a & b & c & d).is_immed())
            || !rest.iter().all(|&child| Eterm(child).is_immed())
        {
            return None;
        }
        let (mut frag, dest) = HeapFrag::for_copy(words);
        // SAFETY: the new fragment has room for the entire box, and all of its
        // term fields are immediate. Retain any off-heap owner before publishing.
        let term = unsafe {
            copy_boxed_words(t.boxed_ptr(), dest, header, words);
            retain_copied_offheap_with_header(&mut frag, dest, header);
            Eterm::make_boxed(dest)
        };
        Some(Self { term, frag })
    }

    /// Copies a term whose exact size has already been measured.
    pub(crate) fn copy_sized(t: Eterm, words: usize) -> Self {
        if words == 0 {
            return Self::immediate(t);
        }
        let (term, frag) = copy_sized_for_plan::<true>(t, words, &LiteralSnapshot::capture()).unwrap();
        Self { term, frag }
    }

    /// Writes what goes around the term, which stays where it is. It goes into the same fragment only
    /// while that is small: whatever does not fit into it takes a chunk twice as large.
    pub(crate) fn wrap(mut self, around: impl FnOnce(&mut HeapFrag, Eterm) -> Eterm) -> Self {
        // SAFETY: a nonempty fragment owns its chunks.
        if unsafe { self.frag.tail.as_ref() }.is_none_or(|tail| tail.alloc_words as usize <= FRAG_POOL_MAX_WORDS / 2) {
            self.term = around(&mut self.frag, self.term);
            return self;
        }
        let mut whole = Self::build(|frag| around(frag, self.term));
        whole.frag.absorb(self.frag);
        whole
    }

    /// Builds a term in a fresh fragment.
    pub fn build(f: impl FnOnce(&mut HeapFrag) -> Eterm) -> Self {
        let mut frag = HeapFrag::new();
        let term = f(&mut frag);
        OwnedTerm { term, frag }
    }
    /// Builds a term in a fresh fragment pre-sized to `words` (rounded into the
    /// power-of-two small fragment pool when `words <= FRAG_POOL_MAX_WORDS`).
    pub fn build_with_capacity(words: usize, f: impl FnOnce(&mut HeapFrag) -> Eterm) -> Self {
        let mut frag = HeapFrag::with_capacity(words);
        let term = f(&mut frag);
        OwnedTerm { term, frag }
    }
}

/// Convenience used by `binary`: number of bytes of `t` if it is a binary.
pub fn binary_bytes(t: Eterm) -> Option<Vec<u8>> {
    if t.is_binary() {
        Some(binary::to_bytes(t))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn timestamp_parts_at_carry_boundaries() {
        use super::timestamp_parts;

        assert_eq!(timestamp_parts(999_999), [0, 0, 999_999]);
        assert_eq!(timestamp_parts(1_000_000), [0, 1, 0]);
        assert_eq!(timestamp_parts(999_999_999_999), [0, 999_999, 999_999]);
        assert_eq!(timestamp_parts(1_000_000_000_000), [1, 0, 0]);
        assert_eq!(timestamp_parts(-1_000_001), [0, -1, -1]);
        assert_eq!(timestamp_parts(-1_000_000_000_001), [-1, 0, -1]);
        assert_eq!(timestamp_parts(i128::from(u64::MAX)), [18_446_744, 73_709, 551_615]);
    }

    fn in_fresh_block_pool(test: impl FnOnce() + Send + 'static) {
        #[cfg(not(target_arch = "wasm32"))]
        std::thread::spawn(test).join().unwrap();
        #[cfg(target_arch = "wasm32")]
        {
            let prior = super::BLOCK_POOL
                .replace((super::SmallBlockPool::new(), super::BlockPool::new()));
            test();
            super::BLOCK_POOL.set(prior);
        }
    }

    #[test]
    fn depot_classes_keep_separate_budgets() {
        // Classes do not crowd each other out: filling one size's budget leaves another
        // size's bucket accepting blocks (a private depot: other tests use the shared one).
        let a = super::small_class(256).unwrap();
        let b = super::small_class(233).unwrap();
        assert_ne!(a, b);
        assert_eq!(super::small_class(4), Some(0));
        assert_eq!(super::small_class(10946), Some(super::SMALL_CLASSES - 1));
        assert_eq!(super::small_class(17711), None);
        assert_eq!(super::small_class(100), None);
        in_fresh_block_pool(move || {
            let depot = super::SmallDepot {
                classes: [const {
                    super::DepotClass {
                        blocks: std::sync::Mutex::new(Vec::new()),
                        words: std::sync::atomic::AtomicUsize::new(0),
                    }
                }; super::SMALL_CLASSES],
            };
            let n = super::SMALL_DEPOT_CLASS_MAX_WORDS / 256 + 8;
            depot.put_class(a, 256, (0..n).map(|_| super::BlockAllocation::new(256)));
            let full = depot.classes[a]
                .words
                .load(std::sync::atomic::Ordering::Relaxed);
            assert!(full <= super::SMALL_DEPOT_CLASS_MAX_WORDS);
            assert!(
                full + 256 > super::SMALL_DEPOT_CLASS_MAX_WORDS,
                "class filled"
            );
            depot.put_class(b, 233, (0..4).map(|_| super::BlockAllocation::new(233)));
            assert_eq!(
                depot.classes[b]
                    .words
                    .load(std::sync::atomic::Ordering::Relaxed),
                4 * 233
            );
            // A refill takes from its own class only.
            let mut pool = super::SmallBlockPool::new();
            let got = depot.refill_class(&mut pool, b, 233).unwrap();
            assert_eq!(got.words, 233);
            assert!(pool.buckets[b].iter().all(|blk| blk.words == 233));
            assert!(pool.buckets[a].is_empty());
            assert_eq!(
                depot.classes[a]
                    .words
                    .load(std::sync::atomic::Ordering::Relaxed),
                full
            );
        });
    }
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn small_blocks_freed_on_one_thread_are_reused_on_another() {
        // A producer thread allocates message-sized blocks, a consumer thread frees them
        // (fan-out): the consumer's full pool hands its surplus to the depot, and a third
        // thread allocating the same size gets those blocks back instead of new memory.
        struct Blocks(Vec<super::Block>);
        unsafe impl Send for Blocks {}
        const WORDS: usize = 128;
        const N: usize = 4 * super::SMALL_POOL_MAX_BLOCKS;
        let made =
            std::thread::spawn(|| Blocks((0..N).map(|_| super::Block::new(WORDS)).collect()))
                .join()
                .unwrap();
        let freed: std::collections::HashSet<usize> =
            made.0.iter().map(|b| b.start() as usize).collect();
        std::thread::spawn(move || drop(made)).join().unwrap();
        let reused = std::thread::spawn(move || {
            let again: Vec<super::Block> = (0..N).map(|_| super::Block::new(WORDS)).collect();
            let hits = again
                .iter()
                .filter(|b| freed.contains(&(b.start() as usize)))
                .count();
            drop(again);
            hits
        })
        .join()
        .unwrap();
        assert!(
            reused >= super::SMALL_POOL_MAX_BLOCKS,
            "only {reused} of {N} blocks came back through the depot"
        );
    }

    use super::*;

    #[test]
    fn idle_reclaim_preserves_live_blocks_and_small_pool() {
        in_fresh_block_pool(|| {
            let live = Block::new(POOL_MIN_WORDS + 1);
            // SAFETY: the live block has at least one word.
            unsafe { live.start().write(42) };
            BLOCK_POOL.with(|pool| {
                let cls = small_class(4).unwrap();
                pool.borrow_mut().0.put(cls, BlockAllocation::new(4));
                pool.borrow_mut().1.put(
                    BlockAllocation::new(POOL_MIN_WORDS),
                    POOL_MAX_BLOCKS,
                    POOL_MAX_WORDS,
                );
            });

            release_idle_large_blocks();

            BLOCK_POOL.with(|pool| {
                let pool = pool.borrow();
                assert_eq!(pool.0.words, 4);
                assert!(pool.1.blocks.is_empty());
                assert_eq!(pool.1.words, 0);
            });
            // SAFETY: this word was initialized above and the live block still owns it.
            assert_eq!(unsafe { live.start().read() }, 42);
        });
    }

    #[test]
    fn drop_large_now_unmaps_without_pooling_and_preserves_small_pool() {
        in_fresh_block_pool(|| {
            release_idle_large_blocks();

            // Oversized blocks (> LOCAL_MAX_BLOCK_WORDS) must bypass SHARED_BLOCKS.
            let oversized = Block::new(LOCAL_MAX_BLOCK_WORDS + 7);
            let oversized_ptr = oversized.start();
            oversized.drop_large_now();
            BLOCK_POOL.with(|pool| {
                assert!(pool.borrow().1.blocks.is_empty());
            });
            assert!(!SHARED_BLOCKS
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .blocks
                .iter()
                .any(|(_, b)| b.ptr == oversized_ptr));

            let mut in_place = Block::new(LOCAL_MAX_BLOCK_WORDS + 13);
            let in_place_ptr = in_place.start();
            in_place.release_large_in_place();
            assert_eq!(in_place.words(), 0);
            drop(in_place);
            BLOCK_POOL.with(|pool| {
                assert!(pool.borrow().1.blocks.is_empty());
            });
            assert!(!SHARED_BLOCKS
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .blocks
                .iter()
                .any(|(_, b)| b.ptr == in_place_ptr));

            // Small blocks (< POOL_MIN_WORDS) still return to SmallBlockPool.
            let small = Block::new(16);
            small.drop_large_now();
            BLOCK_POOL.with(|pool| {
                assert!(pool.borrow().0.words >= 16);
            });
        });
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn shared_block_can_move_between_threads_without_remapping() {
        let shared = Mutex::new(SharedBlockPool {
            blocks: VecDeque::new(),
            words: 0,
        });
        std::thread::scope(|scope| {
            let address = scope
                .spawn(|| {
                    let block = BlockAllocation::new(POOL_MIN_WORDS);
                    let address = block.ptr as usize;
                    let mut pool = shared.lock().unwrap();
                    pool.words += block.words;
                    pool.blocks.push_back((Instant::now(), block));
                    address
                })
                .join()
                .unwrap();
            let mut pool = shared.lock().unwrap();
            assert!(pool.take(POOL_MIN_WORDS + 1).is_none());
            let transferred = pool.take(POOL_MIN_WORDS).unwrap();
            assert_eq!(transferred.ptr as usize, address);
            assert_eq!(pool.words, 0);
        });
    }

    #[test]
    fn copy_nested_term_exact_size() {
        let mut src = HeapFrag::new();
        let big = vec![7u8; 200];
        let bin = make_binary(&mut src, &big);
        let small = make_binary(&mut src, b"hi");
        let f = make_float(&mut src, 1.5);
        let inner = make_tuple(&mut src, &[Eterm::small(1), f, bin]);
        let l = make_list(&mut src, &[inner, small, Eterm::small(3)]);
        let (c, frag) = copy_to_frag(l);
        assert_eq!(frag.used_words(), size_of_term(l));
        assert!(term::eq_exact(c, l));
        assert_eq!(frag.mso_len(), 1);
        assert_ne!(c.0, l.0);
        assert_eq!(format!("{c}"), "[{1,1.5,<<7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7>>},<<\"hi\">>,3]");
        let rc = unsafe { offheap_of(bin.boxed_ptr()) };
        assert_eq!(unsafe { (*rc).refc().load(Ordering::Relaxed) }, 2);
        drop(frag);
        assert_eq!(unsafe { (*rc).refc().load(Ordering::Relaxed) }, 1);
    }

    #[test]
    fn short_message_copy_honors_the_word_limit_and_keeps_offheap_references() {
        let mut source = HeapFrag::new();
        let tuple = make_tuple(&mut source, &[Eterm::small(7); 63]);
        let binary = make_binary(&mut source, &[9; 256]);
        let nested = make_tuple(&mut source, &[binary]);
        let rc = unsafe { offheap_of(binary.boxed_ptr()).cast::<RcBinary>() };

        for (term, references) in [(tuple, 0), (binary, 1), (nested, 1)] {
            let words = size_of_term(term);
            assert!(OwnedTerm::try_copy_message(term, words - 1).is_none());
            assert_eq!(unsafe { RcBinary::refcount(rc) }, 1);

            let owned = OwnedTerm::try_copy_message(term, words).unwrap();
            assert!(term::eq_exact(term, owned.term));
            assert_ne!(term, owned.term);
            assert_eq!(owned.frag.used_words(), words);
            assert_eq!(owned.frag.chunk_count(), 1);
            assert_eq!(unsafe { RcBinary::refcount(rc) }, 1 + references);
            drop(owned);
            assert_eq!(unsafe { RcBinary::refcount(rc) }, 1);
        }
    }

    #[test]
    fn copy_fragment_finishes_sizing_when_the_plan_fills() {
        let mut source = HeapFrag::new();
        let binary = make_binary(&mut source, &[9; 256]);
        let queued = make_tuple(&mut source, &[binary]);
        let long = make_list(&mut source, &[binary; 12]);
        let wide = make_tuple(&mut source, &[binary; 72]);
        let linear = make_list_with_tail(&mut source, &[Eterm::small(1); 24], binary);

        for (overflow, references) in [(long, 12), (wide, 72), (linear, 1)] {
            let term = make_tuple(&mut source, &[queued, overflow, queued]);
            let (copy, fragment) = copy_to_frag(term);
            assert!(term::eq_exact(copy, term));
            assert_eq!(fragment.used_words(), size_of_term(term));
            assert_eq!(fragment.mso_len(), references + 2);
        }
    }

    #[test]
    fn size_and_copy_use_exact_space_at_arbitrary_depth() {
        let mut src = HeapFrag::new();
        let leaf = make_float(&mut src, 1.25);
        let mut list = leaf;
        let mut tuple = Eterm::small(17);
        for _ in 0..100_000 {
            list = make_cons(&mut src, list, Eterm::NIL);
            tuple = make_tuple(&mut src, &[tuple, Eterm::TRUE]);
        }
        for (root, expected) in [(list, 200_002), (tuple, 300_000)] {
            assert_eq!(size_of_term(root), expected);
            let (copy, frag) = copy_to_frag(root);
            assert_eq!(frag.used_words(), expected);
            assert!(term::eq_exact(root, copy));
            assert_eq!(term::hash_term(root, 49), term::hash_term(copy, 49));
        }
    }

    #[test]
    #[should_panic(expected = "copy_term size mismatch")]
    fn undersized_copy_panics_before_allocating_past_the_region() {
        let mut src = HeapFrag::new();
        let boxed = make_tuple(&mut src, &[Eterm::TRUE, Eterm::FALSE]);
        let mut dest = HeapFrag::new();
        copy_sized_term(boxed, &mut dest, 2);
    }

    #[test]
    fn shallow_sizing_matches_the_walker_for_leaves_literals_and_improper_lists() {
        let mut src = HeapFrag::new();
        static LITERAL: [u64; 2] = [header(abi::HDR_TUPLE, 1), Eterm::NIL.0];
        register_literal_area(LITERAL.as_ptr() as usize, size_of_val(&LITERAL));
        let literal = Eterm::make_boxed(LITERAL.as_ptr());
        let binary = make_binary(&mut src, b"abc");
        let refc = make_binary(&mut src, &[0x1a; 100]);
        let sub = make_sub_binary(&mut src, refc, 1, 81);
        let float = make_float(&mut src, 2.5);
        let big = make_bignum(&mut src, false, &[8, 9]);
        let reference = make_ref(&mut src, 13, 27);
        let flat = make_tuple(&mut src, &[literal, binary, refc, float, big, reference]);
        let improper = make_cons(&mut src, Eterm::TRUE, float);
        let deep_tail = make_cons(&mut src, literal, flat);
        let nested = make_tuple(&mut src, &[flat, sub, deep_tail]);
        for root in [
            Eterm::NIL,
            literal,
            binary,
            refc,
            sub,
            float,
            big,
            reference,
            flat,
            improper,
            deep_tail,
            nested,
        ] {
            let lits = LiteralSnapshot::capture();
            let expected = size_compound(root, &[], 0, &lits);
            assert_eq!(size_of_term(root), expected);
            let (copy, frag) = copy_to_frag(root);
            assert_eq!(frag.used_words(), expected);
            assert!(term::eq_exact(root, copy));
        }
    }

    #[test]
    fn copied_offheap_objects_are_tracked_and_released_by_gc() {
        use crate::nif::builtin::MagicRef;
        use crate::process::{Entry, Process};
        use std::sync::LazyLock;
        static RESOURCE: LazyLock<MagicRef<u64>> = LazyLock::new(|| MagicRef::new("copy_test"));
        let mut source = Process::new(
            1,
            Entry::Rust(None),
            256,
            crate::asm_ctx::alloc_stack(65536),
        );
        let mut dest = Process::new(
            2,
            Entry::Rust(None),
            256,
            crate::asm_ctx::alloc_stack(65536),
        );
        let resource = RESOURCE.make(&mut source, 42).unwrap();
        let binary = make_binary(&mut source, &[0x42; 256]);
        let root = make_tuple(&mut source, &[resource, binary, resource, binary]);
        let headers = [resource, binary].map(|t| unsafe { offheap_of(t.boxed_ptr()) });
        let refcounts = || headers.map(|h| unsafe { (*h).refc().load(Ordering::Relaxed) });
        assert_eq!(refcounts(), [1, 1]);

        let copy = copy_term(root, &mut dest);
        assert_eq!(refcounts(), [3, 3]);
        assert_eq!(dest.heap.mso.len(), 4);
        dest.ctx.x_regs[0] = copy.0;
        dest.live_x = 1;
        crate::gc::collect(&mut dest, 0, false);
        crate::gc::collect(&mut dest, 0, false);
        assert_eq!(dest.heap.old_mso.len(), 4);
        let moved = Eterm(dest.ctx.x_regs[0]);
        assert!(term::eq_exact(root, moved));
        assert_eq!(RESOURCE.get(&moved.word_term(0)), Some(&42));
        assert_eq!(
            crate::binary::as_bytes(moved.word_term(1)),
            Some(&[0x42; 256][..])
        );
        assert_eq!(refcounts(), [3, 3]);

        dest.ctx.x_regs[0] = Eterm::NIL.0;
        crate::gc::collect(&mut dest, 0, true);
        assert!(dest.heap.mso.is_empty() && dest.heap.old_mso.is_empty());
        assert_eq!(refcounts(), [1, 1]);
    }

    #[test]
    fn resources_charge_their_owned_storage_to_the_binary_heap() {
        use crate::nif::builtin::MagicRef;
        use crate::process::{Entry, Process};
        use std::sync::LazyLock;
        static RESOURCE: LazyLock<MagicRef<u64>> = LazyLock::new(|| MagicRef::new("owned_test"));
        const OWNED: usize = 64 << 20;
        let mut p = Process::new(
            1,
            Entry::Rust(None),
            256,
            crate::asm_ctx::alloc_stack(65536),
        );
        let before = p.heap.binary_words();
        let resource = RESOURCE.make_owning(&mut p, 7, OWNED).unwrap();
        let words = unsafe { offheap_binary_words(resource.boxed_ptr()) };
        // The payload and the bytes it owns count toward the binary GC threshold.
        assert_eq!(words, (8 + OWNED) / 8);
        assert_eq!(p.heap.binary_words(), before + words);
        // The charge exceeds the default binary heap, so the dropped term is collected.
        assert!(p.heap.binary_gc_due());
        let header = unsafe { offheap_of(resource.boxed_ptr()) };
        unsafe { offheap_incref(header) };
        crate::gc::collect(&mut p, 0, false);
        assert!(p.heap.mso.is_empty() && p.heap.old_mso.is_empty());
        assert_eq!(unsafe { (*header).refc().load(Ordering::Relaxed) }, 1);
        assert!(!p.heap.binary_gc_due());
        unsafe { offheap_decref(header) };
    }

    #[test]
    fn copy_to_frag_plans_medium_graphs_and_falls_back_above_budget() {
        let mut src = HeapFrag::new();
        // 16 nested 5-tuples (~113 words, 17 objects): exercises the expanded single-pass
        // `plan_fragment_copy` path (>8 objects and >64..<=256 words).
        let medium_elems: Vec<Eterm> = (0..16)
            .map(|i| {
                make_tuple(
                    &mut src,
                    &[
                        Eterm::small(i),
                        Eterm::small(i + 1),
                        Eterm::small(i + 2),
                        Eterm::small(i + 3),
                        Eterm::small(i + 4),
                    ],
                )
            })
            .collect();
        let lits = LiteralSnapshot::capture();
        let medium = make_tuple(&mut src, &medium_elems);
        let medium_words = size_compound(medium, &[], 0, &lits);
        assert!((65..=256).contains(&medium_words));

        // 70 nested 2-tuples (281 words > MAX_WORDS): exercises the word-budget overflow fallback.
        let many_elems: Vec<Eterm> = (0..70)
            .map(|i| make_tuple(&mut src, &[Eterm::small(i), Eterm::small(-i)]))
            .collect();
        let many_objs = make_tuple(&mut src, &many_elems);

        // Tuple containing an embedded short list of immediates: stays on the single-pass plan.
        let short_list = make_list(
            &mut src,
            &[Eterm::small(10), Eterm::small(20), Eterm::small(30)],
        );
        let with_list = make_tuple(&mut src, &[Eterm::small(1), short_list, Eterm::small(2)]);

        // 40 nested 8-tuples (>256 words): exercises the word-budget overflow fallback.
        let large_elems: Vec<Eterm> = (0..40)
            .map(|i| make_tuple(&mut src, &[Eterm::small(i); 8]))
            .collect();
        let large_words = make_tuple(&mut src, &large_elems);
        assert!(size_compound(large_words, &[], 0, &lits) > 256);

        // Deterministic 65..=MAX_ENTRIES single-pass plan: 1-tuple holding a 100-element
        // small-int list -> 101 entries and 202 words (<= MAX_WORDS = 256, <= MAX_ENTRIES = 112).
        let list_100_elems: Vec<Eterm> = (0..100).map(Eterm::small).collect();
        let list_100 = make_list(&mut src, &list_100_elems);
        let single_pass_101 = make_tuple(&mut src, &[list_100]);
        assert_eq!(size_compound(single_pass_101, &[], 0, &lits), 202);

        // Deterministic `tail == MAX_ENTRIES` overflow BEFORE `words > MAX_WORDS`:
        // 115-tuple of 1-word empty tuples `{}` -> 116 entries (> 112) and 231 words (<= 256).
        let empty_tup = make_tuple(&mut src, &[]);
        let entry_overflow_116 = make_tuple(&mut src, &vec![empty_tup; 115]);
        assert_eq!(size_compound(entry_overflow_116, &[], 0, &lits), 231);

        // Also cover word-budget overflow with >128 objects (160 1-tuples = 481 words).
        let leaf = make_tuple(&mut src, &[Eterm::small(7)]);
        let over_160 = make_tuple(&mut src, &vec![leaf; 160]);

        for root in [
            medium,
            with_list,
            many_objs,
            large_words,
            single_pass_101,
            entry_overflow_116,
            over_160,
        ] {
            let expected = size_compound(root, &[], 0, &lits);
            assert_eq!(size_of_term(root), expected);
            let (copy, frag) = copy_to_frag(root);
            assert_eq!(frag.used_words(), expected);
            assert!(term::eq_exact(root, copy));
        }
    }

    #[test]
    fn copy_boxed_words_and_plan_fragment_copy_cover_all_inline_and_bulk_arities() {
        let mut src = HeapFrag::new();
        let big = make_binary(&mut src, &[0x5au8; 128]);
        let rc = unsafe { offheap_of(big.boxed_ptr()) };
        assert_eq!(unsafe { (*rc).refc().load(Ordering::Relaxed) }, 1);

        // Exercise every inline arity (`n = 1..=8`) plus bulk (`n = 9..=13`) through both
        // `plan_fragment_copy` (`copy_to_frag`) and `copy_shallow` (`copy_term`).
        for arity in 0..=12usize {
            let elems: Vec<Eterm> = (0..arity)
                .map(|i| {
                    if i == 0 && arity > 0 {
                        big
                    } else {
                        Eterm::small(i as i64 * 17)
                    }
                })
                .collect();
            let tup = make_tuple(&mut src, &elems);
            let pair = make_cons(&mut src, tup, Eterm::small(arity as i64));

            let (frag_copy, frag) = copy_to_frag(pair);
            assert!(term::eq_exact(pair, frag_copy));
            assert_eq!(frag.used_words(), size_of_term(pair));
            let expected_rc = if arity > 0 { 2 } else { 1 };
            assert_eq!(unsafe { (*rc).refc().load(Ordering::Relaxed) }, expected_rc);
            drop(frag);
            assert_eq!(unsafe { (*rc).refc().load(Ordering::Relaxed) }, 1);

            let mut dst = HeapFrag::new();
            let direct_copy = copy_term(pair, &mut dst);
            assert!(term::eq_exact(pair, direct_copy));
            assert_eq!(dst.used_words(), size_of_term(pair));
            assert_eq!(unsafe { (*rc).refc().load(Ordering::Relaxed) }, expected_rc);
            drop(dst);
            assert_eq!(unsafe { (*rc).refc().load(Ordering::Relaxed) }, 1);
        }
    }

    #[test]
    fn inline_rc_binary_and_frag_mso_avoid_extra_heap_allocations() {
        let (rc_a, rc_b, rc_c);
        {
            let mut frag = HeapFrag::new();
            assert_eq!(frag.mso_len(), 0);
            assert_eq!(frag.mso_heap_bytes(), 0);

            let payload_a = [0xABu8; 128];
            let payload_b = [0xCDu8; 256];
            let bin_a = make_binary(&mut frag, &payload_a);
            assert_eq!(frag.mso_len(), 1);
            assert_eq!(frag.mso_heap_bytes(), 0);

            // Verify single contiguous inline allocation: data sits immediately after RcBinary.
            rc_a = unsafe { offheap_of(bin_a.boxed_ptr()).cast::<RcBinary>() };
            assert_eq!(unsafe { (*rc_a).owner }, binary::BlobOwner::Inline);
            assert_eq!(
                unsafe { (*rc_a).data() as usize },
                rc_a as usize + core::mem::size_of::<RcBinary>()
            );
            assert_eq!(binary::as_bytes(bin_a), Some(payload_a.as_slice()));

            // Second off-heap entry spills cleanly into CompactFragMso's tagged Box<Vec>.
            let bin_b = make_binary(&mut frag, &payload_b);
            assert_eq!(frag.mso_len(), 2);
            assert!(frag.mso_heap_bytes() > 0);
            rc_b = unsafe { offheap_of(bin_b.boxed_ptr()).cast::<RcBinary>() };
            assert_eq!(unsafe { (*rc_b).owner }, binary::BlobOwner::Inline);
            assert_eq!(binary::as_bytes(bin_b), Some(payload_b.as_slice()));

            // Third off-heap entry appends into the existing boxed Vec.
            let bin_c = make_binary(&mut frag, &[0xEFu8; 96]);
            assert_eq!(frag.mso_len(), 3);
            assert!(frag.mso_heap_bytes() > 0);
            rc_c = unsafe { offheap_of(bin_c.boxed_ptr()).cast::<RcBinary>() };
            assert_eq!(unsafe { (*rc_c).owner }, binary::BlobOwner::Inline);
            assert_eq!(binary::as_bytes(bin_c), Some([0xEFu8; 96].as_slice()));

            // Hold an extra reference on each RcBinary so we can verify per-object refcount
            // drops cleanly without relying on global `LIVE_RC_BINARIES` under parallel tests.
            unsafe {
                RcBinary::inc(rc_a);
                RcBinary::inc(rc_b);
                RcBinary::inc(rc_c);
                assert_eq!(RcBinary::refcount(rc_a), 2);
                assert_eq!(RcBinary::refcount(rc_b), 2);
                assert_eq!(RcBinary::refcount(rc_c), 2);
            }

            // Also cover FragMso::append + drain_into across Empty/One/Two/Many.
            let mut m1 = FragMso::Empty;
            let mut m2 = FragMso::One(0x10 as *mut u64);
            let mut m3 = FragMso::Two([0x20 as *mut u64, 0x30 as *mut u64]);
            m1.append(&mut m2);
            assert_eq!(m1.as_slice(), &[0x10 as *mut u64]);
            m1.append(&mut m3);
            assert_eq!(
                m1.as_slice(),
                &[0x10 as *mut u64, 0x20 as *mut u64, 0x30 as *mut u64]
            );
            let mut drained = Vec::new();
            m1.drain_into(&mut drained);
            assert_eq!(drained, vec![0x10 as *mut u64, 0x20 as *mut u64, 0x30 as *mut u64]);
        }
        // Dropping `frag` must have decremented all 3 refcounts from 2 -> 1.
        unsafe {
            assert_eq!(RcBinary::refcount(rc_a), 1);
            assert_eq!(RcBinary::refcount(rc_b), 1);
            assert_eq!(RcBinary::refcount(rc_c), 1);
            // Final dec exercises `destroy_inline` through `RcBinary::dec`.
            RcBinary::dec(rc_a);
            RcBinary::dec(rc_b);
            RcBinary::dec(rc_c);
        }
    }

    /// [`HeapFrag::receive`] looks at every chunk in one go.
    #[test]
    fn a_fragment_has_few_chunks_however_it_is_written() {
        use super::{copy_term, make_cons, HeapFrag, MbufHeader, TermAlloc};
        use crate::nif::heap::{Heap, OwnedTerm};
        use crate::term::Eterm;

        let caps = |frag: &HeapFrag| frag.chunks().map(|chunk| unsafe { MbufHeader::payload_cap(chunk) }).collect::<Vec<_>>();
        let steps: [fn(usize) -> usize; 3] = [|_| 1, |i| i % 7 + 1, |i| if i % 100 == 99 { 5000 } else { 2 }];
        for first in [0, 1, 2, 16, 1000] {
            for step in steps {
                let mut frag = HeapFrag::with_capacity(first);
                for i in 0..20_000usize {
                    let words = step(i);
                    // SAFETY: that many words were just given out.
                    unsafe { frag.alloc_words(words).write_bytes(0, words) };
                }
                let caps = caps(&frag);
                assert!(caps.len() > 1);
                assert!(caps.windows(2).all(|pair| pair[1] >= 2 * pair[0]), "{caps:?}");
                assert!(caps.len() <= u32::BITS as usize);
            }
        }

        // What a NIF puts together of many environments stays apart until it is copied.
        let mut heap = Heap::new();
        let mut list = Eterm::NIL;
        for i in 0..1000 {
            let mut other = Heap::new();
            list = make_cons(&mut other, Eterm::small(i), list);
            heap.absorb(other);
        }
        let Err((_heap, root)) = OwnedTerm::from_heap(heap, list.0).into_frag() else { panic!("a fragment of many parts") };
        let mut message = HeapFrag::new();
        assert_eq!(copy_term(Eterm(root), &mut message).list_iter().count(), 1000);
        assert!(caps(&message).len() <= u32::BITS as usize);
    }

    #[test]
    fn copy_to_frag_flat_tuple_fast_path_handles_immed_heapbin_and_procbin() {
        use super::{copy_to_frag, make_binary, make_tuple, HeapFrag, RcBinary};
        use crate::term::Eterm;

        let mut src = HeapFrag::new();
        let small = make_binary(&mut src, b"hello");
        let big_bytes = vec![0x5Au8; 128];
        let big = make_binary(&mut src, &big_bytes);
        let tup = make_tuple(&mut src, &[Eterm::OK, Eterm::small(42), small, big]);
        let rc_ptr = unsafe { super::offheap_of(big.boxed_ptr()).cast::<RcBinary>() };
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 1);

        {
            let (copied, frag) = copy_to_frag(tup);
            assert!(copied.is_tuple());
            let elems = copied.tuple_elems();
            assert_eq!(elems.len(), 4);
            assert_eq!(elems[0], Eterm::OK);
            assert_eq!(elems[1], Eterm::small(42));
            assert_eq!(crate::binary::to_bytes(elems[2]), b"hello");
            assert_eq!(crate::binary::to_bytes(elems[3]), big_bytes);
            assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);
            assert_eq!(frag.mso_len(), 1);
            drop(frag);
        }
        // Dropping `frag` released its ProcBin reference back to 1.
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 1);
    }

    #[test]
    fn copy_to_frag_flat_tuple_fast_path_handles_ref_float_and_subbins() {
        use super::{
            make_binary, make_float, make_list, make_ref, make_sub_binary, make_tuple,
            try_copy_flat_tuple, try_copy_small_owned, HeapFrag, LiteralSnapshot, RcBinary,
            SMALL_OWNED_COPY_MAX_WORDS, SUB_BIN_ORIG,
        };
        use crate::term::Eterm;

        let mut src = HeapFrag::new();
        let r = make_ref(&mut src, 12345, 0);
        let f = make_float(&mut src, 3.25);
        let small = make_binary(&mut src, b"SET key1 val1");
        let small_orig_addr = small.ptr_addr();
        let sub_small = make_sub_binary(&mut src, small, 4 * 8, 4 * 8);
        let big_bytes: Vec<u8> = (0u8..128u8).collect();
        let big = make_binary(&mut src, &big_bytes);
        let big_orig_addr = big.ptr_addr();
        let sub_big = make_sub_binary(&mut src, big, 16 * 8, 32 * 8);
        let rc_ptr = unsafe { super::offheap_of(big.boxed_ptr()).cast::<RcBinary>() };
        // Hold one extra ref so we can inspect refcount safely after both `src` and `frag` drop.
        unsafe { RcBinary::inc(rc_ptr) };
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);

        let tup = make_tuple(&mut src, &[Eterm::OK, r, f, sub_small, sub_big]);
        let lits = LiteralSnapshot::capture();
        let (copied, frag) = try_copy_flat_tuple(tup, &lits, None)
            .expect("flat tuple fast path must handle ref/float/subbin");
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 3);
        assert_eq!(frag.mso_len(), 1);
        assert_eq!(frag.chunk_count(), 1);

        // Verify try_copy_small_owned accepts small flat tuples and defers lists/large terms.
        let owned_small =
            try_copy_small_owned(tup).expect("small flat tuple must hit bounded fast path");
        assert_eq!(owned_small.term.tuple_elems().len(), 5);
        drop(owned_small);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 3);

        let long_list = make_list(&mut src, &[Eterm::small(1); 32]);
        assert!(
            try_copy_small_owned(long_list).is_none(),
            "lists must defer to lock-free copy_of"
        );
        let huge_bignum_limbs = vec![0xFFFF_FFFF_FFFF_FFFFu64; SMALL_OWNED_COPY_MAX_WORDS + 8];
        let huge_bignum = super::make_bignum(&mut src, false, &huge_bignum_limbs);
        let huge_tup = make_tuple(&mut src, &[Eterm::OK, huge_bignum]);
        assert!(
            try_copy_small_owned(huge_tup).is_none(),
            "tuples exceeding SMALL_OWNED_COPY_MAX_WORDS must defer to lock-free copy_of"
        );

        // Drop `src` completely before reading `copied` to prove both SubBins relocated their
        // backing binaries out of `src` and remain valid independently.
        drop(src);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);
        {
            assert!(copied.is_tuple());
            let elems = copied.tuple_elems();
            assert_eq!(elems.len(), 5);
            assert_eq!(elems[0], Eterm::OK);
            assert!(elems[1].is_ref());
            assert_eq!(elems[1].word(0), 12345);
            assert!(elems[2].is_float());
            assert_eq!(elems[2].float_value(), 3.25);
            assert_ne!(
                elems[3].word_term(SUB_BIN_ORIG - 1).ptr_addr(),
                small_orig_addr,
                "HeapBin-backed SubBin orig must be relocated"
            );
            assert_ne!(
                elems[4].word_term(SUB_BIN_ORIG - 1).ptr_addr(),
                big_orig_addr,
                "ProcBin-backed SubBin orig must be relocated"
            );
            assert_eq!(crate::binary::to_bytes(elems[3]), b"key1");
            assert_eq!(crate::binary::to_bytes(elems[4]), &big_bytes[16..48]);
            drop(frag);
        }
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 1);
        unsafe { RcBinary::dec(rc_ptr) };
    }

    #[test]
    fn clear_attached_chunks_batch_recycles_small_and_large_blocks() {
        let mut attached = HeapFrag::new();
        let mut small_ptrs = Vec::new();
        for _ in 0..10 {
            let mut f = HeapFrag::with_capacity(16);
            let _ = f.alloc_words(8);
            small_ptrs.push(f.chunk(0).expect("chunk 0").0 as usize);
            attached.absorb(f);
        }
        let mut big = HeapFrag::with_capacity(POOL_MIN_WORDS + 16);
        let _ = big.alloc_words(16);
        attached.absorb(big);
        assert_eq!(attached.chunk_count(), 11);
        assert!(attached.used_words() > 0);
        attached.clear_attached_chunks();
        assert_eq!(attached.chunk_count(), 0);
        assert_eq!(attached.used_words(), 0);
        // Verify the batch path recycled the small blocks into this thread's `BLOCK_POOL`.
        let reused = HeapFrag::with_capacity(16);
        let reused_ptr = reused.chunk(0).expect("reused chunk 0").0 as usize;
        assert!(
            small_ptrs.contains(&reused_ptr),
            "expected HeapFrag::with_capacity(16) to reuse a batch-recycled MBUF from BLOCK_POOL"
        );
    }

    #[test]
    fn copy_to_frag_flat_list_iolist_fast_path() {
        use super::{
            make_binary, make_list, make_sub_binary, try_copy_flat_list, try_copy_small_owned,
            HeapFrag, LiteralSnapshot, RcBinary,
        };
        let mut src = HeapFrag::new();
        let hdr_bin = make_binary(&mut src, b"HDR12345");
        let payload_bytes: Vec<u8> = (0..1024).map(|i| (i & 0xff) as u8).collect();
        let rc_ptr = RcBinary::from_slice(&payload_bytes);
        unsafe { RcBinary::inc(rc_ptr) }; // keep test pin so we can inspect refcount
        let big_bin = super::make_refc_binary(&mut src, rc_ptr, payload_bytes.len());
        let sub_big = make_sub_binary(&mut src, big_bin, 0, (payload_bytes.len() * 8) as u64);

        // 1. Top-level `[<<8B>>, sub_bin_1KiB]` (monoid-hub S5 fanout shape).
        let iolist = make_list(&mut src, &[hdr_bin, sub_big]);
        let lits = LiteralSnapshot::capture();
        let (copied_list, list_frag) = try_copy_flat_list(iolist, &lits, None)
            .expect("flat list fast path must handle [HeapBin, SubBin]");
        assert_eq!(list_frag.chunk_count(), 1);
        assert_eq!(list_frag.mso_len(), 1);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 3);

        // 2. Bounded `try_copy_small_owned` accepts `[<<8B>>, sub_bin_1KiB]` and
        //    improper `[<<8B>> | sub_bin_1KiB]` in O(1) under the registry read lock.
        let owned_list = try_copy_small_owned(iolist)
            .expect("try_copy_small_owned must accept 2-element iolist");
        assert_eq!(owned_list.frag.mso_len(), 1);
        drop(owned_list);

        let improper = super::make_cons(&mut src, hdr_bin, sub_big);
        let (copied_imp, imp_frag) = try_copy_flat_list(improper, &lits, None)
            .expect("flat list fast path must handle improper [HeapBin | SubBin]");
        assert_eq!(imp_frag.chunk_count(), 1);
        assert_eq!(imp_frag.mso_len(), 1);
        let owned_imp = try_copy_small_owned(improper)
            .expect("try_copy_small_owned must accept improper 2-segment iolist");
        drop(owned_imp);

        // Drop `src` before reading copies to prove complete independence from source fragment.
        drop(src);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 3);
        assert_eq!(crate::binary::to_bytes(copied_list.head()), b"HDR12345");
        assert_eq!(
            crate::binary::to_bytes(copied_list.tail().head()),
            payload_bytes.as_slice()
        );
        assert_eq!(crate::binary::to_bytes(copied_imp.head()), b"HDR12345");
        assert_eq!(
            crate::binary::to_bytes(copied_imp.tail()),
            payload_bytes.as_slice()
        );

        drop(list_frag);
        drop(imp_frag);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 1);
        unsafe { RcBinary::dec(rc_ptr) };
    }

    #[test]
    fn a_large_vec_is_given_back_in_steps() {
        for most in [1, 200_000, 9 << 20] {
            let step = super::return_step(most) / 24;
            let mut vec: Vec<[u64; 3]> = vec![[1; 3]; 5 * step + 7];
            vec.clear();
            let (all, mut given, mut steps) = (vec.capacity() * 24, 0, 0);
            loop {
                let returned = release_vec_step(&mut vec, most);
                given += returned.bytes;
                steps += 1;
                assert_eq!(vec.capacity() * 24, all - given);
                if returned.done {
                    break;
                }
                assert_eq!(returned.bytes, step * 24);
            }
            assert_eq!((steps, given), (6, all));
        }
        assert!(release_vec_step(&mut Vec::<()>::new(), 1).done);
    }

    #[test]
    fn a_large_block_is_given_back_in_steps_and_leaves_nothing_on_the_account() {
        use super::{Block, LOCAL_MAX_BLOCK_WORDS};
        use crate::scope::testing::{body, outcome, owner, started, MB};
        owner(|h| {
            // Sizes of the heap ladder and others; `shrink_mapped` rounds up to the ladder's.
            let sizes = [1, 40_000, LOCAL_MAX_BLOCK_WORDS, LOCAL_MAX_BLOCK_WORDS + 1, 300_001, 9_227_465];
            let entry = body(move |h| {
                let account = h.process().scope.account();
                for words in sizes {
                    for dropped_early in [false, true] {
                        let before = account.used();
                        let mut block = Block::new(words);
                        let words = block.words();
                        let mut steps = 1;
                        let mut given = 0;
                        // More than a page of any system, never more than asked for or 1 MiB.
                        let ask = [1, 200_000, 9 << 20];
                        loop {
                            let ask = ask[steps % 3];
                            let returned = block.release_step(ask);
                            if returned.done {
                                break;
                            }
                            assert!(returned.bytes >= 65_536 && returned.bytes <= ask.clamp(65_536, 1 << 20));
                            given += returned.bytes;
                            let left = block.words();
                            assert_eq!((words - left) * 8, given);
                            assert_eq!(account.used() - before, left as i64 * 8);
                            // What is left is still there.
                            unsafe { block.end().sub(1).write(7) };
                            steps += 1;
                            if dropped_early && steps == 5 {
                                break;
                            }
                        }
                        assert!(steps > words * 8 / MB as usize || dropped_early, "{words}: {steps}");
                        drop(block);
                        assert_eq!(account.used(), before, "{words}");
                    }
                }
            });
            let (s, scope) = started(h, 100 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    #[test]
    fn a_dead_fragment_with_a_large_chunk_goes_in_steps() {
        use super::{FragmentCleanup, HeapFrag, TermAlloc, POOL_MIN_WORDS};
        let mut frag = HeapFrag::with_capacity(9_000_000);
        frag.alloc_words(9_000_000);
        let binary = make_binary(&mut frag, &[7; 200]);
        let rc = unsafe { offheap_of(binary.boxed_ptr()) }.cast::<RcBinary>();
        unsafe { RcBinary::inc(rc) };
        assert_eq!(frag.chunk_count(), 2);
        let mut cleanup = FragmentCleanup::new(frag);
        let (mut steps, mut given) = (0, 0);
        loop {
            let returned = cleanup.step(1 << 20);
            if returned.done {
                break;
            }
            assert!(returned.bytes < (1 << 20) + POOL_MIN_WORDS * 8);
            given += returned.bytes;
            steps += 1;
        }
        // The chunk is larger than what the pools hold, and is given back whole.
        assert!(steps > 9_000_000 * 8 / (1 << 20) && given >= 9_000_000 * 8, "{steps} {given}");
        assert_eq!(unsafe { RcBinary::refcount(rc) }, 1);
        unsafe { RcBinary::dec(rc) };
    }

    #[test]
    fn a_frag_cursor_gives_every_word_once_as_the_fragment_grows() {
        use super::{FragCursor, HeapFrag, TermAlloc};
        let mut frag = HeapFrag::new();
        let mut at = FragCursor::START;
        assert_eq!(unsafe { frag.take_new(&mut at) }, None);
        let (mut put, mut got) = (Vec::new(), Vec::new());
        for round in 0..40 {
            // From nothing new to several chunks between two calls.
            for i in 0..round % 7 {
                let words = 1 + (round * 131 + i * 977) % 3000;
                let start = frag.alloc_words(words) as usize;
                put.extend((0..words).map(|w| start + w * 8));
            }
            while let Some((from, to)) = unsafe { frag.take_new(&mut at) } {
                assert!(from < to);
                got.extend((from as usize..to as usize).step_by(8));
            }
            assert_eq!(got, put);
        }
        assert!(frag.chunk_count() > 3);
    }

    #[test]
    fn heap_frag_compact_56b_and_one_to_many_lifecycle() {
        use super::{HeapFrag, TermAlloc};
        assert!(
            core::mem::size_of::<HeapFrag>() <= 56,
            "HeapFrag must fit inside a single 64-byte cache line"
        );
        let mut a = HeapFrag::with_capacity(4);
        assert_eq!(a.chunk_count(), 1);
        assert_eq!(a.used_words(), 0);
        let p0 = a.alloc_words(3);
        assert_eq!(a.chunk_count(), 1);
        assert_eq!(a.used_words(), 3);
        assert_eq!(a.chunk(0), Some((p0, 3)));
        assert_eq!(a.chunk(1), None);
        assert_eq!(a.ranges().collect::<Vec<_>>(), vec![(p0 as usize, p0 as usize + 24)]);

        // Absorb a second single-chunk fragment -> promotes `One` -> `Many`.
        let mut b = HeapFrag::with_capacity(4);
        let p1 = b.alloc_words(2);
        a.absorb(b);
        assert_eq!(a.chunk_count(), 2);
        assert_eq!(a.used_words(), 5);
        assert_eq!(a.chunks_info(), vec![(p0, 3), (p1, 2)]);

        // `clear_attached_chunks` clears blocks while retaining the `Many` Vec;
        // subsequent `absorb` and `alloc_words` must work cleanly on the empty `Many`.
        a.clear_attached_chunks();
        assert!(a.is_empty());
        assert_eq!(a.used_words(), 0);
        let mut c = HeapFrag::with_capacity(4);
        let p2 = c.alloc_words(4);
        a.absorb(c);
        assert_eq!(a.chunk_count(), 1);
        assert_eq!(a.used_words(), 4);
        assert_eq!(a.chunk(0), Some((p2, 4)));
    }

    #[test]
    fn copy_term_list_flat_tuples_and_nested_fallback() {
        use super::{copy_term_list, make_binary, make_tuple, HeapFrag};
        let mut src = HeapFrag::new();
        let hbin = make_binary(&mut src, b"topic_12");
        let rbin = make_binary(&mut src, &[0xAB; 96]);
        let t1 = make_tuple(&mut src, &[hbin, Eterm::from_pid(101)]);
        let t2 = make_tuple(&mut src, &[rbin, Eterm::from_pid(102)]);

        // Empty list returns NIL without allocating.
        let mut empty_dst = HeapFrag::new();
        assert_eq!(copy_term_list(core::iter::empty(), &mut empty_dst), Eterm::NIL);
        assert_eq!(empty_dst.used_words(), 0);

        // Flat tuples take the flat-item fast path and track RefcBin MSO entries.
        let mut dst = HeapFrag::new();
        let list = copy_term_list([t1, t2].into_iter(), &mut dst);
        assert_eq!(dst.mso_len(), 1, "RefcBin MSO entry must be tracked");
        let items: Vec<Eterm> = list.list_iter().collect();
        assert_eq!(items.len(), 2);
        assert_eq!(items[0].tuple_elems()[1], Eterm::from_pid(101));
        assert_eq!(crate::binary::as_bytes(items[0].tuple_elems()[0]), Some(&b"topic_12"[..]));
        assert_eq!(items[1].tuple_elems()[1], Eterm::from_pid(102));
        assert_eq!(crate::binary::as_bytes(items[1].tuple_elems()[0]), Some(&[0xABu8; 96][..]));

        // Nested tuple falls back cleanly while preserving order and values.
        let nested = make_tuple(&mut src, &[Eterm::small(7), t1]);
        let mut dst2 = HeapFrag::new();
        let list2 = copy_term_list([t1, nested].into_iter(), &mut dst2);
        let items2: Vec<Eterm> = list2.list_iter().collect();
        assert_eq!(items2.len(), 2);
        assert_eq!(items2[1].tuple_elems()[0], Eterm::small(7));
        assert_eq!(
            items2[1].tuple_elems()[1].tuple_elems()[1],
            Eterm::from_pid(101)
        );
    }

    #[test]
    fn intrusive_mbuf_multi_chunk_fifo_and_many_mso_drop_safety() {
        use super::{make_refc_binary, HeapFrag, OwnedTerm, RcBinary, TermAlloc};
        assert_eq!(core::mem::size_of::<HeapFrag>(), core::mem::size_of::<usize>());
        assert_eq!(core::mem::size_of::<OwnedTerm>(), 16);

        // Allocate 4 distinct RefcBins with extra test pins so we can inspect refcounts.
        let mut rcs = Vec::new();
        for i in 0..4u8 {
            let data = vec![i; 96];
            let rc = RcBinary::from_slice(&data);
            unsafe { RcBinary::inc(rc) }; // test pin -> refcount == 2
            rcs.push(rc);
        }

        // 1. Unattached multi-chunk HeapFrag carrying >2 RefcBins (triggers FragMso::Many)
        //    plus absorbed multi-chunk child: dropping must release every RefcBin refcount
        //    and drop FragMso::Many cleanly without UAF or leak.
        {
            let mut frag_a = HeapFrag::with_capacity(8);
            let p0 = frag_a.alloc_words(8);
            // Force chunk 2 on frag_a (leaving headroom for 3 RefcBin headers = 9 words)
            let p1 = frag_a.alloc_words(12);
            assert_eq!(frag_a.chunk_count(), 2);
            // Attach 3 RefcBins to frag_a's tail chunk -> FragMso::Many(Box<Vec>)
            for &rc in &rcs[0..3] {
                let _ = make_refc_binary(&mut frag_a, rc, 96);
            }
            assert_eq!(frag_a.mso_len(), 3);

            // Second multi-chunk fragment with 4th RefcBin
            let mut frag_b = HeapFrag::with_capacity(8);
            let p2 = frag_b.alloc_words(8);
            let p3 = frag_b.alloc_words(12);
            let _ = make_refc_binary(&mut frag_b, rcs[3], 96);
            assert_eq!(frag_b.chunk_count(), 2);

            // O(1) circular splice preserves exact FIFO chunk order [p0, p1, p2, p3].
            frag_a.absorb(frag_b);
            assert_eq!(frag_a.chunk_count(), 4);
            assert_eq!(frag_a.mso_len(), 4);
            assert_eq!(frag_a.chunk(0).map(|(p, _)| p), Some(p0));
            assert_eq!(frag_a.chunk(1).map(|(p, _)| p), Some(p1));
            assert_eq!(frag_a.chunk(2).map(|(p, _)| p), Some(p2));
            assert_eq!(frag_a.chunk(3).map(|(p, _)| p), Some(p3));
            assert_eq!(frag_a.chunk(4), None);

            // Verify every RefcBin has refcount == 2 (test pin + frag_a MSO).
            for &rc in &rcs {
                assert_eq!(unsafe { RcBinary::refcount(rc) }, 2);
            }
        }
        // After frag_a drops, every RefcBin must return to refcount == 1 (only test pin left).
        for &rc in &rcs {
            assert_eq!(unsafe { RcBinary::refcount(rc) }, 1);
        }

        // 2. What is received keeps its references, over several chunks, until they are taken;
        //    clear_attached_chunks does not release them again.
        let mut proc_frags = HeapFrag::new();
        let mut proc_mso = Vec::new();
        {
            let mut msg = HeapFrag::with_capacity(8);
            let _ = msg.alloc_words(8);
            let _ = msg.alloc_words(12);
            for &rc in &rcs {
                unsafe { RcBinary::inc(rc) }; // msg ownership -> refcount == 2
                let _ = make_refc_binary(&mut msg, rc, 96);
            }
            let received = proc_frags.receive(msg);
            assert!(received.chunks >= 2);
            assert!(received.words >= 32);
            assert_eq!((received.offheap, received.binary_words), (4, 4 * (96 / 8)));
        }
        assert_eq!(proc_frags.offheap().count(), 4);
        proc_frags.take_mso_into(&mut proc_mso);
        assert_eq!(proc_mso.len(), 4);
        assert_eq!(proc_frags.mso_len(), 0);
        // Release transferred MSO refs before clearing chunks (matches GC/exit ordering).
        for &obj in &proc_mso {
            unsafe { super::release_offheap_obj(obj) };
        }
        proc_frags.clear_attached_chunks();
        assert!(proc_frags.is_empty());
        for &rc in &rcs {
            assert_eq!(unsafe { RcBinary::refcount(rc) }, 1);
            unsafe { RcBinary::dec(rc) };
        }
    }

    #[test]
    fn drop_non_empty_releases_cross_chunk_mso_before_freeing_chunks() {
        use super::{header, HeapFrag, RcBinary, TermAlloc};
        let payload = vec![0x5Au8; 96];
        let rc = RcBinary::from_slice(&payload);
        unsafe { RcBinary::inc(rc) }; // test pin -> refcount == 2

        {
            let mut frag = HeapFrag::with_capacity(8);
            // Allocate the RefcBin header in chunk 1 without tracking it yet.
            let obj = frag.alloc_words(3);
            unsafe {
                *obj = header(abi::HDR_REFC_BIN, 2);
                *obj.add(1) = payload.len() as u64;
                *obj.add(REFC_BIN_BLOB) = rc as u64;
            }
            // Force chunk 2 to become `self.tail`, then track chunk 1's header in chunk 2's MSO.
            let _ = frag.alloc_words(24);
            assert_eq!(frag.chunk_count(), 2);
            frag.track_offheap(obj);
            assert_eq!(frag.mso_len(), 1);
            assert_eq!(unsafe { RcBinary::refcount(rc) }, 2);
        }
        // Two-pass drop_non_empty must release chunk 2's MSO (reading `obj` in chunk 1)
        // before freeing chunk 1's memory.
        assert_eq!(unsafe { RcBinary::refcount(rc) }, 1);
        unsafe { RcBinary::dec(rc) };
    }

    #[test]
    #[should_panic(expected = "track_offheap called on empty HeapFrag")]
    fn track_offheap_panics_on_empty_heap_frag() {
        use super::{HeapFrag, TermAlloc};
        let mut frag = HeapFrag::new();
        frag.track_offheap(core::ptr::null_mut());
    }

    #[test]
    fn compact_frag_mso_empty_one_many_drain_and_drop() {
        use super::{CompactFragMso, FragMso};
        let mut a = 1u64;
        let mut b = 2u64;
        let mut c = 3u64;
        let pa = &mut a as *mut u64;
        let pb = &mut b as *mut u64;
        let pc = &mut c as *mut u64;

        let mut mso = CompactFragMso::EMPTY;
        assert!(mso.is_empty());
        assert_eq!(mso.len(), 0);
        assert!(mso.as_slice().is_empty());
        assert_eq!(mso.heap_bytes(), 0);

        mso.push(pa);
        assert!(!mso.is_empty());
        assert_eq!(mso.len(), 1);
        assert_eq!(mso.as_slice(), &[pa]);
        assert_eq!(mso.heap_bytes(), 0);

        // Second push upgrades to tagged Box<Vec<*mut u64>>.
        mso.push(pb);
        assert!(!mso.is_empty());
        assert_eq!(mso.len(), 2);
        assert_eq!(mso.as_slice(), &[pa, pb]);
        assert!(mso.heap_bytes() > 0);

        mso.push(pc);
        assert_eq!(mso.len(), 3);
        assert_eq!(mso.as_slice(), &[pa, pb, pc]);

        let mut drained = Vec::new();
        mso.take().drain_into(&mut drained);
        assert!(mso.is_empty());
        assert_eq!(drained, vec![pa, pb, pc]);

        // Verify into_frag_mso for Empty, One, and Many.
        assert!(matches!(CompactFragMso::EMPTY.into_frag_mso(), FragMso::Empty));
        let mut one = CompactFragMso::EMPTY;
        one.push(pa);
        assert_eq!(one.into_frag_mso().as_slice(), &[pa]);
        let mut many = CompactFragMso::EMPTY;
        many.push(pa);
        many.push(pb);
        assert_eq!(many.into_frag_mso().as_slice(), &[pa, pb]);

        // Verify Drop frees Many without panicking or leaking.
        let mut dropped_many = CompactFragMso::EMPTY;
        dropped_many.push(pa);
        dropped_many.push(pb);
        dropped_many.push(pc);
        drop(dropped_many);
    }

    #[test]
    #[should_panic(expected = "CompactFragMso entry must be non-null and >= 2-byte aligned")]
    fn compact_frag_mso_rejects_null() {
        use super::CompactFragMso;
        let mut mso = CompactFragMso::EMPTY;
        mso.push(core::ptr::null_mut());
    }

    #[test]
    #[should_panic(expected = "CompactFragMso entry must be non-null and >= 2-byte aligned")]
    fn compact_frag_mso_rejects_unaligned() {
        use super::CompactFragMso;
        let mut word = 0u64;
        let unaligned = (&mut word as *mut u64).cast::<u8>().wrapping_add(1).cast::<u64>();
        let mut mso = CompactFragMso::EMPTY;
        mso.push(unaligned);
    }

    #[test]
    fn compact_mbuf_header_keeps_small_ets_fragments_in_compact_slabs() {
        use super::{HeapFrag, MbufHeader, MBUF_HDR_WORDS};
        #[cfg(target_pointer_width = "64")]
        let header_words = 3;
        #[cfg(target_pointer_width = "32")]
        let header_words = 2;
        assert_eq!(core::mem::size_of::<MbufHeader>(), header_words * 8);
        assert_eq!(core::mem::align_of::<MbufHeader>(), core::mem::align_of::<usize>());
        assert_eq!(MBUF_HDR_WORDS, header_words);
        // Payload plus header falls within a 16-word (128 B) slab.
        let frag11 = HeapFrag::with_capacity(11);
        assert_eq!(frag11.allocated_bytes(), 16 * 8);
        // The 14-word payload fits a 16-word slab on ILP32 and the 20-word midpoint on LP64.
        let frag14 = HeapFrag::with_capacity(14);
        let slab_words = if header_words == 2 { 16 } else { 20 };
        assert_eq!(frag14.allocated_bytes(), slab_words * 8);
    }

    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    #[test]
    fn small_slab_allocations_are_aligned_and_reclaim_cross_thread() {
        struct RawAllocs(Vec<BlockAllocation>);
        unsafe impl Send for RawAllocs {}
        // Allocate enough 12-word (96 B) and 233-word blocks on a fresh thread to span
        // multiple 64 KiB slabs, write distinct markers, then drop them on another thread
        // so cross-thread `BlockAllocation::drop` exercises exact slab refcounting, freelist
        // reclamation, and slab release.
        for &(words, count) in &[(12usize, 1600usize), (233, 400), (2584, 8)] {
            let made = std::thread::spawn(move || {
                let mut v = Vec::with_capacity(count);
                for i in 0..count {
                    let b = BlockAllocation::new(words);
                    assert_eq!(b.words, words);
                    if words <= SMALL_SLAB_MAX_WORDS {
                        let off = (b.ptr as usize) & SMALL_SLAB_MASK;
                        assert!(off >= SMALL_SLAB_HDR_WORDS * 8);
                        assert!(off + words * 8 <= SMALL_SLAB_BYTES);
                    }
                    unsafe {
                        b.ptr.write(i as u64);
                        b.ptr.add(words - 1).write((i as u64) ^ 0x55aa);
                    }
                    v.push(b);
                }
                RawAllocs(v)
            })
            .join()
            .unwrap();
            std::thread::spawn(move || {
                for (i, b) in made.0.iter().enumerate() {
                    unsafe {
                        assert_eq!(b.ptr.read(), i as u64);
                        assert_eq!(b.ptr.add(words - 1).read(), (i as u64) ^ 0x55aa);
                    }
                }
                drop(made);
            })
            .join()
            .unwrap();
        }
    }

    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    #[test]
    fn small_slab_reuses_freed_slots_under_one_percent_survival() {
        // Multi-round churn keeping 1% of allocations alive per round (replacing previous
        // survivors so total live count stays constant) against an isolated `SlabClassSlot`
        // + real-mmap `TestSlabCarrierPool`, so parallel `cargo test` threads cannot skew
        // slab or carrier counts: freed slots in partial slabs must be reused rather than
        // mapping new slabs every round, and every empty slab must reclaim cleanly on drop.
        for &(words, batch, stride) in &[(12usize, 4_000usize, 100usize), (233, 1_000, 33)] {
            let cls = small_slab_class(words).unwrap();
            let class_slot = SlabClassSlot::new();
            let pool = memory::TestSlabCarrierPool::new();
            let live_slabs = || class_slot.lock().unwrap_or_else(|e| e.into_inner()).live_slabs;
            let mut survivors: Vec<*mut u64> = Vec::new();
            let mut after_r1 = 0usize;
            let mut peak_after_r1 = 0usize;
            for round in 0..8 {
                let mut cur = Vec::with_capacity(batch);
                for i in 0..batch {
                    let ptr = alloc_from_slab_in::<false>(&class_slot, cls, 0, words, || {
                        pool.alloc_slab()
                    })
                    .expect("alloc isolated slab slot");
                    unsafe {
                        ptr.write(((round as u64) << 32) | (i as u64));
                    }
                    cur.push(ptr);
                }
                let mut next_surv = Vec::with_capacity(batch / stride + 1);
                for (i, ptr) in cur.into_iter().enumerate() {
                    if i % stride == 0 {
                        next_surv.push(ptr);
                    } else {
                        unsafe {
                            free_to_slab_in::<false>(&class_slot, ptr, |p| pool.free_slab(p));
                        }
                    }
                }
                for ptr in survivors.drain(..) {
                    unsafe {
                        free_to_slab_in::<false>(&class_slot, ptr, |p| pool.free_slab(p));
                    }
                }
                survivors = next_surv;
                let live_now = live_slabs();
                if round == 0 {
                    after_r1 = live_now;
                } else {
                    peak_after_r1 = peak_after_r1.max(live_now);
                }
            }
            // Round 1 fills `ceil(batch / cap)` slabs; rounds 2..8 reuse freed slots in those
            // slabs instead of growing linearly with round count (8x would fail).
            assert!(
                peak_after_r1 <= after_r1 + 2,
                "words={words}: slab count grew across churn rounds (r1={after_r1}, peak={peak_after_r1})"
            );
            for ptr in survivors.drain(..) {
                unsafe {
                    free_to_slab_in::<false>(&class_slot, ptr, |p| pool.free_slab(p));
                }
            }
            let after_drop = live_slabs();
            assert_eq!(
                after_drop, 0,
                "words={words}: empty slabs leaked (after={after_drop})"
            );
            assert!(
                pool.carrier_count() <= memory::SPARE_CARRIER_CAP,
                "words={words}: excess 2 MiB carriers did not unmap (carriers={})",
                pool.carrier_count()
            );
        }
    }

    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    #[test]
    fn small_slab_carriers_pack_into_2mib_vmas_and_reclaim_concurrently() {
        // 1. Isolated real-mmap 2 MiB carrier pool under 4 concurrent threads (256 x 64 KiB
        //    slabs = 16 MiB total -> ~8 carriers at 32 slabs/carrier): verifies packing,
        //    real `madvise` + `munmap` reclamation of every excess empty 2 MiB carrier back
        //    to exact `SPARE_CARRIER_CAP`, and data integrity with zero interference from
        //    parallel `cargo test` threads sharing the process-global `SLAB_POOL`.
        let pool = std::sync::Arc::new(memory::TestSlabCarrierPool::new());
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(5));
        let handles: Vec<_> = (0..4)
            .map(|tid| {
                let pool = std::sync::Arc::clone(&pool);
                let barrier = std::sync::Arc::clone(&barrier);
                std::thread::spawn(move || {
                    let mut live: Vec<Option<*mut u8>> = (0..64)
                        .map(|i| {
                            let ptr = pool.alloc_slab().expect("alloc 64 KiB slab");
                            assert_eq!((ptr as usize) & SMALL_SLAB_MASK, 0);
                            unsafe {
                                ptr.cast::<u64>().write(((tid as u64) << 32) | (i as u64));
                            }
                            Some(ptr)
                        })
                        .collect();
                    barrier.wait();
                    barrier.wait();
                    for i in (0..live.len()).step_by(2) {
                        if let Some(ptr) = live[i].take() {
                            unsafe { pool.free_slab(ptr) };
                        }
                    }
                    for (i, slot) in live.iter().enumerate() {
                        if let Some(ptr) = *slot {
                            unsafe {
                                assert_eq!(ptr.cast::<u64>().read(), ((tid as u64) << 32) | (i as u64));
                            }
                        }
                    }
                    for slot in live.into_iter().flatten() {
                        unsafe { pool.free_slab(slot) };
                    }
                })
            })
            .collect();
        barrier.wait();
        let carriers_peak = pool.carrier_count();
        barrier.wait();
        for h in handles {
            h.join().unwrap();
        }
        // 256 slabs require at least 8 carriers (32 slabs/carrier) and at most 11 even if all
        // 4 threads race on a fresh carrier simultaneously; excess empty carriers must unmap.
        assert!(
            carriers_peak >= 8,
            "256 slabs should occupy at least 8 carriers: peak={carriers_peak}"
        );
        assert!(
            carriers_peak <= 12,
            "256 slabs failed to pack into 2 MiB carriers: peak={carriers_peak}"
        );
        let carriers_after = pool.carrier_count();
        let unmapped = pool.unmapped_carriers();
        assert_eq!(
            carriers_after,
            memory::SPARE_CARRIER_CAP,
            "excess empty 2 MiB carriers did not unmap: peak={carriers_peak}, after={carriers_after}, unmapped={unmapped}"
        );
        assert_eq!(
            unmapped,
            carriers_peak - memory::SPARE_CARRIER_CAP,
            "expected every excess 2 MiB carrier to call munmap: peak={carriers_peak}, unmapped={unmapped}"
        );
        drop(pool);

        // 2. Concurrent `BlockAllocation::new(233)` stress through the sharded `SLAB_CLASSES`
        //    allocator verifying data integrity across interleaved partial drops.
        let handles: Vec<_> = (0..4)
            .map(|tid| {
                std::thread::spawn(move || {
                    let mut live: Vec<Option<BlockAllocation>> = (0..2_000)
                        .map(|i| {
                            let b = BlockAllocation::new(233);
                            unsafe {
                                b.ptr.write(((tid as u64) << 32) | (i as u64));
                            }
                            Some(b)
                        })
                        .collect();
                    for i in (0..live.len()).step_by(2) {
                        live[i] = None;
                    }
                    for (i, slot) in live.iter().enumerate() {
                        if let Some(b) = slot {
                            unsafe {
                                assert_eq!(b.ptr.read(), ((tid as u64) << 32) | (i as u64));
                            }
                        }
                    }
                    drop(live);
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
    }

    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    #[test]
    fn medium_heap_blocks_pack_into_carriers_without_vma_explosion() {
        // 2,584-word blocks (24 KiB page-rounded) pack ~42 per 1 MiB carrier rather than
        // creating one mmap VMA per block (which would hit vm.max_map_count).
        // Isolate from concurrent tests sharing `memory::binary_carriers()`.
        assert!(is_carrier_class(2584));
        let carriers = crate::carrier::Carriers::new(memory::MmapSource::system(), 2);
        let (carriers_before, _, _) = carriers.census();
        assert_eq!(carriers_before, 0);
        let mut live: Vec<Option<*mut u64>> = (0..4_000)
            .map(|_| Some(alloc_from_carrier_in::<false>(&carriers, 0, 2584).unwrap()))
            .collect();
        let (carriers_full, _, _) = carriers.census();
        assert!(
            carriers_full <= 160,
            "4,000 x 2584-word blocks used {} carriers (expected ~96)",
            carriers_full
        );
        // Drop every other block (worst-case interleaving), then reallocate 2,000 more.
        for i in (0..live.len()).step_by(2) {
            let ptr = live[i].take().unwrap();
            unsafe { free_to_carrier_in::<false>(&carriers, ptr, 2584) };
        }
        for i in (0..live.len()).step_by(2) {
            let ptr = alloc_from_carrier_in::<false>(&carriers, 0, 2584).unwrap();
            unsafe {
                ptr.write(i as u64);
                ptr.add(2583).write((i as u64) ^ 0xaa55);
            }
            live[i] = Some(ptr);
        }
        let (carriers_reused, _, _) = carriers.census();
        assert!(
            carriers_reused <= 180,
            "interleaved churn inflated carriers to {} (expected reuse near {})",
            carriers_reused,
            carriers_full
        );
        for (i, slot) in live.iter().enumerate() {
            if i % 2 == 0 {
                let ptr = slot.unwrap();
                unsafe {
                    assert_eq!(ptr.read(), i as u64);
                    assert_eq!(ptr.add(2583).read(), (i as u64) ^ 0xaa55);
                }
            }
        }
        for slot in live.drain(..) {
            let ptr = slot.unwrap();
            unsafe { free_to_carrier_in::<false>(&carriers, ptr, 2584) };
        }
        let (carriers_after, _, _) = carriers.census();
        assert_eq!(
            carriers_after, 0,
            "medium carrier blocks leaked: before={carriers_before}, after={carriers_after}"
        );
        // Smoke-check the production BlockAllocation::new(2584) routing as well.
        let smoke = BlockAllocation::new(2584);
        unsafe {
            smoke.ptr.write(0xdead_beef);
            smoke.ptr.add(2583).write(0x55aa_55aa);
            assert_eq!(smoke.ptr.read(), 0xdead_beef);
            assert_eq!(smoke.ptr.add(2583).read(), 0x55aa_55aa);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn try_relocate_batch_into_young_rebases_terms_mso_and_binary_gc_trigger() {
        let mut p = crate::process::Process::new(
            990_411,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        // Build a single-chunk fragment holding two nested messages: one with a HeapBin and
        // one with a large refc binary (exceeding default bin_vheap_limit so binary_gc_due fires).
        let mut frag = HeapFrag::with_capacity(32);
        let small_bin = make_binary(&mut frag, b"hello-world");
        let msg1 = make_tuple(&mut frag, &[crate::atom!("kv"), Eterm::small(7), small_bin]);
        let big_bytes = vec![0x5Au8; 512 * 1024];
        let big_bin = make_binary(&mut frag, &big_bytes);
        let msg2 = make_tuple(&mut frag, &[crate::atom!("tcp"), Eterm::small(9), big_bin]);
        let mut roots = [msg1, msg2];

        let young_start = p.heap.young.start() as usize;
        let top_before = p.ctx.heap_top() as usize;
        assert!(frag.try_relocate_batch_into_young(&mut roots, &mut p));
        assert!(frag.is_empty());
        let top_after = p.ctx.heap_top() as usize;
        assert!(top_after > top_before);
        // Both rebased roots point into the newly occupied young-heap region.
        for r in roots {
            let addr = r.boxed_ptr() as usize;
            assert!(addr >= top_before && addr < top_after && addr >= young_start);
        }
        assert_eq!(roots[0].tuple_elems()[0], crate::atom!("kv"));
        assert_eq!(roots[0].tuple_elems()[1], Eterm::small(7));
        assert_eq!(
            crate::binary::as_bytes(roots[0].tuple_elems()[2]),
            Some(b"hello-world".as_slice())
        );
        assert_eq!(roots[1].tuple_elems()[0], crate::atom!("tcp"));
        assert_eq!(
            crate::binary::as_bytes(roots[1].tuple_elems()[2]),
            Some(big_bytes.as_slice())
        );
        assert_eq!(p.heap.mso.len(), 1);
        assert!(p.heap.binary_gc_due());
        assert_eq!(p.ctx.heap_limit(), p.ctx.heap_top());

        // When heap_limit == heap_top (no free young room), relocation returns false untouched.
        let mut frag2 = HeapFrag::with_capacity(8);
        let m3 = make_tuple(&mut frag2, &[crate::atom!("wait"), Eterm::small(1)]);
        let mut r3 = [m3];
        assert!(!frag2.try_relocate_batch_into_young(&mut r3, &mut p));
        assert!(!frag2.is_empty());
        assert_eq!(r3[0], m3);
    }
}
