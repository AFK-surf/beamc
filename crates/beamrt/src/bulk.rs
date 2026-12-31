//! Preemptible bulk byte work shared by the BIFs whose cost grows with the bytes they touch:
//! copying into an output sized exactly once (`binary:copy/1,2`; with [`OutputSizing::MeasureFirst`]
//! also `list_to_bitstring/1` and the large-output path of `iolist_to_binary/1`), measuring
//! iodata (`iolist_size/1`) and
//! comparing binaries (`binary:longest_common_prefix/1`, `binary:longest_common_suffix/1`).
//!
//! It also owns how a large output buffer grows. An output whose length is known up front
//! is allocated once ([`exact_vec`]). One whose length only shows at the end
//! (`term_to_binary/1,2`, `unicode:characters_to_binary/1,2,3`, `binary:replace/3,4`) is an
//! [`OutBuf`]: a plain `Vec` up to [`LARGE_OUTPUT`], then fixed [`OUT_CHUNK`] chunks that are
//! never reallocated, joined into one exact buffer a slice at a time at the end. Growing a
//! large `Vec` instead copies all of it inside one slice whenever the allocator moves it,
//! needs the old and the new buffer at once, leaves up to half of the final buffer unused
//! inside the binary, and on Wasm's grow-only linear memory each abandoned copy stays as a
//! high-water mark (and growing in bounded steps moves it more often, not less).
//! `term_to_binary` cannot seal a chunk while a fun's size is still to be patched in
//! after its environment, so a fun whose environment is large (a 32 MiB binary, say) is
//! written into one growing chunk: correct, but that chunk doubles like a plain `Vec`.
//!
//! Every loop here charges one reduction per [`COPY_BYTES_PER_RED`] bytes or per
//! `bif::ELEMS_PER_RED` list cells and stops when the slice runs out; the BIF keeps its
//! progress in a trap (`bif::set_trap`) and resumes from it with the same arguments.
//!
//! GC safety: trap states hold `Eterm`s (iodata cells, the arguments' binaries) and plain
//! Rust buffers. The collector never runs while `Process::trap` is set (`gc::mapped_stack`,
//! `gc::collect_at_suspend` and `collect_inner`'s literal sweep all check it, and a BIF
//! allocates heap fragments instead of collecting), so those terms neither move nor die
//! until the BIF returns. Binary payload pointers are re-derived from the terms on every
//! resume and never kept across a trap.

use crate::bif::{budget_chunk, charge, BifResult, Exc};
use crate::binary;
use crate::heap;
use crate::process::Process;
use crate::term::Eterm;

/// Bytes copied or compared per reduction: a 4000-reduction slice moves 4 MiB.
pub(crate) const COPY_BYTES_PER_RED: usize = 1024;
/// Bytes handled between budget checks.
const CHUNK: usize = 64 * COPY_BYTES_PER_RED;

/// Charges completed work, returning any remainder to charge on later turns.
pub(crate) fn debit_work(budget: &mut usize, used: usize) -> usize {
    let due = used.saturating_sub(*budget);
    *budget = budget.saturating_sub(used);
    due
}

/// How an output whose length the input determines (`list_to_bitstring/1`, the large-output
/// path of `iolist_to_binary/1`) gets its buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OutputSizing {
    /// Walk the input once to measure it, allocate the result exactly, then copy: the
    /// output never needs more memory than its own size.
    MeasureFirst,
    /// Copy in one walk into a buffer that doubles as it fills, then join: no second walk,
    /// but up to twice the output's size while it grows.
    GrowThenJoin,
}

/// The target's sizing. It follows whether freed memory goes back to the system. Wasm's
/// linear memory never shrinks, so every buffer a doubling abandons stays as a high-water
/// mark (a 64 MiB result took over 128 MiB): measure first. Native allocators return large
/// blocks as they are freed, and a second walk over a long list costs 16-60% more time than
/// the doubling's copies (Linux x86-64): grow and join.
pub(crate) const OUTPUT_SIZING: OutputSizing = if cfg!(target_arch = "wasm32") {
    OutputSizing::MeasureFirst
} else {
    OutputSizing::GrowThenJoin
};

/// Outputs past this many bytes continue in fixed chunks.
pub(crate) const LARGE_OUTPUT: usize = 1 << 20;
/// The size of each later chunk of an [`OutBuf`].
pub(crate) const OUT_CHUNK: usize = 1 << 20;

/// A byte output of unknown final length (see the module documentation). While it is one
/// `Vec` it costs no more than one.
#[derive(Default)]
pub(crate) struct OutBuf {
    head: Vec<u8>,
    chunks: Option<Box<Chunks>>,
}

/// The sealed chunks of a large [`OutBuf`], and its join in progress.
#[derive(Default)]
struct Chunks {
    sealed: Vec<Vec<u8>>,
    sealed_len: usize,
    join: Option<Join>,
}

struct Join {
    out: Vec<u8>,
    position: JoinPosition,
}

/// The next sealed chunk to copy and the bytes of it already copied.
#[derive(Default)]
pub(crate) struct JoinPosition {
    chunk: usize,
    offset: usize,
}

impl OutBuf {
    pub(crate) fn new(head: Vec<u8>) -> Self {
        Self { head, chunks: None }
    }

    pub(crate) fn len(&self) -> usize {
        self.chunks.as_ref().map_or(0, |c| c.sealed_len) + self.head.len()
    }

    /// The buffer to append at most `additional` bytes to. Past [`LARGE_OUTPUT`], a chunk
    /// without room for them is sealed first, so a large chunk never reallocates.
    /// `system_limit` when a new chunk's size is beyond what a `Vec` can hold.
    #[inline(always)]
    pub(crate) fn tail(&mut self, additional: usize) -> Result<&mut Vec<u8>, Exc> {
        if self.head.capacity() - self.head.len() < additional
            && (self.chunks.is_some() || self.head.len() + additional > LARGE_OUTPUT)
        {
            self.seal(additional)?;
        }
        Ok(&mut self.head)
    }

    /// Bytes that can be appended to [`OutBuf::tail`] without reallocating a large chunk.
    pub(crate) fn room(&self) -> usize {
        let spare = self.head.capacity() - self.head.len();
        if self.chunks.is_none() {
            spare.max(LARGE_OUTPUT.saturating_sub(self.head.len()))
        } else {
            spare
        }
    }

    /// The buffer being written, never sealed here: for writes that patch earlier bytes.
    pub(crate) fn head(&mut self) -> &mut Vec<u8> {
        &mut self.head
    }

    #[cold]
    #[inline(never)]
    fn seal(&mut self, additional: usize) -> Result<(), Exc> {
        let next = exact_vec(OUT_CHUNK.max(additional))?;
        let full = core::mem::replace(&mut self.head, next);
        if full.is_empty() {
            return Ok(());
        }
        let chunks = self.chunks.get_or_insert_with(Box::default);
        chunks.sealed_len += full.len();
        chunks.sealed.push(full);
        Ok(())
    }

    /// The whole output as one buffer: at once while it is a single `Vec`, else copied into
    /// an exact buffer, at most `*budget` units ([`COPY_BYTES_PER_RED`] bytes each) per call,
    /// freeing each chunk once copied. `None` when the budget ran out first: call again.
    /// `system_limit` when the joined size is beyond what a `Vec` can hold.
    pub(crate) fn join(&mut self, budget: &mut usize) -> Result<Option<Vec<u8>>, Exc> {
        let total = self.len();
        let Some(chunks) = self.chunks.as_deref_mut() else {
            return Ok(Some(core::mem::take(&mut self.head)));
        };
        let mut join = match chunks.join.take() {
            Some(join) => join,
            None => Join { out: exact_vec(total)?, position: JoinPosition::default() },
        };
        if self.drain_join(&mut join.position, budget, |src| join.out.extend_from_slice(src)) {
            return Ok(Some(join.out));
        }
        self.chunks.as_mut().expect("a partial join has chunks").join = Some(join);
        Ok(None)
    }

    pub(crate) fn take_small(&mut self) -> Option<Vec<u8>> {
        self.chunks.is_none().then(|| core::mem::take(&mut self.head))
    }

    /// Copies a large output into storage chosen by the caller and releases each
    /// sealed chunk as it becomes unnecessary.
    pub(crate) fn drain_join(
        &mut self, position: &mut JoinPosition, budget: &mut usize, mut copy: impl FnMut(&[u8]),
    ) -> bool {
        let chunks = self.chunks.as_deref_mut().expect("a large join has chunks");
        while *budget != 0 && position.chunk <= chunks.sealed.len() {
            let src = chunks.sealed.get(position.chunk).unwrap_or(&self.head);
            let n = (src.len() - position.offset)
                .min(CHUNK)
                .min(budget.saturating_mul(COPY_BYTES_PER_RED));
            copy(&src[position.offset..position.offset + n]);
            position.offset += n;
            if position.offset == src.len() {
                if let Some(done) = chunks.sealed.get_mut(position.chunk) {
                    *done = Vec::new();
                }
                position.chunk += 1;
                position.offset = 0;
            }
            *budget -= n.div_ceil(COPY_BYTES_PER_RED);
        }
        if position.chunk <= chunks.sealed.len() {
            return false;
        }
        self.chunks = None;
        self.head = Vec::new();
        true
    }

    /// Gives back the chunks of an output that no longer has a reader.
    pub(crate) fn discard_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        if let Some(chunks) = &mut self.chunks {
            while !chunks.sealed.is_empty() {
                if *budget == 0 {
                    return false;
                }
                let chunk = chunks.sealed.pop().unwrap();
                *budget = budget.saturating_sub(1 + chunk.capacity() / bytes_per_work);
            }
            self.chunks = None;
        }
        if self.head.capacity() != 0 {
            if *budget == 0 {
                return false;
            }
            *budget = budget.saturating_sub(1 + self.head.capacity() / bytes_per_work);
            self.head = Vec::new();
        }
        true
    }

    /// Joins in place ([`OutBuf::join`] charged to `p`'s reductions): true once the output
    /// is one buffer, ready for [`OutBuf::into_vec`]; false when `p` should trap first;
    /// `system_limit` when the joined size is beyond what a `Vec` can hold.
    #[inline]
    pub(crate) fn flatten(&mut self, p: &mut Process) -> Result<bool, Exc> {
        if self.chunks.is_none() {
            return Ok(true);
        }
        let mut budget = p.ctx.reds_left.max(1) as usize;
        let before = budget;
        let joined = self.join(&mut budget);
        charge(p, (before - budget) as i64);
        Ok(match joined? {
            Some(out) => {
                self.head = out;
                true
            }
            None => false,
        })
    }

    /// The output of a flattened buffer.
    pub(crate) fn into_vec(self) -> Vec<u8> {
        debug_assert!(self.chunks.is_none(), "OutBuf::flatten first");
        self.head
    }
}

/// A buffer for exactly `len` bytes, allocated once: `system_limit` when `len` is beyond what
/// a `Vec` can hold. Memory that is not there for it ends the instance (the global allocator
/// calls `fatal::out_of_memory`), unless it is a scope's own that ran out.
pub(crate) fn exact_vec(len: usize) -> Result<Vec<u8>, Exc> {
    let mut v = Vec::new();
    if !crate::scope::has_room(len) {
        return Err(Exc::system_limit());
    }
    v.try_reserve_exact(len).map_err(|_| Exc::system_limit())?;
    Ok(v)
}

/// Charges `bytes` of copying or comparing; true when the slice is used up.
fn spend(p: &mut Process, bytes: usize) -> bool {
    charge(p, bytes.div_ceil(COPY_BYTES_PER_RED) as i64);
    p.ctx.reds_left <= 0
}

/// Writes whole bytes `from..from + dst.len()` of bitstring `t` to `dst`, at any bit offset.
pub(crate) fn copy_into(t: Eterm, from: usize, dst: &mut [u8]) {
    let (base, off, size) = binary::parts(t);
    let bit = off + from as u64 * 8;
    assert!(bit + dst.len() as u64 * 8 <= off + size);
    if dst.is_empty() {
        return;
    }
    let shift = (bit % 8) as u32;
    // SAFETY: the assert keeps every byte read inside the bitstring's payload; with a
    // shift, byte `n` of `src` still holds bits of the range's last byte.
    unsafe {
        let src = base.add((bit / 8) as usize);
        if shift == 0 {
            core::ptr::copy_nonoverlapping(src, dst.as_mut_ptr(), dst.len());
        } else {
            let src = core::slice::from_raw_parts(src, dst.len() + 1);
            for (slot, pair) in dst.iter_mut().zip(src.windows(2)) {
                *slot = (pair[0] << shift) | (pair[1] >> (8 - shift));
            }
        }
    }
}

/// Bytes `from..from + buf.len()` of bitstring `t`: borrowed when byte-aligned, else
/// shifted into `buf`.
pub(crate) fn bytes_at(t: Eterm, from: usize, buf: &mut [u8]) -> &[u8] {
    if let Some(bytes) = binary::as_bytes(t) {
        return &bytes[from..from + buf.len()];
    }
    copy_into(t, from, buf);
    buf
}

/// Appends bytes `*from..to` of bitstring `t` to `out` until done (true) or out of
/// reductions (false, `*from` records the progress).
pub(crate) fn copy_range(
    p: &mut Process,
    out: &mut Vec<u8>,
    t: Eterm,
    from: &mut usize,
    to: usize,
) -> bool {
    while *from < to {
        let n = (to - *from).min(CHUNK);
        let start = out.len();
        if let Some(bytes) = binary::as_bytes(t) {
            out.extend_from_slice(&bytes[*from..*from + n]);
        } else {
            out.resize(start + n, 0);
            copy_into(t, *from, &mut out[start..]);
        }
        *from += n;
        if spend(p, n) && *from < to {
            return false;
        }
    }
    true
}

/// Fills `out` up to `total` bytes with `src` (a binary of `len > 0` bytes) repeated;
/// true when full. After the first copy of `src` it doubles from `out` itself.
fn fill_repeat(p: &mut Process, out: &mut Vec<u8>, src: Eterm, len: usize, total: usize) -> bool {
    while out.len() < total {
        let written = out.len();
        if written < len {
            let mut from = written;
            if !copy_range(p, out, src, &mut from, len.min(total)) {
                return false;
            }
            continue;
        }
        // out[i] == src[i % len], so out[s..s + n] continues the pattern at `written`.
        let s = written % len;
        let n = (total - written).min(written - s).min(CHUNK);
        out.extend_from_within(s..s + n);
        if spend(p, n) && out.len() < total {
            return false;
        }
    }
    true
}

struct CopyState {
    out: Vec<u8>,
    len: usize,
    total: usize,
}

/// `binary:copy/1,2`: one exact output buffer, filled across slices.
pub(crate) fn binary_copy(p: &mut Process, a: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_BINARY_COPY};

    let mut state = if let Some(state) = take_trap::<CopyState>(p, BIF_BINARY_COPY) {
        *state
    } else {
        if !a[0].is_binary() {
            return Err(Exc::badarg());
        }
        let times = match a.get(1) {
            Some(t) => crate::bif::as_usize(*t)?,
            None => 1,
        };
        let len = binary::byte_size(a[0]) as usize;
        let total = len
            .checked_mul(times)
            .filter(|&total| total <= isize::MAX as usize)
            .ok_or_else(Exc::system_limit)?;
        if total <= crate::term::HEAP_BIN_LIMIT {
            let mut out = [0; crate::term::HEAP_BIN_LIMIT];
            if total != 0 {
                copy_into(a[0], 0, &mut out[..len]);
                for i in len..total {
                    out[i] = out[i - len];
                }
            }
            return Ok(heap::make_binary(p, &out[..total]));
        }
        CopyState {
            out: exact_vec(total)?,
            len,
            total,
        }
    };
    if fill_repeat(p, &mut state.out, a[0], state.len, state.total) {
        return Ok(heap::make_binary_from_vec(p, state.out));
    }
    Err(set_trap(p, BIF_BINARY_COPY, state))
}

/// A leaf of iodata or of a bitstring list, in order.
pub(crate) enum Item {
    Byte(u8),
    Bits(Eterm),
}

/// A preemptible in-order walk over iodata (`bits == false`: bytes, whole-byte binaries,
/// nested lists, binary tails) or bitstring lists (`bits == true`: any bitstring), with
/// pending tails on the heap rather than the OS stack.
pub(crate) struct IoWalk {
    cur: Eterm,
    tails: crate::term::InlineStack<Eterm>,
    bits: bool,
}

impl IoWalk {
    pub(crate) fn new(root: Eterm, bits: bool) -> Self {
        Self {
            cur: root,
            tails: crate::term::InlineStack::new(),
            bits,
        }
    }

    /// Resumes at `cur`, then the pending tails `tails` (popped from the end).
    pub(crate) fn resume(cur: Eterm, pending: &[Eterm], bits: bool) -> Self {
        let mut tails = crate::term::InlineStack::new();
        for &tail in pending {
            tails.push(tail);
        }
        Self { cur, tails, bits }
    }

    fn leaf(&self, t: Eterm) -> Result<Eterm, Exc> {
        if if self.bits {
            t.is_bitstring()
        } else {
            t.is_binary()
        } {
            Ok(t)
        } else {
            Err(Exc::badarg())
        }
    }

    /// Consumes up to `max` consecutive byte cells at the walk's position, passing each
    /// byte to `sink`, and returns how many: byte lists without a call per byte.
    #[inline(always)]
    fn bytes_run(&mut self, max: usize, mut sink: impl FnMut(u8)) -> Result<usize, Exc> {
        let mut cur = self.cur;
        let mut n = 0;
        while n < max && cur.is_cons() {
            let Some(byte) = cur.head().as_small() else {
                break;
            };
            sink(u8::try_from(byte).map_err(|_| Exc::badarg())?);
            cur = cur.tail();
            n += 1;
        }
        self.cur = cur;
        Ok(n)
    }

    /// The next leaf (`None` at the end); `badarg` on anything else.
    pub(crate) fn next(&mut self) -> Result<Option<Item>, Exc> {
        loop {
            let cur = self.cur;
            if cur.is_cons() {
                let head = cur.head();
                let tail = cur.tail();
                if let Some(byte) = head.as_small() {
                    self.cur = tail;
                    return u8::try_from(byte)
                        .map(|byte| Some(Item::Byte(byte)))
                        .map_err(|_| Exc::badarg());
                }
                if head.is_cons() {
                    if !tail.is_nil() {
                        self.tails.push(tail);
                    }
                    self.cur = head;
                } else if head.is_nil() {
                    self.cur = tail;
                } else {
                    self.cur = tail;
                    return self.leaf(head).map(|t| Some(Item::Bits(t)));
                }
            } else if cur.is_nil() {
                match self.tails.pop() {
                    Some(tail) => self.cur = tail,
                    None => return Ok(None),
                }
            } else {
                self.cur = Eterm::NIL;
                return self.leaf(cur).map(|t| Some(Item::Bits(t)));
            }
        }
    }
}

/// What an [`IoSize`] adds up.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Measure {
    /// Bytes of iodata (`iolist_size/1`).
    Bytes,
    /// Bits of a bitstring list (`list_to_bitstring/1`).
    Bits,
    /// Bytes `iolist_to_iovec/1` copies before the next binary it keeps as a segment.
    IovecRun,
}

/// Binaries longer than this, byte-aligned, become their own `iolist_to_iovec/1` segment.
pub(crate) const IOVEC_SEGMENT_BYTES: usize = 512;

/// Preemptible measurement of iodata or a bitstring list.
pub(crate) struct IoSize {
    walk: IoWalk,
    total: u128,
    measure: Measure,
}

impl IoSize {
    pub(crate) fn new(walk: IoWalk, measure: Measure) -> Self {
        Self {
            walk,
            total: 0,
            measure,
        }
    }

    /// The total (`Ok(Some)`), or `Ok(None)` when the slice ran out first.
    pub(crate) fn run(&mut self, p: &mut Process) -> Result<Option<u128>, Exc> {
        let mut steps = 0;
        loop {
            let run = self.walk.bytes_run(RUN_CELLS, |_| {})?;
            if run != 0 {
                let unit = if self.measure == Measure::Bits { 8 } else { 1 };
                self.total += (run * unit) as u128;
                if spend_cells(p, &mut steps, run) {
                    return Ok(None);
                }
                continue;
            }
            match self.walk.next()? {
                None => return Ok(Some(self.total)),
                Some(Item::Byte(_)) => {
                    self.total += if self.measure == Measure::Bits { 8 } else { 1 }
                }
                Some(Item::Bits(t)) => {
                    let bits = binary::bit_size(t);
                    self.total += match self.measure {
                        Measure::Bits => u128::from(bits),
                        Measure::Bytes => u128::from(bits / 8),
                        Measure::IovecRun => {
                            let aligned = binary::as_bytes(t).is_some();
                            if aligned && bits / 8 > IOVEC_SEGMENT_BYTES as u64 {
                                return Ok(Some(self.total));
                            }
                            u128::from(bits / 8)
                        }
                    };
                }
            }
            if budget_chunk(p, &mut steps) {
                return Ok(None);
            }
        }
    }
}

/// Byte cells consumed between budget checks.
const RUN_CELLS: usize = 16 * crate::bif::ELEMS_PER_RED;

/// Charges `cells` more list cells to `*steps`: true when the slice is used up.
#[inline]
fn spend_cells(p: &mut Process, steps: &mut usize, cells: usize) -> bool {
    use crate::bif::ELEMS_PER_RED;
    *steps += cells;
    if *steps < ELEMS_PER_RED {
        return false;
    }
    charge(p, (*steps / ELEMS_PER_RED) as i64);
    *steps %= ELEMS_PER_RED;
    p.ctx.reds_left <= 0
}

/// List cells the first call of `iolist_size/1` walks with the original unchecked loop
/// (`binary::iolist_size`, flat lists without a stack): short iodata, the framed-I/O
/// shape, costs what it did. Longer iodata is measured again by a preemptible [`IoSize`].
const QUICK_CELLS: usize = 4096;

/// `iolist_size/1`: preemptible over any number of list cells.
pub(crate) fn iolist_size(p: &mut Process, a: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_IOLIST_SIZE};

    if !a[0].is_cons() {
        // Not a list: nothing to walk (and never a trapped measurement).
        return if a[0].is_nil() {
            Ok(Eterm::small(0))
        } else if a[0].is_binary() {
            Ok(heap::make_uint(p, binary::byte_size(a[0])))
        } else {
            Err(Exc::badarg())
        };
    }
    let resumed = if p.trap.is_some() {
        take_trap::<IoSize>(p, BIF_IOLIST_SIZE)
    } else {
        None
    };
    let mut state = match resumed {
        Some(state) => *state,
        None => {
            use binary::IolistSizeError;
            match binary::iolist_size(a[0], QUICK_CELLS) {
                Ok((size, cells)) => {
                    charge(p, (cells / crate::bif::ELEMS_PER_RED) as i64);
                    return Ok(make_size(p, size));
                }
                Err(IolistSizeError::BadArg) => return Err(Exc::badarg()),
                Err(IolistSizeError::Overflow) => return Err(Exc::system_limit()),
                Err(IolistSizeError::Long) => {
                    charge(p, (QUICK_CELLS / crate::bif::ELEMS_PER_RED) as i64);
                    IoSize::new(IoWalk::new(a[0], false), Measure::Bytes)
                }
            }
        }
    };
    let Some(size) = state.run(p)? else {
        return Err(set_trap(p, BIF_IOLIST_SIZE, state));
    };
    Ok(make_size(p, size))
}

#[inline(always)]
fn make_size(p: &mut Process, size: u128) -> Eterm {
    if let Ok(size) = u64::try_from(size) {
        heap::make_uint(p, size)
    } else {
        heap::make_bignum(p, false, &[size as u64, (size >> 64) as u64])
    }
}

enum BitlistPhase {
    Size(IoSize),
    Copy {
        walk: IoWalk,
        out: binary::BitWriter,
        /// The bitstring being copied and the bits of it already written.
        part: Option<(Eterm, u64)>,
    },
}

/// [`list_to_bitstring`]'s first look: a short list (at most [`QUICK_CELLS`] cells whose
/// bitstrings add up to at most [`CHUNK`] bytes) is written in one go without a resumable
/// walk; `None` hands anything longer to the walk.
fn quick_bitlist(root: Eterm) -> Result<Option<(binary::BitWriter, usize)>, Exc> {
    let mut w = binary::BitWriter::default();
    let mut tails = crate::term::InlineStack::<Eterm>::new();
    let mut cur = root;
    let mut cells = 0;
    loop {
        while cur.is_cons() {
            if cells == QUICK_CELLS {
                return Ok(None);
            }
            cells += 1;
            let head = cur.head();
            let tail = cur.tail();
            if let Some(byte) = head.as_small() {
                w.put_bits(u64::from(u8::try_from(byte).map_err(|_| Exc::badarg())?), 8);
            } else if head.is_bitstring() {
                if !put_short(&mut w, head) {
                    return Ok(None);
                }
            } else if head.is_cons() {
                if !tail.is_nil() {
                    tails.push(tail);
                }
                cur = head;
                continue;
            } else if !head.is_nil() {
                return Err(Exc::badarg());
            }
            cur = tail;
        }
        if cur.is_bitstring() {
            if !put_short(&mut w, cur) {
                return Ok(None);
            }
        } else if !cur.is_nil() {
            return Err(Exc::badarg());
        }
        match tails.pop() {
            Some(tail) => cur = tail,
            None => return Ok(Some((w, cells))),
        }
    }
}

/// Writes bitstring `t` while the output stays within [`CHUNK`] bytes.
#[inline]
fn put_short(w: &mut binary::BitWriter, t: Eterm) -> bool {
    let (base, off, size) = binary::parts(t);
    if w.bits + size > CHUNK as u64 * 8 {
        return false;
    }
    w.put_bitstring(base, off, size);
    true
}

/// `list_to_bitstring/1`, sized by the target's [`OUTPUT_SIZING`]; copies in slices.
pub(crate) fn list_to_bitstring(p: &mut Process, a: &[Eterm]) -> BifResult {
    list_to_bitstring_sized(p, a, OUTPUT_SIZING)
}

/// [`list_to_bitstring`] with the sizing given: the first call picks the phase, which a
/// trap keeps, so every resumption continues the same way.
pub(crate) fn list_to_bitstring_sized(p: &mut Process, a: &[Eterm], sizing: OutputSizing) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_BITLIST};

    let resumed = if p.trap.is_some() {
        take_trap::<BitlistPhase>(p, BIF_BITLIST)
    } else {
        None
    };
    let mut phase = if let Some(phase) = resumed {
        *phase
    } else {
        if !(a[0].is_cons() || a[0].is_nil()) {
            return Err(Exc::badarg());
        }
        if let Some((bits, cells)) = quick_bitlist(a[0])? {
            let bytes = bits.bytes.len();
            charge(p, (bytes / COPY_BYTES_PER_RED + cells / crate::bif::ELEMS_PER_RED) as i64);
            return Ok(bits.finish(p));
        }
        if sizing == OutputSizing::MeasureFirst {
            BitlistPhase::Size(IoSize::new(IoWalk::new(a[0], true), Measure::Bits))
        } else {
            BitlistPhase::Copy {
                walk: IoWalk::new(a[0], true),
                out: binary::BitWriter::default(),
                part: None,
            }
        }
    };
    if let BitlistPhase::Size(size) = &mut phase {
        let Some(bits) = size.run(p)? else {
            return Err(set_trap(p, BIF_BITLIST, phase));
        };
        let bytes = usize::try_from(bits.div_ceil(8))
            .ok()
            .filter(|&n| n <= isize::MAX as usize)
            .ok_or_else(Exc::system_limit)?;
        phase = BitlistPhase::Copy {
            walk: IoWalk::new(a[0], true),
            out: binary::BitWriter {
                bytes: exact_vec(bytes)?,
                bits: 0,
            },
            part: None,
        };
    }
    let BitlistPhase::Copy { walk, out, part } = &mut phase else {
        unreachable!("measured above");
    };
    let mut steps = 0;
    loop {
        if let Some((t, done)) = *part {
            let (base, off, size) = binary::parts(t);
            let n = (size - done).min(CHUNK as u64 * 8);
            out.put_bitstring(base, off + done, n);
            *part = (done + n < size).then_some((t, done + n));
            if spend(p, (n / 8) as usize) && part.is_some() {
                return Err(set_trap(p, BIF_BITLIST, phase));
            }
            continue;
        }
        // Runs of byte cells go straight into the output.
        let aligned = out.bits % 8 == 0;
        let run = walk.bytes_run(RUN_CELLS, |byte| {
            if aligned {
                out.bytes.push(byte);
            } else {
                out.put_bits(u64::from(byte), 8);
            }
        })?;
        if run != 0 {
            if aligned {
                out.bits += 8 * run as u64;
            }
            if spend_cells(p, &mut steps, run) {
                return Err(set_trap(p, BIF_BITLIST, phase));
            }
            continue;
        }
        match walk.next()? {
            None => break,
            Some(Item::Byte(byte)) => out.put_bits(u64::from(byte), 8),
            Some(Item::Bits(t)) => *part = Some((t, 0)),
        }
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_BITLIST, phase));
        }
    }
    let BitlistPhase::Copy { out, .. } = phase else {
        unreachable!("copying above");
    };
    Ok(out.finish(p))
}

struct AffixState {
    /// List cells not collected into `bins` yet.
    rest: Eterm,
    bins: Vec<Eterm>,
    /// The common length found so far is at least `done` and at most `limit`.
    done: usize,
    limit: usize,
    /// Within the chunk at `done`: the next binary to compare with the first, and the
    /// common length of the chunk so far.
    next: usize,
    same: usize,
}

/// `binary:longest_common_prefix/1` (`suffix == false`) and `..._suffix/1`: collects the
/// list and then compares a chunk of every binary at a time, both preemptibly.
pub(crate) fn common_affix(p: &mut Process, a: &[Eterm], suffix: bool) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_COMMON_AFFIX};

    let resumed = if p.trap.is_some() {
        take_trap::<AffixState>(p, BIF_COMMON_AFFIX)
    } else {
        None
    };
    let mut state = resumed.map(|state| *state).unwrap_or(AffixState {
        rest: a[0],
        bins: Vec::new(),
        done: 0,
        limit: usize::MAX,
        next: 1,
        same: usize::MAX,
    });
    let mut steps = 0;
    while state.rest.is_cons() {
        let b = state.rest.head();
        if !b.is_binary() {
            return Err(Exc::badarg());
        }
        state.limit = state.limit.min(binary::byte_size(b) as usize);
        state.bins.push(b);
        state.rest = state.rest.tail();
        if budget_chunk(p, &mut steps) && state.rest.is_cons() {
            return Err(set_trap(p, BIF_COMMON_AFFIX, state));
        }
    }
    if !state.rest.is_nil() || state.bins.is_empty() {
        return Err(Exc::badarg());
    }
    let mut first = [0; COPY_BYTES_PER_RED];
    let mut other = [0; COPY_BYTES_PER_RED];
    while state.done < state.limit {
        let n = (state.limit - state.done).min(COPY_BYTES_PER_RED);
        let done = state.done;
        let at = |b: Eterm| {
            if suffix {
                binary::byte_size(b) as usize - done - n
            } else {
                done
            }
        };
        let head = bytes_at(state.bins[0], at(state.bins[0]), &mut first[..n]);
        state.same = state.same.min(n);
        while state.next < state.bins.len() {
            let b = state.bins[state.next];
            let bytes = bytes_at(b, at(b), &mut other[..n]);
            let equal = if head == bytes {
                n
            } else if suffix {
                head.iter()
                    .rev()
                    .zip(bytes.iter().rev())
                    .take_while(|(x, y)| x == y)
                    .count()
            } else {
                head.iter().zip(bytes).take_while(|(x, y)| x == y).count()
            };
            state.same = state.same.min(equal);
            state.next += 1;
            if spend(p, n) && state.next < state.bins.len() {
                return Err(set_trap(p, BIF_COMMON_AFFIX, state));
            }
        }
        state.done += state.same;
        if state.same < n {
            break;
        }
        state.next = 1;
        state.same = usize::MAX;
        if spend(p, n) && state.done < state.limit {
            return Err(set_trap(p, BIF_COMMON_AFFIX, state));
        }
    }
    Ok(Eterm::small(state.done as i64))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap;

    const MIB: usize = 1 << 20;

    fn process() -> Process {
        let mut p = Process::new(
            990_400,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        p.ctx.reds_left = i64::MAX;
        p
    }

    /// Both sizings give the same bitstring across slices, whichever the target uses.
    #[test]
    fn list_to_bitstring_gives_the_same_bits_with_either_sizing() {
        let mut want: Option<Vec<u8>> = None;
        for sizing in [OutputSizing::MeasureFirst, OutputSizing::GrowThenJoin] {
            let mut p = process();
            let backing = heap::make_binary(&mut p, &[0b1010_0000]);
            let bits = heap::make_sub_binary(&mut p, backing, 0, 3);
            let mut cells = Vec::new();
            for i in 0..200_000u32 {
                cells.push(if i % 3 == 0 { bits } else { Eterm::small(i64::from(i % 251)) });
            }
            let list = heap::make_list(&mut p, &cells);
            let mut slices = 0;
            let out = loop {
                p.ctx.reds_left = 1000;
                match list_to_bitstring_sized(&mut p, &[list], sizing) {
                    Ok(t) => break t,
                    Err(e) => assert_eq!(e, Exc::trap(), "{sizing:?}"),
                }
                slices += 1;
            };
            assert!(slices > 1, "{sizing:?} took one slice");
            let (base, off, size) = binary::parts(out);
            assert_eq!(off, 0);
            let bytes = unsafe { core::slice::from_raw_parts(base, size.div_ceil(8) as usize) }.to_vec();
            match &want {
                None => want = Some(bytes),
                Some(w) => assert_eq!(&bytes, w, "{sizing:?}"),
            }
        }
    }

    /// Past `LARGE_OUTPUT` every chunk is allocated once at `OUT_CHUNK`, and joining in
    /// small slices gives back the bytes in order.
    #[test]
    fn out_buf_chunks_never_reallocate() {
        let mut out = OutBuf::default();
        let mut want = Vec::new();
        let mut n = 0usize;
        while want.len() < 5 * OUT_CHUNK + 123 {
            let k = n * 7919 % 1500 + 1;
            let bytes: Vec<u8> = (0..k).map(|i| (n + i) as u8).collect();
            let chunked = out.chunks.is_some();
            let tail = out.tail(k).expect("chunk");
            let cap = tail.capacity();
            tail.extend_from_slice(&bytes);
            if chunked {
                assert_eq!(tail.capacity(), cap, "write {n} reallocated a chunk");
            }
            want.extend_from_slice(&bytes);
            n += 1;
        }
        let sealed = &out.chunks.as_ref().expect("chunked").sealed;
        assert!(sealed.len() >= 4);
        assert!(sealed[0].capacity() <= 2 * LARGE_OUTPUT);
        for chunk in &sealed[1..] {
            assert_eq!(chunk.capacity(), OUT_CHUNK);
        }
        assert_eq!(out.len(), want.len());
        let mut budget = 1;
        assert!(out.join(&mut budget).expect("joined").is_none());
        assert_eq!(budget, 0);
        assert_eq!(
            out.chunks.as_ref().unwrap().join.as_ref().unwrap().out.len(),
            COPY_BYTES_PER_RED,
        );
        let joined = loop {
            let mut budget = 3;
            if let Some(joined) = out.join(&mut budget).expect("joined") {
                break joined;
            }
        };
        assert_eq!(joined.capacity(), want.len());
        assert_eq!(joined, want);
    }

    /// Calls `m:f(args)` in slices of `reds` reductions until it returns.
    fn sliced(p: &mut Process, reds: i64, m: &str, f: &str, args: &[Eterm]) -> Eterm {
        let idx = crate::bif::lookup(crate::atom::atom(m), crate::atom::atom(f), args.len())
            .expect("registered BIF");
        loop {
            p.ctx.reds_left = reds;
            match crate::bif::call(p, idx, args) {
                Ok(t) => return t,
                Err(e) if e.is_trap() => {}
                Err(e) => panic!("{m}:{f} raised {e:?}"),
            }
        }
    }

    /// The Wasm path: past 1 MiB of output the rest is measured (in slices too) and the
    /// output allocated once; the bytes are the same with any budget.
    #[test]
    fn measured_outputs_match_with_any_budget() {
        let mut p = process();
        let data: Vec<u8> = (0..3 * MIB + 11).map(|i| (i * 7 + i / 251) as u8).collect();
        let big = heap::make_binary(&mut p, &data);
        let orig = heap::make_binary(&mut p, &data[..MIB + 4]);
        let shifted = heap::make_sub_binary(&mut p, orig, 3, (MIB as u64 + 3) * 8);
        let shifted_bytes = binary::to_bytes(shifted);
        let bytes: Vec<Eterm> = data[..300].iter().map(|&b| Eterm::small(i64::from(b))).collect();
        let row = heap::make_list(&mut p, &bytes);
        let small = heap::make_binary(&mut p, &data[..600]);
        let mut items = Vec::new();
        let mut want = Vec::new();
        for i in 0..6000 {
            items.push(row);
            want.extend_from_slice(&data[..300]);
            if i % 1500 == 0 {
                items.extend([shifted, small]);
                want.extend_from_slice(&shifted_bytes);
                want.extend_from_slice(&data[..600]);
            }
        }
        let rows = heap::make_list(&mut p, &items);
        let iodata = heap::make_cons(&mut p, rows, big);
        want.extend_from_slice(&data);
        let bits = heap::make_sub_binary(&mut p, small, 0, 5);
        let bitlist = heap::make_list(&mut p, &[iodata, bits]);
        let mut want_bits = want.clone();
        want_bits.push(data[0] & 0xf8);
        for reds in [1, 37, 4000, i64::MAX / 2] {
            let out = sliced(&mut p, reds, "erlang", "iolist_to_binary", &[iodata]);
            assert_eq!(binary::to_bytes(out), want, "{reds} reductions a slice");
            let iovec = sliced(&mut p, reds, "erlang", "iolist_to_iovec", &[iodata]);
            let flat: Vec<u8> = iovec.list_iter().flat_map(binary::to_bytes).collect();
            assert_eq!(flat, want, "{reds} reductions a slice (iovec)");
            let out = sliced(&mut p, reds, "erlang", "list_to_bitstring", &[bitlist]);
            assert_eq!(binary::bit_size(out), want.len() as u64 * 8 + 5);
            assert_eq!(binary::to_bytes(out), want_bits, "{reds} reductions a slice (bits)");
        }
    }

    /// `iolist_size/1` (its flat fast path, then the walk) and the walk alone agree.
    fn size(t: Eterm) -> Result<u128, Exc> {
        let mut p = process();
        let walked = IoSize::new(IoWalk::new(t, false), Measure::Bytes)
            .run(&mut p)
            .map(|size| size.expect("unbounded budget"));
        let bif = iolist_size(&mut p, &[t]).map(|n| n.as_small().expect("small size") as u128);
        assert_eq!(bif, walked);
        bif
    }

    #[test]
    fn iolist_size_validates_leaves_and_improper_tails_without_copying() {
        let mut heap = heap::HeapFrag::new();
        let large = heap::make_binary(&mut heap, &[0x95; 4096]);
        let shifted = heap::make_sub_binary(&mut heap, large, 4, 16);
        let bitstring = heap::make_sub_binary(&mut heap, large, 4, 15);
        let small = heap::make_binary(&mut heap, &[42]);
        let byte = Eterm::small(255);
        let mut data = heap::make_cons(&mut heap, byte, shifted);
        for _ in 0..200_000 {
            data = heap::make_list(&mut heap, &[data, byte]);
        }
        let valid = heap::make_list(&mut heap, &[Eterm::NIL, data, small, large]);
        assert_eq!(size(valid), Ok(204_100));
        let flat_bins =
            heap::make_list(&mut heap, &[small, large, shifted, byte, Eterm::NIL, large]);
        assert_eq!(size(flat_bins), Ok(1 + 4096 + 2 + 1 + 4096));
        // Non-empty flat prefix -> handoff to nested list -> nested byte -> outer improper binary tail.
        let p1 = heap::make_binary(&mut heap, &[1, 2]);
        let p3 = heap::make_list(&mut heap, &[Eterm::small(3)]);
        let p4 = heap::make_binary(&mut heap, &[4]);
        let p34 = heap::make_cons(&mut heap, p3, p4);
        let handoff_improper = heap::make_cons(&mut heap, p1, p34);
        assert_eq!(size(handoff_improper), Ok(4));
        let non_bin_boxed = heap::make_tuple(&mut heap, &[Eterm::small(1)]);
        assert_eq!(size(non_bin_boxed), Err(Exc::badarg()));
        assert_eq!(
            size(heap::make_list(&mut heap, &[small, non_bin_boxed])),
            Err(Exc::badarg())
        );
        assert_eq!(size(Eterm::NIL), Ok(0));
        assert_eq!(size(shifted), Ok(2));
        assert_eq!(size(byte), Err(Exc::badarg()));
        for invalid in [Eterm::small(-1), Eterm::small(256), Eterm::TRUE, bitstring] {
            let bad_head = heap::make_cons(&mut heap, invalid, Eterm::NIL);
            let bad_tail = heap::make_cons(&mut heap, byte, invalid);
            assert_eq!(size(bad_head), Err(Exc::badarg()));
            assert_eq!(size(bad_tail), Err(Exc::badarg()));
        }
    }
}
