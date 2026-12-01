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
use crate::term::{
    self, header, header_arity, header_subtag, is_header_word, Eterm, OffHeapHeader,
};
use beamc_core::abi;
use beamc_core::abi_names::term_layout::{
    HEAP_BIN_DATA, REFC_BIN_BLOB, SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE,
};
use std::alloc::{alloc, dealloc, Layout};
use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::Mutex;

/// Raw, uninitialised, 8-byte aligned block of `words` machine words.
pub struct Block {
    ptr: *mut u64,
    words: usize,
}

unsafe impl Send for Block {}

/// Blocks at least this large (128 KiB: glibc serves them with fresh `mmap`ed or trimmed
/// pages) are recycled through a per-thread pool instead of being freed.
const POOL_MIN_WORDS: usize = 16 * 1024;
/// At most this many pooled large blocks per thread...
const POOL_MAX_BLOCKS: usize = 8;
/// ...holding at most this many words (64 MiB).
const POOL_MAX_WORDS: usize = 8 * 1024 * 1024;
/// Smaller blocks of the heap-size ladder (young heaps of processes with little live data, collected every few
/// microseconds in allocation-heavy loops, Track 12B) have a pool of their own, so a
/// minor GC swaps its from-space for a warm block of the same size instead of a
/// `malloc` / `free` pair: at most this many per thread...
const SMALL_POOL_MAX_BLOCKS: usize = 16;
/// ...holding at most this many words (1 MiB).
const SMALL_POOL_MAX_WORDS: usize = 128 * 1024;

// The small pool also reuses size-classed blocks for short-lived fragments.
const FRAG_POOL_MAX_WORDS: usize = 256;

fn pool_small_block(words: usize) -> bool {
    (4..=FRAG_POOL_MAX_WORDS).contains(&words) && words.is_power_of_two()
        || crate::process::is_ladder_size(words)
}

/// Per-thread pool of freed blocks, reused by exact size (Track 9C, small blocks Track
/// 12B). A GC allocates a fresh to-space and frees the from-space every cycle; with heap
/// sizes on OTP's Fibonacci ladder the next cycle usually asks for exactly a size just
/// freed, so a steady-state GC reuses warm, already mapped memory instead of page-faulting
/// a new `mmap` (and `munmap`ping the old one, which IPIs every other scheduler for the
/// TLB shootdown) or taking the allocator's locks.
struct BlockPool {
    blocks: Vec<(usize, *mut u64)>,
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
    fn take(&mut self, words: usize) -> Option<*mut u64> {
        let i = self.blocks.iter().rposition(|&(w, _)| w == words)?;
        let (_, ptr) = self.blocks.swap_remove(i);
        self.words -= words;
        Some(ptr)
    }
    /// Keeps a freed block, dropping the oldest ones beyond the limits.
    fn put(&mut self, words: usize, ptr: *mut u64, max_blocks: usize, max_words: usize) {
        while !self.blocks.is_empty()
            && (self.blocks.len() >= max_blocks || self.words + words > max_words)
        {
            let (w, old) = self.blocks.remove(0);
            self.words -= w;
            // SAFETY: pooled blocks were allocated by `Block::new` with `w` words.
            unsafe { dealloc(old as *mut u8, Layout::array::<u64>(w).expect("layout")) }
        }
        self.blocks.push((words, ptr));
        self.words += words;
    }
}

impl Drop for BlockPool {
    fn drop(&mut self) {
        for (w, p) in self.blocks.drain(..) {
            // SAFETY: pooled blocks were allocated by `Block::new` with `w` words.
            unsafe { dealloc(p as *mut u8, Layout::array::<u64>(w).expect("layout")) }
        }
    }
}

/// `(small, large)` pools of this thread.
type Pools = (BlockPool, BlockPool);

thread_local! {
    static BLOCK_POOL: core::cell::RefCell<Pools> = const {
        core::cell::RefCell::new((BlockPool::new(), BlockPool::new()))
    };
}

impl Block {
    pub fn new(words: usize) -> Self {
        let words = words.max(1);
        let large = words >= POOL_MIN_WORDS;
        if large || pool_small_block(words) {
            let reused = BLOCK_POOL
                .try_with(|p| {
                    let mut p = p.try_borrow_mut().ok()?;
                    if large {
                        p.1.take(words)
                    } else {
                        p.0.take(words)
                    }
                })
                .ok()
                .flatten();
            if let Some(ptr) = reused {
                return Block { ptr, words };
            }
        }
        let layout = Layout::array::<u64>(words).expect("heap block too large");
        let ptr = unsafe { alloc(layout) } as *mut u64;
        if ptr.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        Block { ptr, words }
    }
    fn new_fragment(words: usize) -> Self {
        if words <= FRAG_POOL_MAX_WORDS {
            Self::new(words.max(4).next_power_of_two())
        } else {
            Self::new(words)
        }
    }
    #[inline]
    pub fn start(&self) -> *mut u64 {
        self.ptr
    }
    #[inline]
    pub fn end(&self) -> *mut u64 {
        unsafe { self.ptr.add(self.words) }
    }
    #[inline]
    pub fn words(&self) -> usize {
        self.words
    }
    #[inline]
    pub fn contains(&self, addr: usize) -> bool {
        addr >= self.ptr as usize && addr < self.end() as usize
    }
}

impl Drop for Block {
    fn drop(&mut self) {
        let (ptr, words) = (self.ptr, self.words);
        if words <= POOL_MAX_WORDS && (words >= POOL_MIN_WORDS || pool_small_block(words)) {
            let pooled = BLOCK_POOL
                .try_with(|p| {
                    let Ok(mut p) = p.try_borrow_mut() else {
                        return false;
                    };
                    if words >= POOL_MIN_WORDS {
                        p.1.put(words, ptr, POOL_MAX_BLOCKS, POOL_MAX_WORDS);
                    } else {
                        p.0.put(words, ptr, SMALL_POOL_MAX_BLOCKS, SMALL_POOL_MAX_WORDS);
                    }
                    true
                })
                .unwrap_or(false);
            if pooled {
                return;
            }
        }
        unsafe { dealloc(ptr as *mut u8, Layout::array::<u64>(words).expect("layout")) }
    }
}

/// Something terms can be allocated into.
pub trait TermAlloc {
    /// Allocates `words` uninitialised words. Never triggers a GC.
    fn alloc_words(&mut self, words: usize) -> *mut u64;
    /// Registers a freshly built refc-binary / resource object (header address) so its
    /// off-heap reference is released when the object dies.
    fn track_offheap(&mut self, obj: *mut u64);
}

/// Off-heap fragment (MBUF). Holds one or more chunks.
pub struct HeapFrag {
    chunks: FragChunks,
    /// Refc-binary/resource objects living in this fragment that still own a reference.
    pub mso: Vec<*mut u64>,
}

// Messages and small BIF results usually need only one block.
enum FragChunks {
    Empty,
    One((Block, usize)),
    Many(Vec<(Block, usize)>),
}

impl FragChunks {
    fn as_slice(&self) -> &[(Block, usize)] {
        match self {
            Self::Empty => &[],
            Self::One(chunk) => core::slice::from_ref(chunk),
            Self::Many(chunks) => chunks,
        }
    }

    fn last_mut(&mut self) -> Option<&mut (Block, usize)> {
        match self {
            Self::Empty => None,
            Self::One(chunk) => Some(chunk),
            Self::Many(chunks) => chunks.last_mut(),
        }
    }

    fn push(&mut self, chunk: (Block, usize)) {
        if let Self::Many(chunks) = self {
            chunks.push(chunk);
            return;
        }
        if let Self::One(first) = core::mem::replace(self, Self::Empty) {
            *self = Self::Many(vec![first, chunk]);
        } else {
            *self = Self::One(chunk);
        }
    }

    fn append(&mut self, other: Self) {
        match other {
            Self::Empty => {}
            Self::One(chunk) => self.push(chunk),
            Self::Many(mut chunks) => match self {
                Self::Empty => *self = Self::Many(chunks),
                Self::Many(current) => current.append(&mut chunks),
                Self::One(_) => {
                    if let Self::One(first) = core::mem::replace(self, Self::Empty) {
                        chunks.insert(0, first);
                        *self = Self::Many(chunks);
                    }
                }
            },
        }
    }
}

unsafe impl Send for HeapFrag {}

impl Default for HeapFrag {
    fn default() -> Self {
        Self::new()
    }
}

impl HeapFrag {
    pub fn new() -> Self {
        HeapFrag {
            chunks: FragChunks::Empty,
            mso: Vec::new(),
        }
    }
    pub fn with_capacity(words: usize) -> Self {
        let mut f = Self::new();
        if words > 0 {
            f.chunks.push((Block::new_fragment(words), 0));
        }
        f
    }
    /// Total words in use.
    pub fn used_words(&self) -> usize {
        self.chunks.as_slice().iter().map(|(_, u)| *u).sum()
    }
    pub(crate) fn allocated_bytes(&self) -> usize {
        let chunks = self.chunks.as_slice();
        let block_bytes = chunks.iter().map(|(block, _)| block.words() * 8).sum::<usize>();
        let chunk_bytes = match &self.chunks {
            FragChunks::Many(chunks) => chunks.capacity() * core::mem::size_of::<(Block, usize)>(),
            _ => 0,
        };
        block_bytes + chunk_bytes + self.mso.capacity() * core::mem::size_of::<*mut u64>()
    }

    /// Address ranges `[start, start+used)` of all chunks.
    pub fn ranges(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.chunks
            .as_slice()
            .iter()
            .map(|(b, u)| (b.start() as usize, b.start() as usize + u * 8))
    }
    /// `(start, used words)` of every chunk.
    pub fn chunks_info(&self) -> Vec<(*mut u64, usize)> {
        self.chunks.as_slice().iter().map(|(b, u)| (b.start(), *u)).collect()
    }
    pub(crate) fn chunk(&self, index: usize) -> Option<(*mut u64, usize)> {
        self.chunks.as_slice().get(index).map(|(b, u)| (b.start(), *u))
    }
    pub fn contains(&self, addr: usize) -> bool {
        self.ranges().any(|(s, e)| addr >= s && addr < e)
    }
    pub fn is_empty(&self) -> bool {
        self.chunks.as_slice().is_empty()
    }
    /// Releases attached blocks, retaining the chunk list for the next collection.
    /// Their off-heap references have already been transferred to the process.
    pub(crate) fn clear_attached_chunks(&mut self) {
        debug_assert!(self.mso.is_empty());
        if let FragChunks::Many(chunks) = &mut self.chunks {
            chunks.clear();
        } else {
            self.chunks = FragChunks::Empty;
        }
    }
    /// Moves `other`'s chunks and MSO entries into `self`.
    pub fn absorb(&mut self, mut other: HeapFrag) {
        self.chunks.append(core::mem::replace(&mut other.chunks, FragChunks::Empty));
        self.mso.append(&mut other.mso);
    }
    /// Takes the MSO list (ownership of the off-heap references moves to the caller).
    pub fn take_mso(&mut self) -> Vec<*mut u64> {
        std::mem::take(&mut self.mso)
    }
}

impl TermAlloc for HeapFrag {
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        if let Some((b, used)) = self.chunks.last_mut() {
            if *used + words <= b.words() {
                let p = unsafe { b.start().add(*used) };
                *used += words;
                return p;
            }
        }
        let prev = self.chunks.as_slice().last().map(|(b, _)| b.words()).unwrap_or(0);
        let size = words.max(prev * 2).max(64);
        let b = Block::new_fragment(size);
        let p = b.start();
        self.chunks.push((b, words));
        p
    }
    fn track_offheap(&mut self, obj: *mut u64) {
        self.mso.push(obj);
    }
}

impl Drop for HeapFrag {
    fn drop(&mut self) {
        for &obj in &self.mso {
            unsafe { release_offheap_obj(obj) };
        }
    }
}

/// The off-heap header referenced by a refc-binary or resource heap object.
///
/// # Safety
/// `obj` must point at the header word of a live `HDR_REFC_BIN` / `HDR_RESOURCE_BIN` object.
pub unsafe fn offheap_of(obj: *const u64) -> *mut OffHeapHeader {
    let st = header_subtag(*obj);
    if st == abi::HDR_REFC_BIN {
        *obj.add(2) as *mut OffHeapHeader
    } else {
        *obj.add(1) as *mut OffHeapHeader
    }
}

/// Virtual heap words charged by a live refc binary; other off-heap objects are
/// tracked for reference counting without charging the binary heap.
pub(crate) unsafe fn offheap_binary_words(obj: *const u64) -> usize {
    if header_subtag(*obj) == abi::HDR_REFC_BIN {
        Eterm::make_boxed(obj).word(0) as usize / std::mem::size_of::<Eterm>()
    } else {
        0
    }
}

/// Increments an off-heap reference count.
///
/// # Safety
/// `oh` must be a live off-heap object.
pub unsafe fn offheap_incref(oh: *mut OffHeapHeader) {
    (*oh).refc.fetch_add(1, Ordering::Relaxed);
}

/// Decrements an off-heap reference count, destroying the object at zero.
///
/// # Safety
/// `oh` must be a live off-heap object and the caller must own one reference.
pub unsafe fn offheap_decref(oh: *mut OffHeapHeader) {
    if (*oh).refc.fetch_sub(1, Ordering::Release) == 1 {
        std::sync::atomic::fence(Ordering::Acquire);
        ((*oh).destroy)(oh);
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
static LITERALS: AtomicPtr<LiteralArea> = AtomicPtr::new(core::ptr::null_mut());
static LITERAL_WRITER: Mutex<()> = Mutex::new(());

/// Registers a read-only literal area `[start, start+len_bytes)` (compiled constant pool).
pub fn register_literal_area(start: usize, len_bytes: usize) {
    let Some(end) = start.checked_add(len_bytes).filter(|&end| end > start) else {
        return;
    };
    let _writer = LITERAL_WRITER.lock().unwrap_or_else(|e| e.into_inner());
    let next = unsafe { LITERALS.load(Ordering::Relaxed).as_ref() };
    let area = Box::new(LiteralArea { start, end, next });
    LITERALS.store(Box::into_raw(area), Ordering::Release);
}

#[inline]
pub fn is_literal(addr: usize) -> bool {
    // An acquire load sees the fully initialized immutable chain.
    let mut area = unsafe { LITERALS.load(Ordering::Acquire).as_ref() };
    while let Some(range) = area {
        if addr >= range.start && addr < range.end {
            return true;
        }
        area = range.next;
    }
    false
}

#[cfg(test)]
mod literal_tests {
    use super::*;

    #[test]
    fn literal_ranges_keep_gaps_and_publish_concurrent_registrations() {
        const FIRST: usize = 0x1000;
        const SECOND: usize = 0x2000;
        std::thread::scope(|threads| {
            threads.spawn(|| {
                register_literal_area(FIRST, 0x100);
                register_literal_area(FIRST + 0x20, 0x20);
            });
            threads.spawn(|| register_literal_area(SECOND, 0x100));
        });
        assert!(is_literal(FIRST));
        assert!(is_literal(FIRST + 0xff));
        assert!(!is_literal(FIRST + 0x100));
        assert!(!is_literal(SECOND - 1));
        assert!(is_literal(SECOND));
        assert!(is_literal(SECOND + 0xff));
        assert!(!is_literal(SECOND + 0x100));
    }
}

// ------------------------------------------------------------------------------------------
// Construction helpers
// ------------------------------------------------------------------------------------------

pub fn make_tuple<A: TermAlloc + ?Sized>(a: &mut A, elems: &[Eterm]) -> Eterm {
    let p = a.alloc_words(1 + elems.len());
    unsafe {
        *p = header(abi::HDR_TUPLE, elems.len());
        for (i, e) in elems.iter().enumerate() {
            *p.add(1 + i) = e.0;
        }
    }
    Eterm::make_boxed(p)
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
        *p = header(
            if neg {
                abi::HDR_BIGNUM_NEG
            } else {
                abi::HDR_BIGNUM_POS
            },
            n,
        );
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
    let p = a.alloc_words(2 + free.len());
    unsafe {
        *p = header(abi::HDR_FUN, 1 + free.len());
        *p.add(1) = entry as u64;
        for (i, v) in free.iter().enumerate() {
            *p.add(2 + i) = v.0;
        }
    }
    Eterm::make_boxed(p)
}

/// Builds a binary: heap binary when `<= 64` bytes, otherwise a refc binary.
pub fn make_binary<A: TermAlloc + ?Sized>(a: &mut A, bytes: &[u8]) -> Eterm {
    if bytes.len() <= term::HEAP_BIN_LIMIT {
        let words = bytes.len().div_ceil(8);
        let p = a.alloc_words(2 + words);
        unsafe {
            *p = header(abi::HDR_HEAP_BIN, 1 + words);
            *p.add(1) = 8 * bytes.len() as u64;
            if words > 0 {
                *p.add(1 + words) = 0;
            }
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), p.add(HEAP_BIN_DATA) as *mut u8, bytes.len());
        }
        Eterm::make_boxed(p)
    } else {
        make_refc_binary(a, RcBinary::from_vec(bytes.to_vec()), bytes.len())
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
    let elems: Vec<Eterm> = bytes.iter().map(|&c| Eterm::small(c as i64)).collect();
    make_list(a, &elems)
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

/// Number of words `copy_term` will allocate for `t` (no sharing preservation).
pub fn size_of_term(t: Eterm) -> usize {
    let mut total = 0;
    let mut stack = term::InlineStack::new();
    let mut siblings: &[u64] = &[];
    let mut cur = t;
    loop {
        if needs_copy(cur) {
            if cur.is_cons() {
                total += 2;
                let head = cur.head();
                let tail = cur.tail();
                if needs_copy(head) {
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
    let st = header_subtag(*dest);
    if st == abi::HDR_REFC_BIN || st == abi::HDR_RESOURCE_BIN {
        offheap_incref(offheap_of(dest));
        a.track_offheap(dest);
    }
}

/// Copies one object shallowly into `a` (children still point at the source).
pub(crate) fn copy_shallow<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A) -> Eterm {
    if !needs_copy(t) {
        return t;
    }
    unsafe {
        if t.is_cons() {
            let p = a.alloc_words(2);
            *p = *t.cons_ptr();
            *p.add(1) = *t.cons_ptr().add(1);
            return Eterm::make_cons(p);
        }
        let src = t.boxed_ptr();
        let n = 1 + header_arity(*src);
        let p = a.alloc_words(n);
        std::ptr::copy_nonoverlapping(src, p, n);
        retain_copied_offheap(a, p);
        Eterm::make_boxed(p)
    }
}

/// Cheney-scans `[from, to)` (freshly copied words) fixing children via `fix`.
///
/// # Safety
/// The range must contain well-formed copied objects.
pub(crate) unsafe fn scan_range(from: *mut u64, to: *mut u64, fix: &mut dyn FnMut(&mut u64)) {
    let mut p = from;
    while p < to {
        let w = *p;
        if is_header_word(w) {
            for i in boxed_child_words(w) {
                fix(&mut *p.add(1 + i));
            }
            p = p.add(1 + header_arity(w));
        } else {
            fix(&mut *p);
            p = p.add(1);
        }
    }
}

/// Deep-copies `t` into a single pre-sized fragment.
pub fn copy_to_frag(t: Eterm) -> (Eterm, HeapFrag) {
    let size = size_of_term(t);
    if size == 0 {
        return (t, HeapFrag::new());
    }
    let mut frag = HeapFrag::with_capacity(size);
    let root = copy_sized_term(t, &mut frag, size);
    debug_assert_eq!(frag.used_words(), size);
    (root, frag)
}

/// Deep-copies `t` into `a`. The allocator must hand out one contiguous region for the
/// whole copy (pre-size it with [`size_of_term`]), which both fragments and process heaps do
/// once capacity is reserved.
pub fn copy_term<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A) -> Eterm {
    if !needs_copy(t) {
        return t;
    }
    copy_sized_term(t, a, size_of_term(t))
}

/// Copies a term using the exact word count returned by `size_of_term`.
pub(crate) fn copy_sized_term<A: TermAlloc + ?Sized>(t: Eterm, a: &mut A, size: usize) -> Eterm {
    if size == 0 {
        return t;
    }
    // Reserve the region up front, then hand out slices of it from a bump allocator.
    let base = a.alloc_words(size);
    let mut bump = Bump {
        cur: base,
        end: unsafe { base.add(size) },
        alloc: a,
    };
    let root = copy_shallow(t, &mut bump);
    unsafe {
        let mut scan = base;
        while scan < bump.cur {
            let upto = bump.cur;
            scan_range(scan, upto, &mut |w: &mut u64| {
                *w = copy_shallow(Eterm(*w), &mut bump).0;
            });
            scan = upto;
        }
    }
    debug_assert_eq!(bump.cur, bump.end);
    root
}

struct Bump<'a, A: ?Sized> {
    cur: *mut u64,
    end: *mut u64,
    alloc: &'a mut A,
}
impl<A: TermAlloc + ?Sized> TermAlloc for Bump<'_, A> {
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        let p = self.cur;
        self.cur = unsafe { self.cur.add(words) };
        assert!(self.cur <= self.end, "copy_term size mismatch");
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
    /// Deep-copies `t`.
    pub fn copy_of(t: Eterm) -> Self {
        let (term, frag) = copy_to_frag(t);
        OwnedTerm { term, frag }
    }
    /// Builds a term in a fresh fragment.
    pub fn build(f: impl FnOnce(&mut HeapFrag) -> Eterm) -> Self {
        let mut frag = HeapFrag::new();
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
    use super::*;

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
        assert_eq!(frag.mso.len(), 1);
        assert_ne!(c.0, l.0);
        assert_eq!(format!("{c}"), "[{1,1.5,<<7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7>>},<<\"hi\">>,3]");
        let rc = unsafe { offheap_of(bin.boxed_ptr()) };
        assert_eq!(unsafe { (*rc).refc.load(Ordering::Relaxed) }, 2);
        drop(frag);
        assert_eq!(unsafe { (*rc).refc.load(Ordering::Relaxed) }, 1);
    }
}
