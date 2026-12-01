//! Boxed-term layout, off-heap binaries, arena heaps, term order, hashing and
//! deep copy — shared by `nif`, `ets` and `dist`.
//!
//! Immediates follow the frozen `beamc_core::abi` encoding exactly. Boxed
//! layouts below use the frozen header sub-tags; the word layout behind each
//! header is the provisional contract that Track 4's GC must scan:
//!
//! | subtag            | words after header                                         |
//! |-------------------|------------------------------------------------------------|
//! | `HDR_TUPLE`       | `e1..eN` (arity = N)                                        |
//! | `HDR_FLOAT`       | IEEE-754 bits (arity = 1)                                   |
//! | `HDR_BIGNUM_*`    | little-endian `u64` limbs, normalized (arity = limbs)       |
//! | `HDR_HEAP_BIN`    | `byte_size`, data words (arity = 1 + words)                 |
//! | `HDR_REFC_BIN`    | `byte_size`, `*BinBlob`, `data_ptr` (arity = 3, off-heap)   |
//! | `HDR_SUB_BIN`     | `bit_size`, `data_ptr`, `orig_bin_term` (arity = 3)         |
//! | `HDR_MAP`         | `n`, `k1..kN` (exact-order sorted), `v1..vN` (arity = 1+2N) |
//! | `HDR_RESOURCE_BIN`| `*ResourceHdr` (arity = 1, off-heap)                        |
//! | `HDR_REF`         | one `u32` id word per slot (arity = 1..=5)                  |
//! | `HDR_EXT_REF`     | `node_atom`, `creation`, id words (arity = 2 + n)           |
//! | `HDR_EXT_PID`     | `node_atom`, `id`, `serial`, `creation` (arity = 4)          |
//! | `HDR_EXT_PORT`    | `node_atom`, `id`, `creation` (arity = 3)                   |
//! | `HDR_EXPORT`      | `module`, `function`, `arity_small` (arity = 3)             |
//! | `HDR_FUN`         | `arity`, `uniq_hi`, `uniq_lo`, `index`, `module`, `old_index`, `old_uniq`, `pid`, free vars |
//!
//! Cons cells are two words `[head, tail]`, tagged `ptr | 1`.

use super::atom;
use super::resource::{self, ResourceHdr};
use super::sys;
use beamc_core::abi;
use core::cmp::Ordering;
use core::sync::atomic::{AtomicUsize, Ordering as AO};

/// A raw tagged term word.
pub type Term = u64;

pub const NIL: Term = abi::TERM_NIL;
pub const NON_VALUE: Term = abi::TERM_THE_NON_VALUE;
pub const MAX_SMALL: i64 = (1i64 << 59) - 1;
pub const MIN_SMALL: i64 = -(1i64 << 59);
/// Binaries up to this size are stored inline on the heap.
pub const HEAP_BIN_LIMIT: usize = 64;

// ---------------------------------------------------------------------------
// Tag helpers
// ---------------------------------------------------------------------------

#[inline]
pub const fn atom_term(id: u32) -> Term {
    abi::encode_atom(id)
}
#[inline]
pub const fn true_term() -> Term {
    atom_term(abi::ATOM_TRUE)
}
#[inline]
pub const fn false_term() -> Term {
    atom_term(abi::ATOM_FALSE)
}
#[inline]
pub const fn bool_term(b: bool) -> Term {
    if b {
        true_term()
    } else {
        false_term()
    }
}
#[inline]
pub const fn small(v: i64) -> Term {
    ((v as u64) << abi::SMALL_SHIFT) | abi::TAG_SMALL
}
#[inline]
pub const fn is_small(t: Term) -> bool {
    t & abi::TAG_SMALL_MASK == abi::TAG_SMALL
}
#[inline]
pub const fn small_value(t: Term) -> i64 {
    (t as i64) >> abi::SMALL_SHIFT
}
#[inline]
pub const fn is_atom(t: Term) -> bool {
    t & abi::TAG_IMMED2_MASK == abi::TAG_ATOM
}
#[inline]
pub const fn atom_id(t: Term) -> u32 {
    (t >> abi::IMMED2_SHIFT) as u32
}
#[inline]
pub const fn is_local_pid(t: Term) -> bool {
    t & abi::TAG_IMMED2_MASK == abi::TAG_PID
}
#[inline]
pub const fn local_pid(id: u64) -> Term {
    (id << abi::IMMED2_SHIFT) | abi::TAG_PID
}
#[inline]
pub const fn is_local_port(t: Term) -> bool {
    t & abi::TAG_IMMED2_MASK == abi::TAG_PORT
}
#[inline]
pub const fn local_port(id: u64) -> Term {
    (id << abi::IMMED2_SHIFT) | abi::TAG_PORT
}
#[inline]
pub const fn immed_payload(t: Term) -> u64 {
    t >> abi::IMMED2_SHIFT
}
#[inline]
pub const fn is_list(t: Term) -> bool {
    t & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_LIST
}
#[inline]
pub const fn is_boxed(t: Term) -> bool {
    t & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_BOXED
}
#[inline]
pub fn boxed_ptr(t: Term) -> *mut u64 {
    (t - abi::TAG_PRIMARY_BOXED) as *mut u64
}
#[inline]
pub fn list_ptr(t: Term) -> *mut u64 {
    (t - abi::TAG_PRIMARY_LIST) as *mut u64
}
#[inline]
fn make_boxed(p: *mut u64) -> Term {
    p as u64 | abi::TAG_PRIMARY_BOXED
}
#[inline]
fn make_list(p: *mut u64) -> Term {
    p as u64 | abi::TAG_PRIMARY_LIST
}
#[inline]
const fn hdr_subtag(h: u64) -> u64 {
    h & abi::HDR_SUBTAG_MASK
}
#[inline]
const fn hdr_arity(h: u64) -> usize {
    (h >> abi::HDR_ARITY_SHIFT) as usize
}
/// Reads word `i` of a boxed term (0 = header).
///
/// Callers must pass live terms produced by this runtime.
#[inline]
pub fn boxed_word(t: Term, i: usize) -> u64 {
    // SAFETY: valid boxed terms point at `1 + arity` initialized words.
    unsafe { *boxed_ptr(t).add(i) }
}
#[inline]
fn boxed_slice<'a>(t: Term, from: usize, len: usize) -> &'a [u64] {
    // SAFETY: valid boxed terms point at `1 + arity` initialized words.
    unsafe { core::slice::from_raw_parts(boxed_ptr(t).add(from), len) }
}
#[inline]
pub fn cons_parts(t: Term) -> (Term, Term) {
    // SAFETY: valid list terms point at two initialized words.
    unsafe {
        let p = list_ptr(t);
        (*p, *p.add(1))
    }
}

// ---------------------------------------------------------------------------
// Off-heap binaries
// ---------------------------------------------------------------------------

/// Who owns a [`BinBlob`]'s bytes.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlobOwner {
    /// `malloc`'d by the runtime.
    Malloc,
    /// Bytes belong to a resource object (`enif_make_resource_binary`); the blob keeps it alive.
    Resource(*mut ResourceHdr),
    /// Static/externally owned bytes (never freed).
    Static,
}

/// Reference-counted off-heap binary (OTP "ProcBin" target).
#[repr(C)]
pub struct BinBlob {
    refc: AtomicUsize,
    pub size: usize,
    pub cap: usize,
    pub data: *mut u8,
    pub owner: BlobOwner,
}

impl BinBlob {
    /// Allocates a blob with refcount 1 and `size` uninitialized bytes.
    pub fn alloc(size: usize) -> Option<*mut BinBlob> {
        // SAFETY: plain malloc; size 0 is bumped to 1 to get a unique pointer.
        let data = unsafe { sys::malloc(size.max(1)) } as *mut u8;
        if data.is_null() {
            return None;
        }
        Some(Box::into_raw(Box::new(BinBlob {
            refc: AtomicUsize::new(1),
            size,
            cap: size.max(1),
            data,
            owner: BlobOwner::Malloc,
        })))
    }

    /// Copies `bytes` into a new blob (`None` when out of memory).
    pub fn try_from_slice(bytes: &[u8]) -> Option<*mut BinBlob> {
        let b = Self::alloc(bytes.len())?;
        // SAFETY: freshly allocated with `bytes.len()` capacity.
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), (*b).data, bytes.len()) };
        Some(b)
    }

    /// Copies `bytes` into a new blob (aborts on OOM; not for FFI entry points).
    pub fn from_slice(bytes: &[u8]) -> *mut BinBlob {
        Self::try_from_slice(bytes).expect("out of memory")
    }

    /// A blob over bytes owned by a resource object (keeps the resource alive).
    ///
    /// # Safety
    /// `res` must be a live resource and `data..data+size` must stay valid while it lives.
    pub unsafe fn for_resource(
        res: *mut ResourceHdr,
        data: *const u8,
        size: usize,
    ) -> *mut BinBlob {
        resource::keep(res);
        Box::into_raw(Box::new(BinBlob {
            refc: AtomicUsize::new(1),
            size,
            cap: size,
            data: data as *mut u8,
            owner: BlobOwner::Resource(res),
        }))
    }

    /// Grows/shrinks an unshared malloc'd blob in place.
    ///
    /// # Safety
    /// `b` must be a live blob with refcount 1 and `Malloc` ownership.
    pub unsafe fn realloc(b: *mut BinBlob, size: usize) -> bool {
        let blob = &mut *b;
        if blob.owner != BlobOwner::Malloc {
            return false;
        }
        if size > blob.cap {
            let p = sys::realloc(blob.data.cast(), size) as *mut u8;
            if p.is_null() {
                return false;
            }
            blob.data = p;
            blob.cap = size;
        }
        blob.size = size;
        true
    }

    /// # Safety
    /// `b` must be a live blob.
    pub unsafe fn inc(b: *mut BinBlob) {
        (*b).refc.fetch_add(1, AO::Relaxed);
    }

    /// # Safety
    /// `b` must be a live blob; it is freed when the count reaches zero.
    pub unsafe fn dec(b: *mut BinBlob) {
        if (*b).refc.fetch_sub(1, AO::Release) == 1 {
            core::sync::atomic::fence(AO::Acquire);
            let blob = Box::from_raw(b);
            match blob.owner {
                BlobOwner::Malloc => sys::free(blob.data.cast()),
                BlobOwner::Resource(r) => resource::release(r),
                BlobOwner::Static => {}
            }
        }
    }

    /// # Safety
    /// `b` must be a live blob.
    pub unsafe fn refcount(b: *const BinBlob) -> usize {
        (*b).refc.load(AO::Acquire)
    }
}

/// An off-heap reference owned by a [`Heap`]; released when the heap is cleared/dropped.
#[derive(Debug, Clone, Copy)]
pub enum OffHeap {
    Bin(*mut BinBlob),
    Res(*mut ResourceHdr),
}

impl OffHeap {
    fn release(self) {
        // SAFETY: each entry owns exactly one reference.
        unsafe {
            match self {
                OffHeap::Bin(b) => BinBlob::dec(b),
                OffHeap::Res(r) => resource::release(r),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Arena heap
// ---------------------------------------------------------------------------

const CHUNK_WORDS: usize = 1024;

/// Bump-allocated term heap with stable addresses (chunks never move) plus an
/// off-heap ("MSO") list of binary/resource references it owns.
pub struct Heap {
    chunks: Vec<Box<[u64]>>,
    top: usize,
    offheap: Vec<OffHeap>,
}

// SAFETY: a heap exclusively owns its chunks; off-heap objects are refcounted atomically.
unsafe impl Send for Heap {}

impl Default for Heap {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Heap {
    fn drop(&mut self) {
        for o in self.offheap.drain(..) {
            o.release();
        }
    }
}

impl Heap {
    pub const fn new() -> Self {
        Heap {
            chunks: Vec::new(),
            top: 0,
            offheap: Vec::new(),
        }
    }

    /// A heap with exactly `words` of capacity in a single chunk.
    pub fn with_capacity(words: usize) -> Self {
        let mut h = Heap::new();
        if words > 0 {
            h.chunks.push(vec![0u64; words].into_boxed_slice());
        }
        h
    }

    /// Allocates `words` contiguous words.
    pub fn alloc(&mut self, words: usize) -> *mut u64 {
        let words = words.max(1);
        let fits = self
            .chunks
            .last()
            .is_some_and(|c| c.len() - self.top >= words);
        if !fits {
            let size = words.max(CHUNK_WORDS);
            self.chunks.push(vec![0u64; size].into_boxed_slice());
            self.top = 0;
        }
        let chunk = self.chunks.last_mut().expect("chunk");
        // SAFETY: `top + words <= chunk.len()`.
        let p = unsafe { chunk.as_mut_ptr().add(self.top) };
        self.top += words;
        p
    }

    /// Releases all terms and off-heap references (keeps one chunk for reuse).
    pub fn clear(&mut self) {
        for o in self.offheap.drain(..) {
            o.release();
        }
        if self.chunks.len() > 1 {
            let keep = self.chunks.swap_remove(0);
            self.chunks.clear();
            if keep.len() == CHUNK_WORDS {
                self.chunks.push(keep);
            }
        }
        self.top = 0;
    }

    /// Takes ownership of one off-heap reference.
    pub fn adopt(&mut self, o: OffHeap) {
        self.offheap.push(o);
    }

    /// Moves everything from `other` into `self` (terms of `other` stay valid).
    pub fn absorb(&mut self, mut other: Heap) {
        let mut chunks = core::mem::take(&mut other.chunks);
        let mut offheap = core::mem::take(&mut other.offheap);
        match self.chunks.pop() {
            Some(last) => {
                // Keep our partially-filled chunk last so `top` stays meaningful.
                self.chunks.append(&mut chunks);
                self.chunks.push(last);
            }
            None => {
                self.chunks = chunks;
                self.top = self.chunks.last().map_or(0, |c| c.len());
            }
        }
        self.offheap.append(&mut offheap);
    }

    /// Total words reserved by this heap.
    pub fn capacity_words(&self) -> usize {
        self.chunks.iter().map(|c| c.len()).sum()
    }

    // ----- constructors ----------------------------------------------------

    pub fn tuple(&mut self, elems: &[Term]) -> Term {
        let p = self.alloc(1 + elems.len());
        // SAFETY: allocated 1 + n words.
        unsafe {
            *p = abi::make_header(abi::HDR_TUPLE, elems.len() as u64);
            core::ptr::copy_nonoverlapping(elems.as_ptr(), p.add(1), elems.len());
        }
        make_boxed(p)
    }

    pub fn cons(&mut self, head: Term, tail: Term) -> Term {
        let p = self.alloc(2);
        // SAFETY: allocated 2 words.
        unsafe {
            *p = head;
            *p.add(1) = tail;
        }
        make_list(p)
    }

    pub fn list_with_tail(&mut self, elems: &[Term], tail: Term) -> Term {
        let mut acc = tail;
        for &e in elems.iter().rev() {
            acc = self.cons(e, acc);
        }
        acc
    }

    pub fn list(&mut self, elems: &[Term]) -> Term {
        self.list_with_tail(elems, NIL)
    }

    /// A list of byte values (Erlang "string").
    pub fn string(&mut self, bytes: &[u8]) -> Term {
        let mut acc = NIL;
        for &b in bytes.iter().rev() {
            acc = self.cons(small(b as i64), acc);
        }
        acc
    }

    /// A list of Unicode code points.
    pub fn unicode_string(&mut self, s: &str) -> Term {
        let cps: Vec<Term> = s.chars().map(|c| small(c as i64)).collect();
        self.list(&cps)
    }

    pub fn float(&mut self, f: f64) -> Term {
        let p = self.alloc(2);
        // SAFETY: allocated 2 words.
        unsafe {
            *p = abi::make_header(abi::HDR_FLOAT, 1);
            *p.add(1) = f.to_bits();
        }
        make_boxed(p)
    }

    pub fn int(&mut self, v: i64) -> Term {
        if (MIN_SMALL..=MAX_SMALL).contains(&v) {
            small(v)
        } else {
            self.big_from_mag(v < 0, &[v.unsigned_abs()])
        }
    }

    pub fn uint(&mut self, v: u64) -> Term {
        if v <= MAX_SMALL as u64 {
            small(v as i64)
        } else {
            self.big_from_mag(false, &[v])
        }
    }

    pub fn int128(&mut self, v: i128) -> Term {
        if (MIN_SMALL as i128..=MAX_SMALL as i128).contains(&v) {
            return small(v as i64);
        }
        let m = v.unsigned_abs();
        self.big_from_mag(v < 0, &[m as u64, (m >> 64) as u64])
    }

    /// An integer from sign + little-endian magnitude limbs (normalized to a small when it fits).
    pub fn big_from_mag(&mut self, neg: bool, limbs: &[u64]) -> Term {
        let mut n = limbs.len();
        while n > 0 && limbs[n - 1] == 0 {
            n -= 1;
        }
        let limbs = &limbs[..n];
        if n == 0 {
            return small(0);
        }
        if n == 1 {
            let m = limbs[0];
            if !neg && m <= MAX_SMALL as u64 {
                return small(m as i64);
            }
            if neg && m <= (1u64 << 59) {
                return small((m as i64).wrapping_neg());
            }
        }
        let p = self.alloc(1 + n);
        let sub = if neg {
            abi::HDR_BIGNUM_NEG
        } else {
            abi::HDR_BIGNUM_POS
        };
        // SAFETY: allocated 1 + n words.
        unsafe {
            *p = abi::make_header(sub, n as u64);
            core::ptr::copy_nonoverlapping(limbs.as_ptr(), p.add(1), n);
        }
        make_boxed(p)
    }

    /// Copies `bytes` into a new binary (heap binary when small, refc otherwise).
    pub fn binary(&mut self, bytes: &[u8]) -> Term {
        self.try_binary(bytes).expect("out of memory")
    }

    /// Fallible [`Heap::binary`] for `enif_*` entry points (never panics on OOM).
    pub fn try_binary(&mut self, bytes: &[u8]) -> Option<Term> {
        let (t, data) = self.try_new_binary(bytes.len())?;
        // SAFETY: `data` has room for `bytes.len()` bytes.
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), data, bytes.len()) };
        Some(t)
    }

    /// Allocates an uninitialized binary of `size` bytes; returns the term and its data pointer.
    pub fn new_binary(&mut self, size: usize) -> (Term, *mut u8) {
        self.try_new_binary(size).expect("out of memory")
    }

    /// Fallible [`Heap::new_binary`]: `None` when the off-heap allocation fails.
    pub fn try_new_binary(&mut self, size: usize) -> Option<(Term, *mut u8)> {
        if size <= HEAP_BIN_LIMIT {
            let words = size.div_ceil(8);
            let p = self.alloc(2 + words);
            // SAFETY: allocated 2 + words words.
            unsafe {
                *p = abi::make_header(abi::HDR_HEAP_BIN, 1 + words as u64);
                *p.add(1) = size as u64;
                Some((make_boxed(p), p.add(2) as *mut u8))
            }
        } else {
            let blob = BinBlob::alloc(size)?;
            // SAFETY: fresh blob.
            let data = unsafe { (*blob).data };
            Some((self.refc_binary_owned(blob, data, size), data))
        }
    }

    /// Wraps a blob reference this heap now owns (no refcount increment).
    pub fn refc_binary_owned(&mut self, blob: *mut BinBlob, data: *const u8, size: usize) -> Term {
        self.adopt(OffHeap::Bin(blob));
        let p = self.alloc(4);
        // SAFETY: allocated 4 words.
        unsafe {
            *p = abi::make_header(abi::HDR_REFC_BIN, 3);
            *p.add(1) = size as u64;
            *p.add(2) = blob as u64;
            *p.add(3) = data as u64;
        }
        make_boxed(p)
    }

    /// A refc binary sharing `blob` (refcount incremented).
    ///
    /// # Safety
    /// `blob` must be live and `data..data+size` must lie inside it.
    pub unsafe fn refc_binary_shared(
        &mut self,
        blob: *mut BinBlob,
        data: *const u8,
        size: usize,
    ) -> Term {
        BinBlob::inc(blob);
        self.refc_binary_owned(blob, data, size)
    }

    /// A bitstring view of `bit_size` bits starting at `data` inside binary `orig`.
    pub fn sub_binary(&mut self, orig: Term, data: *const u8, bit_size: usize) -> Term {
        let p = self.alloc(4);
        // SAFETY: allocated 4 words.
        unsafe {
            *p = abi::make_header(abi::HDR_SUB_BIN, 3);
            *p.add(1) = bit_size as u64;
            *p.add(2) = data as u64;
            *p.add(3) = orig;
        }
        make_boxed(p)
    }

    /// A bitstring with `bits` total bits (`bytes.len() == ceil(bits/8)`).
    pub fn bitstring(&mut self, bytes: &[u8], bits: usize) -> Term {
        let bin = self.binary(bytes);
        if bits == bytes.len() * 8 {
            return bin;
        }
        let (ptr, _) = binary_data(bin).expect("binary");
        self.sub_binary(bin, ptr, bits)
    }

    /// Slices `bin` (a byte-aligned binary term) to `[pos, pos+len)`.
    pub fn slice_binary(&mut self, bin: Term, pos: usize, len: usize) -> Option<Term> {
        let (ptr, bits) = binary_data(bin)?;
        if bits % 8 != 0 || pos.checked_add(len)? > bits / 8 {
            return None;
        }
        // SAFETY: bounds checked above.
        let start = unsafe { ptr.add(pos) };
        if let View::Binary {
            blob: Some(blob), ..
        } = view(bin)
        {
            // SAFETY: `bin` is a live refc binary and the slice is in bounds.
            return Some(unsafe { self.refc_binary_shared(blob, start, len) });
        }
        Some(self.sub_binary(bin, start, len * 8))
    }

    /// A resource term (takes its own reference).
    ///
    /// # Safety
    /// `res` must be a live resource.
    pub unsafe fn resource(&mut self, res: *mut ResourceHdr) -> Term {
        resource::keep(res);
        self.adopt(OffHeap::Res(res));
        let p = self.alloc(2);
        // SAFETY: allocated 2 words.
        unsafe {
            *p = abi::make_header(abi::HDR_RESOURCE_BIN, 1);
            *p.add(1) = res as u64;
        }
        make_boxed(p)
    }

    pub fn local_ref(&mut self, words: &[u32]) -> Term {
        let n = words.len().clamp(1, 5);
        let p = self.alloc(1 + n);
        // SAFETY: allocated 1 + n words.
        unsafe {
            *p = abi::make_header(abi::HDR_REF, n as u64);
            for i in 0..n {
                *p.add(1 + i) = *words.get(i).unwrap_or(&0) as u64;
            }
        }
        make_boxed(p)
    }

    pub fn ext_ref(&mut self, node: Term, creation: u32, words: &[u32]) -> Term {
        let n = words.len().clamp(1, 5);
        let p = self.alloc(3 + n);
        // SAFETY: allocated 3 + n words.
        unsafe {
            *p = abi::make_header(abi::HDR_EXT_REF, 2 + n as u64);
            *p.add(1) = node;
            *p.add(2) = creation as u64;
            for i in 0..n {
                *p.add(3 + i) = *words.get(i).unwrap_or(&0) as u64;
            }
        }
        make_boxed(p)
    }

    pub fn ext_pid(&mut self, node: Term, id: u32, serial: u32, creation: u32) -> Term {
        self.boxed(
            abi::HDR_EXT_PID,
            &[node, id as u64, serial as u64, creation as u64],
        )
    }

    pub fn ext_port(&mut self, node: Term, id: u64, creation: u32) -> Term {
        self.boxed(abi::HDR_EXT_PORT, &[node, id, creation as u64])
    }

    pub fn export(&mut self, module: Term, function: Term, arity: u8) -> Term {
        self.boxed(abi::HDR_EXPORT, &[module, function, small(arity as i64)])
    }

    #[allow(clippy::too_many_arguments)]
    pub fn fun(
        &mut self,
        arity: u8,
        uniq: [u8; 16],
        index: u32,
        module: Term,
        old_index: Term,
        old_uniq: Term,
        pid: Term,
        free: &[Term],
    ) -> Term {
        let mut w = vec![
            arity as u64,
            u64::from_be_bytes(uniq[..8].try_into().expect("8")),
            u64::from_be_bytes(uniq[8..].try_into().expect("8")),
            index as u64,
            module,
            old_index,
            old_uniq,
            pid,
        ];
        w.extend_from_slice(free);
        self.boxed(abi::HDR_FUN, &w)
    }

    fn boxed(&mut self, subtag: u64, words: &[u64]) -> Term {
        let p = self.alloc(1 + words.len());
        // SAFETY: allocated 1 + n words.
        unsafe {
            *p = abi::make_header(subtag, words.len() as u64);
            core::ptr::copy_nonoverlapping(words.as_ptr(), p.add(1), words.len());
        }
        make_boxed(p)
    }

    /// Builds a map from `(key, value)` pairs; later duplicates win unless `reject_dups`.
    pub fn map(&mut self, pairs: &[(Term, Term)], reject_dups: bool) -> Option<Term> {
        let mut v: Vec<(Term, Term)> = pairs.to_vec();
        v.sort_by(|a, b| compare_exact(a.0, b.0));
        let mut out: Vec<(Term, Term)> = Vec::with_capacity(v.len());
        for (k, val) in v {
            if let Some(last) = out.last_mut() {
                if compare_exact(last.0, k) == Ordering::Equal {
                    if reject_dups {
                        return None;
                    }
                    last.1 = val;
                    continue;
                }
            }
            out.push((k, val));
        }
        Some(self.map_sorted(&out))
    }

    /// Builds a map from already-sorted, de-duplicated pairs.
    pub fn map_sorted(&mut self, pairs: &[(Term, Term)]) -> Term {
        let n = pairs.len();
        let p = self.alloc(2 + 2 * n);
        // SAFETY: allocated 2 + 2n words.
        unsafe {
            *p = abi::make_header(abi::HDR_MAP, 1 + 2 * n as u64);
            *p.add(1) = n as u64;
            for (i, &(k, v)) in pairs.iter().enumerate() {
                *p.add(2 + i) = k;
                *p.add(2 + n + i) = v;
            }
        }
        make_boxed(p)
    }

    /// `maps:put/3`.
    pub fn map_put(&mut self, map: Term, key: Term, val: Term) -> Option<Term> {
        let (ks, vs) = map_parts(map)?;
        let mut pairs: Vec<(Term, Term)> = ks.iter().copied().zip(vs.iter().copied()).collect();
        match ks.binary_search_by(|k| compare_exact(*k, key)) {
            Ok(i) => pairs[i].1 = val,
            Err(i) => pairs.insert(i, (key, val)),
        }
        Some(self.map_sorted(&pairs))
    }

    /// `maps:remove/2`.
    pub fn map_remove(&mut self, map: Term, key: Term) -> Option<Term> {
        let (ks, vs) = map_parts(map)?;
        let mut pairs: Vec<(Term, Term)> = ks.iter().copied().zip(vs.iter().copied()).collect();
        if let Ok(i) = ks.binary_search_by(|k| compare_exact(*k, key)) {
            pairs.remove(i);
        }
        Some(self.map_sorted(&pairs))
    }
}

/// Builds an atom term from text (interning it).
pub fn mk_atom(name: &str) -> Term {
    atom_term(atom::atom(name))
}

// ---------------------------------------------------------------------------
// Views
// ---------------------------------------------------------------------------

/// Decoded shape of a term. Slices borrow the term's heap.
#[derive(Debug, Clone, Copy)]
pub enum View<'a> {
    Small(i64),
    Atom(u32),
    Nil,
    LocalPid(u64),
    LocalPort(u64),
    Cons(Term, Term),
    Tuple(&'a [Term]),
    Float(f64),
    Big {
        neg: bool,
        limbs: &'a [u64],
    },
    Binary {
        data: *const u8,
        bits: usize,
        blob: Option<*mut BinBlob>,
    },
    Map {
        keys: &'a [Term],
        vals: &'a [Term],
    },
    LocalRef(&'a [u64]),
    ExtRef {
        node: Term,
        creation: u32,
        words: &'a [u64],
    },
    ExtPid {
        node: Term,
        id: u32,
        serial: u32,
        creation: u32,
    },
    ExtPort {
        node: Term,
        id: u64,
        creation: u32,
    },
    Export {
        module: Term,
        function: Term,
        arity: u8,
    },
    Fun {
        words: &'a [u64],
    },
    Resource(*mut ResourceHdr),
    NonValue,
    Unknown(u64),
}

/// Classifies a term. `t` must be a live term produced by this runtime.
pub fn view<'a>(t: Term) -> View<'a> {
    if is_small(t) {
        return View::Small(small_value(t));
    }
    match t & abi::TAG_PRIMARY_MASK {
        abi::TAG_PRIMARY_LIST => {
            let (h, tl) = cons_parts(t);
            View::Cons(h, tl)
        }
        abi::TAG_PRIMARY_BOXED => {
            let h = boxed_word(t, 0);
            let n = hdr_arity(h);
            match hdr_subtag(h) {
                abi::HDR_TUPLE => View::Tuple(boxed_slice(t, 1, n)),
                abi::HDR_FLOAT => View::Float(f64::from_bits(boxed_word(t, 1))),
                abi::HDR_BIGNUM_POS => View::Big {
                    neg: false,
                    limbs: boxed_slice(t, 1, n),
                },
                abi::HDR_BIGNUM_NEG => View::Big {
                    neg: true,
                    limbs: boxed_slice(t, 1, n),
                },
                abi::HDR_HEAP_BIN => View::Binary {
                    // SAFETY: heap binary data follows the size word.
                    data: unsafe { boxed_ptr(t).add(2) } as *const u8,
                    bits: boxed_word(t, 1) as usize * 8,
                    blob: None,
                },
                abi::HDR_REFC_BIN => View::Binary {
                    data: boxed_word(t, 3) as *const u8,
                    bits: boxed_word(t, 1) as usize * 8,
                    blob: Some(boxed_word(t, 2) as *mut BinBlob),
                },
                abi::HDR_SUB_BIN => View::Binary {
                    data: boxed_word(t, 2) as *const u8,
                    bits: boxed_word(t, 1) as usize,
                    blob: None,
                },
                abi::HDR_MAP => {
                    let m = boxed_word(t, 1) as usize;
                    View::Map {
                        keys: boxed_slice(t, 2, m),
                        vals: boxed_slice(t, 2 + m, m),
                    }
                }
                abi::HDR_RESOURCE_BIN => View::Resource(boxed_word(t, 1) as *mut ResourceHdr),
                abi::HDR_REF => View::LocalRef(boxed_slice(t, 1, n)),
                abi::HDR_EXT_REF => View::ExtRef {
                    node: boxed_word(t, 1),
                    creation: boxed_word(t, 2) as u32,
                    words: boxed_slice(t, 3, n - 2),
                },
                abi::HDR_EXT_PID => View::ExtPid {
                    node: boxed_word(t, 1),
                    id: boxed_word(t, 2) as u32,
                    serial: boxed_word(t, 3) as u32,
                    creation: boxed_word(t, 4) as u32,
                },
                abi::HDR_EXT_PORT => View::ExtPort {
                    node: boxed_word(t, 1),
                    id: boxed_word(t, 2),
                    creation: boxed_word(t, 3) as u32,
                },
                abi::HDR_EXPORT => View::Export {
                    module: boxed_word(t, 1),
                    function: boxed_word(t, 2),
                    arity: small_value(boxed_word(t, 3)) as u8,
                },
                abi::HDR_FUN => View::Fun {
                    words: boxed_slice(t, 1, n),
                },
                _ => View::Unknown(t),
            }
        }
        _ => {
            if t == NIL {
                View::Nil
            } else if t == NON_VALUE {
                View::NonValue
            } else if is_atom(t) {
                View::Atom(atom_id(t))
            } else if is_local_pid(t) {
                View::LocalPid(immed_payload(t))
            } else if is_local_port(t) {
                View::LocalPort(immed_payload(t))
            } else {
                View::Unknown(t)
            }
        }
    }
}

/// Byte data + bit size of a bitstring term.
pub fn binary_data(t: Term) -> Option<(*const u8, usize)> {
    match view(t) {
        View::Binary { data, bits, .. } => Some((data, bits)),
        _ => None,
    }
}

/// Byte slice of a byte-aligned binary term.
pub fn binary_bytes<'a>(t: Term) -> Option<&'a [u8]> {
    let (p, bits) = binary_data(t)?;
    if bits % 8 != 0 {
        return None;
    }
    // SAFETY: binary terms reference `bits/8` readable bytes.
    Some(unsafe { core::slice::from_raw_parts(p, bits / 8) })
}

pub fn tuple_elems<'a>(t: Term) -> Option<&'a [Term]> {
    match view(t) {
        View::Tuple(e) => Some(e),
        _ => None,
    }
}

pub fn map_parts<'a>(t: Term) -> Option<(&'a [Term], &'a [Term])> {
    match view(t) {
        View::Map { keys, vals } => Some((keys, vals)),
        _ => None,
    }
}

pub fn map_get(map: Term, key: Term) -> Option<Term> {
    let (ks, vs) = map_parts(map)?;
    ks.binary_search_by(|k| compare_exact(*k, key))
        .ok()
        .map(|i| vs[i])
}

pub fn float_value(t: Term) -> Option<f64> {
    match view(t) {
        View::Float(f) => Some(f),
        _ => None,
    }
}

/// Integer value if it fits in `i128`.
pub fn int_value(t: Term) -> Option<i128> {
    match view(t) {
        View::Small(v) => Some(v as i128),
        View::Big { neg, limbs } if limbs.len() <= 2 => {
            let mag = limbs[0] as u128 | (limbs.get(1).copied().unwrap_or(0) as u128) << 64;
            if neg {
                if mag <= i128::MAX as u128 + 1 {
                    Some((mag as i128).wrapping_neg())
                } else {
                    None
                }
            } else {
                i128::try_from(mag).ok()
            }
        }
        _ => None,
    }
}

pub fn is_integer(t: Term) -> bool {
    matches!(view(t), View::Small(_) | View::Big { .. })
}

pub fn is_number(t: Term) -> bool {
    matches!(view(t), View::Small(_) | View::Big { .. } | View::Float(_))
}

pub fn is_pid(t: Term) -> bool {
    matches!(view(t), View::LocalPid(_) | View::ExtPid { .. })
}

pub fn is_port(t: Term) -> bool {
    matches!(view(t), View::LocalPort(_) | View::ExtPort { .. })
}

pub fn is_ref(t: Term) -> bool {
    matches!(
        view(t),
        View::LocalRef(_) | View::ExtRef { .. } | View::Resource(_)
    )
}

pub fn is_fun(t: Term) -> bool {
    matches!(view(t), View::Fun { .. } | View::Export { .. })
}

/// Proper-list elements (`None` for improper lists).
pub fn list_to_vec(mut t: Term) -> Option<Vec<Term>> {
    let mut out = Vec::new();
    loop {
        if t == NIL {
            return Some(out);
        }
        if !is_list(t) {
            return None;
        }
        let (h, tl) = cons_parts(t);
        out.push(h);
        t = tl;
    }
}

/// Atom text of an atom term.
pub fn atom_text(t: Term) -> Option<&'static str> {
    if is_atom(t) {
        atom::name(atom_id(t))
    } else {
        None
    }
}

/// Erlang "string" (list of bytes) or binary → bytes.
pub fn iodata_bytes(t: Term) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    if flatten_iolist(t, &mut out) {
        Some(out)
    } else {
        None
    }
}

/// Appends an iolist (deep list of bytes/binaries, binary tails allowed) to `out`.
pub fn flatten_iolist(t: Term, out: &mut Vec<u8>) -> bool {
    let mut stack = TermStack::new(t);
    while let Some(cur) = stack.pop() {
        if cur == NIL {
            continue;
        }
        if let Some(b) = binary_bytes(cur) {
            out.extend_from_slice(b);
            continue;
        }
        if !is_list(cur) {
            return false;
        }
        let (h, tl) = cons_parts(cur);
        stack.push(tl);
        if is_small(h) {
            let v = small_value(h);
            if !(0..=255).contains(&v) {
                return false;
            }
            out.push(v as u8);
        } else if is_list(h) || h == NIL || binary_bytes(h).is_some() {
            stack.push(h);
        } else {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Term order
// ---------------------------------------------------------------------------

fn type_rank(v: &View) -> u8 {
    match v {
        View::Small(_) | View::Big { .. } | View::Float(_) => 1,
        View::Atom(_) => 2,
        View::LocalRef(_) | View::ExtRef { .. } | View::Resource(_) => 3,
        View::Fun { .. } | View::Export { .. } => 4,
        View::LocalPort(_) | View::ExtPort { .. } => 5,
        View::LocalPid(_) | View::ExtPid { .. } => 6,
        View::Tuple(_) => 7,
        View::Map { .. } => 8,
        View::Nil => 9,
        View::Cons(..) => 10,
        View::Binary { .. } => 11,
        View::NonValue | View::Unknown(_) => 12,
    }
}

fn cmp_mag(a: &[u64], b: &[u64]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        for i in (0..a.len()).rev() {
            match a[i].cmp(&b[i]) {
                Ordering::Equal => {}
                o => return o,
            }
        }
        Ordering::Equal
    })
}

fn big_to_f64(neg: bool, limbs: &[u64]) -> f64 {
    let mut f = 0.0f64;
    for &l in limbs.iter().rev() {
        f = f * 18446744073709551616.0 + l as f64;
    }
    if neg {
        -f
    } else {
        f
    }
}

fn int_parts(v: &View) -> (bool, [u64; 1], bool) {
    match v {
        View::Small(i) => (*i < 0, [i.unsigned_abs()], true),
        _ => (false, [0], false),
    }
}

fn cmp_ints(a: &View, b: &View) -> Ordering {
    if let (View::Small(x), View::Small(y)) = (a, b) {
        return x.cmp(y);
    }
    let (an, amag_s, a_small) = int_parts(a);
    let (bn, bmag_s, b_small) = int_parts(b);
    let (an, am): (bool, &[u64]) = match a {
        View::Big { neg, limbs } => (*neg, limbs),
        _ => (an, if a_small { &amag_s[..] } else { &[] }),
    };
    let (bn, bm): (bool, &[u64]) = match b {
        View::Big { neg, limbs } => (*neg, limbs),
        _ => (bn, if b_small { &bmag_s[..] } else { &[] }),
    };
    let am = trim(am);
    let bm = trim(bm);
    let a_zero = am.is_empty();
    let b_zero = bm.is_empty();
    let an = an && !a_zero;
    let bn = bn && !b_zero;
    match (an, bn) {
        (false, true) => Ordering::Greater,
        (true, false) => Ordering::Less,
        (false, false) => cmp_mag(am, bm),
        (true, true) => cmp_mag(bm, am),
    }
}

fn trim(m: &[u64]) -> &[u64] {
    let mut n = m.len();
    while n > 0 && m[n - 1] == 0 {
        n -= 1;
    }
    &m[..n]
}

fn num_f64(v: &View) -> f64 {
    match v {
        View::Small(i) => *i as f64,
        View::Big { neg, limbs } => big_to_f64(*neg, limbs),
        View::Float(f) => *f,
        _ => 0.0,
    }
}

fn cmp_numbers(a: &View, b: &View, exact: bool) -> Ordering {
    match (a, b) {
        (View::Float(x), View::Float(y)) => {
            // OTP 27+: 0.0 and -0.0 compare equal with ==, differ with =:=.
            match x.partial_cmp(y).unwrap_or(Ordering::Equal) {
                Ordering::Equal if exact => x.to_bits().cmp(&y.to_bits()).reverse(),
                o => o,
            }
        }
        (View::Float(_), _) | (_, View::Float(_)) => {
            let o = num_f64(a)
                .partial_cmp(&num_f64(b))
                .unwrap_or(Ordering::Equal);
            if o == Ordering::Equal && exact {
                // Exact (map-key) order: integers sort before floats of equal value.
                if matches!(a, View::Float(_)) {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            } else {
                o
            }
        }
        _ => cmp_ints(a, b),
    }
}

fn node_name(t: Term) -> &'static str {
    atom_text(t).unwrap_or("")
}

fn cmp_slices(a: &[Term], b: &[Term], exact: bool) -> Ordering {
    for (x, y) in a.iter().zip(b.iter()) {
        match compare_impl(*x, *y, exact) {
            Ordering::Equal => {}
            o => return o,
        }
    }
    a.len().cmp(&b.len())
}

fn compare_impl(a: Term, b: Term, exact: bool) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let va = view(a);
    let vb = view(b);
    let ra = type_rank(&va);
    let rb = type_rank(&vb);
    if ra != rb {
        return ra.cmp(&rb);
    }
    match (va, vb) {
        _ if ra == 1 => cmp_numbers(&va, &vb, exact),
        (View::Atom(x), View::Atom(y)) => {
            atom::name(x).unwrap_or("").cmp(atom::name(y).unwrap_or(""))
        }
        (View::Tuple(x), View::Tuple(y)) => {
            x.len().cmp(&y.len()).then_with(|| cmp_slices(x, y, exact))
        }
        (View::Map { keys: k1, vals: v1 }, View::Map { keys: k2, vals: v2 }) => k1
            .len()
            .cmp(&k2.len())
            .then_with(|| cmp_slices(k1, k2, true))
            .then_with(|| cmp_slices(v1, v2, exact)),
        (View::Cons(..), View::Cons(..)) => {
            let (mut x, mut y) = (a, b);
            loop {
                match (is_list(x), is_list(y)) {
                    (true, true) => {
                        let (hx, tx) = cons_parts(x);
                        let (hy, ty) = cons_parts(y);
                        match compare_impl(hx, hy, exact) {
                            Ordering::Equal => {
                                x = tx;
                                y = ty;
                            }
                            o => return o,
                        }
                    }
                    _ => return compare_impl(x, y, exact),
                }
            }
        }
        (
            View::Binary {
                data: d1, bits: b1, ..
            },
            View::Binary {
                data: d2, bits: b2, ..
            },
        ) => {
            let n = b1.min(b2) / 8;
            // SAFETY: both binaries reference at least `n` bytes.
            let (s1, s2) = unsafe {
                (
                    core::slice::from_raw_parts(d1, n),
                    core::slice::from_raw_parts(d2, n),
                )
            };
            s1.cmp(s2).then_with(|| {
                // Compare trailing bits, then length.
                let tail = |d: *const u8, bits: usize| -> u64 {
                    let rem = bits.min(b1.min(b2)) - n * 8;
                    if rem == 0 {
                        0
                    } else {
                        // SAFETY: a partial trailing byte exists when rem > 0.
                        (unsafe { *d.add(n) } >> (8 - rem)) as u64
                    }
                };
                tail(d1, b1).cmp(&tail(d2, b2)).then(b1.cmp(&b2))
            })
        }
        (x, y) => ident_key(&x).cmp(&ident_key(&y)),
    }
}

/// Ordering key for refs, pids, ports and funs.
fn ident_key(v: &View) -> (&'static str, u64, u64, u64, Vec<u64>) {
    match v {
        View::LocalRef(w) => ("", 0, 0, 0, w.iter().rev().copied().collect()),
        View::ExtRef {
            node,
            creation,
            words,
        } => (
            node_name(*node),
            *creation as u64,
            0,
            0,
            words.iter().rev().copied().collect(),
        ),
        View::Resource(r) => ("", u64::MAX, unsafe { (**r).ref_id }, 0, Vec::new()),
        View::LocalPid(id) => ("", 0, id >> 32, id & 0xFFFF_FFFF, Vec::new()),
        View::ExtPid {
            node,
            id,
            serial,
            creation,
        } => (
            node_name(*node),
            *serial as u64,
            *id as u64,
            *creation as u64,
            Vec::new(),
        ),
        View::LocalPort(id) => ("", 0, *id, 0, Vec::new()),
        View::ExtPort { node, id, creation } => {
            (node_name(*node), *creation as u64, *id, 0, Vec::new())
        }
        View::Export {
            module,
            function,
            arity,
        } => (
            atom_text(*module).unwrap_or(""),
            atom_id(*function) as u64,
            *arity as u64,
            1,
            Vec::new(),
        ),
        View::Fun { words } => (
            atom_text(words[4]).unwrap_or(""),
            words[3],
            words[1],
            0,
            words.to_vec(),
        ),
        _ => ("", 0, 0, 0, Vec::new()),
    }
}

/// Standard Erlang term order (`==` semantics: `1 == 1.0`).
pub fn compare(a: Term, b: Term) -> Ordering {
    compare_impl(a, b, false)
}

/// Exact total order (`=:=` semantics, used for map keys and set-table keys).
pub fn compare_exact(a: Term, b: Term) -> Ordering {
    compare_impl(a, b, true)
}

pub fn eq_exact(a: Term, b: Term) -> bool {
    a == b || compare_exact(a, b) == Ordering::Equal
}

// ---------------------------------------------------------------------------
// Hashing (consistent with `eq_exact`)
// ---------------------------------------------------------------------------

#[inline]
fn mix(h: u64, v: u64) -> u64 {
    let x = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^ (x >> 29)
}

/// LIFO work stack for term walks: the first [`TermStack::INLINE`] entries live on the
/// machine stack, so walking small terms (ETS keys/objects, hash keys) never allocates.
struct TermStack {
    buf: [core::mem::MaybeUninit<Term>; TermStack::INLINE],
    n: usize,
    more: Vec<Term>,
}

impl TermStack {
    const INLINE: usize = 32;

    #[inline]
    fn new(t: Term) -> Self {
        let mut s = TermStack {
            buf: [const { core::mem::MaybeUninit::uninit() }; Self::INLINE],
            n: 0,
            more: Vec::new(),
        };
        s.push(t);
        s
    }

    /// `more` is only non-empty while `buf` is full, so `pop` returns the last push.
    #[inline]
    fn push(&mut self, t: Term) {
        if self.n < Self::INLINE {
            self.buf[self.n].write(t);
            self.n += 1;
        } else {
            self.more.push(t);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<Term> {
        if let Some(t) = self.more.pop() {
            return Some(t);
        }
        if self.n == 0 {
            return None;
        }
        self.n -= 1;
        // SAFETY: `buf[..n]` were written by `push`.
        Some(unsafe { self.buf[self.n].assume_init() })
    }
}

impl<'a> Extend<&'a Term> for TermStack {
    fn extend<I: IntoIterator<Item = &'a Term>>(&mut self, it: I) {
        for t in it {
            self.push(*t);
        }
    }
}

/// Structural hash consistent with exact equality.
pub fn hash_exact(t: Term, salt: u64) -> u64 {
    let mut h = mix(0xCBF2_9CE4_8422_2325, salt);
    let mut stack = TermStack::new(t);
    while let Some(t) = stack.pop() {
        match view(t) {
            View::Small(v) => h = mix(mix(h, 1), v as u64),
            View::Big { neg, limbs } => {
                h = mix(h, if neg { 2 } else { 3 });
                for l in limbs {
                    h = mix(h, *l);
                }
            }
            View::Float(f) => h = mix(mix(h, 4), f.to_bits()),
            View::Atom(_) | View::Nil | View::LocalPid(_) | View::LocalPort(_) => h = mix(h, t),
            View::Cons(hd, tl) => {
                h = mix(h, 5);
                stack.push(tl);
                stack.push(hd);
            }
            View::Tuple(e) => {
                h = mix(mix(h, 6), e.len() as u64);
                stack.extend(e.iter().rev());
            }
            View::Map { keys, vals } => {
                h = mix(mix(h, 7), keys.len() as u64);
                stack.extend(vals.iter().rev());
                stack.extend(keys.iter().rev());
            }
            View::Binary { data, bits, .. } => {
                h = mix(mix(h, 8), bits as u64);
                // SAFETY: binary has ceil(bits/8) bytes.
                let bytes = unsafe { core::slice::from_raw_parts(data, bits.div_ceil(8)) };
                for c in bytes.chunks(8) {
                    let mut w = [0u8; 8];
                    w[..c.len()].copy_from_slice(c);
                    h = mix(h, u64::from_le_bytes(w));
                }
            }
            View::LocalRef(w) => {
                h = mix(h, 9);
                for x in w {
                    h = mix(h, *x);
                }
            }
            View::ExtRef {
                node,
                creation,
                words,
            } => {
                h = mix(mix(mix(h, 10), node), creation as u64);
                for x in words {
                    h = mix(h, *x);
                }
            }
            View::ExtPid {
                node,
                id,
                serial,
                creation,
            } => {
                h = mix(
                    mix(mix(mix(mix(h, 11), node), id as u64), serial as u64),
                    creation as u64,
                )
            }
            View::ExtPort { node, id, creation } => {
                h = mix(mix(mix(mix(h, 12), node), id), creation as u64)
            }
            View::Export {
                module,
                function,
                arity,
            } => h = mix(mix(mix(mix(h, 13), module), function), arity as u64),
            View::Fun { words } => {
                h = mix(h, 14);
                for (i, w) in words.iter().enumerate() {
                    if i >= 7 {
                        stack.push(*w);
                    } else {
                        h = mix(h, *w);
                    }
                }
            }
            View::Resource(r) => h = mix(mix(h, 15), unsafe { (*r).ref_id }),
            View::NonValue | View::Unknown(_) => h = mix(h, t),
        }
    }
    h
}

// ---------------------------------------------------------------------------
// Size & deep copy
// ---------------------------------------------------------------------------

/// Number of heap words `copy_term` needs for `t`.
pub fn size_words(t: Term) -> usize {
    let mut total = 0usize;
    let mut stack = TermStack::new(t);
    while let Some(t) = stack.pop() {
        match view(t) {
            View::Cons(h, tl) => {
                total += 2;
                stack.push(tl);
                stack.push(h);
            }
            View::Tuple(e) => {
                total += 1 + e.len();
                stack.extend(e.iter());
            }
            View::Map { keys, vals } => {
                total += 2 + 2 * keys.len();
                stack.extend(keys.iter());
                stack.extend(vals.iter());
            }
            View::Binary { bits, blob, .. } => {
                let bytes = bits.div_ceil(8);
                total += if blob.is_some() {
                    4
                } else if bytes <= HEAP_BIN_LIMIT {
                    2 + bytes.div_ceil(8)
                } else {
                    4
                };
                if bits % 8 != 0 {
                    total += 4;
                }
            }
            View::Fun { words } => {
                total += 1 + words.len();
                stack.push(words[7]);
                stack.extend(words[8..].iter());
            }
            View::ExtRef { node, words, .. } => {
                total += 3 + words.len();
                stack.push(node);
            }
            View::ExtPid { .. } => total += 5,
            View::ExtPort { .. } => total += 4,
            View::Export { .. } => total += 4,
            View::Float(_) => total += 2,
            View::Big { limbs, .. } => total += 1 + limbs.len(),
            View::LocalRef(w) => total += 1 + w.len(),
            View::Resource(_) => total += 2,
            _ => {}
        }
    }
    total
}

/// Deep-copies `t` into `dst` (immediates are returned unchanged).
pub fn copy_term(t: Term, dst: &mut Heap) -> Term {
    if !is_list(t) && !is_boxed(t) {
        return t;
    }
    match view(t) {
        View::Cons(..) => {
            // Iterate along the spine to avoid deep recursion on long lists.
            let mut items = Vec::new();
            let mut cur = t;
            while is_list(cur) {
                let (h, tl) = cons_parts(cur);
                items.push(copy_term(h, dst));
                cur = tl;
            }
            let tail = copy_term(cur, dst);
            dst.list_with_tail(&items, tail)
        }
        View::Tuple(e) => {
            // Allocate the tuple first and fill it in place (chunks never move): no
            // temporary element vector per copied tuple.
            let p = dst.alloc(1 + e.len());
            // SAFETY: allocated 1 + n words; the elements are written before `p` escapes.
            unsafe {
                *p = abi::make_header(abi::HDR_TUPLE, e.len() as u64);
                for (i, &x) in e.iter().enumerate() {
                    *p.add(1 + i) = copy_term(x, dst);
                }
            }
            make_boxed(p)
        }
        View::Map { keys, vals } => {
            let pairs: Vec<(Term, Term)> = keys
                .iter()
                .zip(vals.iter())
                .map(|(&k, &v)| (copy_term(k, dst), copy_term(v, dst)))
                .collect();
            dst.map_sorted(&pairs)
        }
        View::Float(f) => dst.float(f),
        View::Big { neg, limbs } => dst.big_from_mag(neg, limbs),
        View::Binary { data, bits, blob } => {
            let bytes = bits.div_ceil(8);
            let base = match blob {
                // SAFETY: the source term keeps `b` alive during the copy.
                Some(b) if bits % 8 == 0 => {
                    return unsafe { dst.refc_binary_shared(b, data, bytes) }
                }
                _ => {
                    // SAFETY: binary has `bytes` readable bytes.
                    let s = unsafe { core::slice::from_raw_parts(data, bytes) };
                    dst.binary(s)
                }
            };
            if bits % 8 == 0 {
                base
            } else {
                let (p, _) = binary_data(base).expect("binary");
                dst.sub_binary(base, p, bits)
            }
        }
        View::LocalRef(w) => {
            let w32: Vec<u32> = w.iter().map(|&x| x as u32).collect();
            dst.local_ref(&w32)
        }
        View::ExtRef {
            node,
            creation,
            words,
        } => {
            let w32: Vec<u32> = words.iter().map(|&x| x as u32).collect();
            dst.ext_ref(node, creation, &w32)
        }
        View::ExtPid {
            node,
            id,
            serial,
            creation,
        } => dst.ext_pid(node, id, serial, creation),
        View::ExtPort { node, id, creation } => dst.ext_port(node, id, creation),
        View::Export {
            module,
            function,
            arity,
        } => dst.export(module, function, arity),
        View::Fun { words } => {
            let mut w = words.to_vec();
            w[7] = copy_term(w[7], dst);
            for x in w.iter_mut().skip(8) {
                *x = copy_term(*x, dst);
            }
            dst.boxed(abi::HDR_FUN, &w)
        }
        // SAFETY: the source term keeps `r` alive during the copy.
        View::Resource(r) => unsafe { dst.resource(r) },
        _ => t,
    }
}

/// A self-contained term living in its own exactly-sized heap (off-heap storage
/// for ETS objects, `persistent_term`, messages and dist payloads).
pub struct OwnedTerm {
    heap: Heap,
    root: Term,
}

// SAFETY: an `OwnedTerm` is immutable after construction; shared off-heap data is atomically refcounted.
unsafe impl Send for OwnedTerm {}
unsafe impl Sync for OwnedTerm {}

impl OwnedTerm {
    pub fn new(t: Term) -> Self {
        let mut heap = Heap::with_capacity(size_words(t));
        let root = copy_term(t, &mut heap);
        OwnedTerm { heap, root }
    }

    /// Wraps an existing heap whose terms include `root` (no copy).
    pub fn from_heap(heap: Heap, root: Term) -> Self {
        OwnedTerm { heap, root }
    }

    #[inline]
    pub fn term(&self) -> Term {
        self.root
    }

    pub fn into_parts(self) -> (Heap, Term) {
        (self.heap, self.root)
    }

    pub fn heap_words(&self) -> usize {
        self.heap.capacity_words()
    }

    /// Element `i` (0-based) of the root tuple, if the root is a tuple that long.
    #[inline]
    pub fn tuple_elem(&self, i: usize) -> Option<Term> {
        match view(self.root) {
            View::Tuple(e) => e.get(i).copied(),
            _ => None,
        }
    }

    /// Overwrites element `i` (0-based) of the root tuple in place with the immediate `v`
    /// (ETS `update_counter` / `update_element` on small integers and atoms: no copy, no
    /// allocation). Returns `false`, changing nothing, when the root is not a tuple with
    /// an element `i` or `v` is not an immediate.
    pub fn set_tuple_immediate(&mut self, i: usize, v: Term) -> bool {
        if is_list(v) || is_boxed(v) || self.tuple_elem(i).is_none() {
            return false;
        }
        // SAFETY: the root tuple lives in `self.heap`, which `&mut self` owns exclusively;
        // `i` is within its arity and an immediate refers to nothing.
        unsafe { set_tuple_elem_immediate(self.root, i, v) };
        true
    }
}

/// Overwrites element `i` (0-based) of tuple `t` with the immediate `v`.
///
/// # Safety
/// `t` must be a tuple with more than `i` elements, stored where nobody else reads or
/// writes it meanwhile (e.g. an ETS object under its shard's write lock), and `v` must be
/// an immediate.
pub unsafe fn set_tuple_elem_immediate(t: Term, i: usize, v: Term) {
    debug_assert!(!is_list(v) && !is_boxed(v));
    debug_assert!(matches!(view(t), View::Tuple(e) if i < e.len()));
    *boxed_ptr(t).add(1 + i) = v;
}

impl core::fmt::Debug for OwnedTerm {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(&format_term(self.root))
    }
}

impl Clone for OwnedTerm {
    fn clone(&self) -> Self {
        OwnedTerm::new(self.root)
    }
}

// ---------------------------------------------------------------------------
// Printing (`~w`-like, strings and printable binaries shown as text)
// ---------------------------------------------------------------------------

fn atom_needs_quotes(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_lowercase() => {}
        _ => return true,
    }
    if !s
        .chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == '@')
    {
        return true;
    }
    matches!(
        s,
        "after"
            | "and"
            | "andalso"
            | "band"
            | "begin"
            | "bnot"
            | "bor"
            | "bsl"
            | "bsr"
            | "bxor"
            | "case"
            | "catch"
            | "cond"
            | "div"
            | "else"
            | "end"
            | "fun"
            | "if"
            | "let"
            | "maybe"
            | "not"
            | "of"
            | "or"
            | "orelse"
            | "receive"
            | "rem"
            | "try"
            | "when"
            | "xor"
    )
}

fn push_atom(out: &mut String, s: &str) {
    if atom_needs_quotes(s) {
        out.push('\'');
        for c in s.chars() {
            if c == '\'' || c == '\\' {
                out.push('\\');
            }
            out.push(c);
        }
        out.push('\'');
    } else {
        out.push_str(s);
    }
}

fn printable_string(t: Term) -> Option<String> {
    let items = list_to_vec(t)?;
    if items.is_empty() {
        return None;
    }
    let mut s = String::new();
    for i in items {
        if !is_small(i) {
            return None;
        }
        let v = small_value(i);
        if !(32..127).contains(&v) && v != 10 && v != 9 {
            return None;
        }
        s.push(v as u8 as char);
    }
    Some(s)
}

fn format_into(t: Term, out: &mut String) {
    use core::fmt::Write;
    match view(t) {
        View::Small(v) => {
            let _ = write!(out, "{v}");
        }
        View::Big { neg, limbs } => {
            if limbs.len() <= 2 {
                let _ = write!(out, "{}", int_value(t).unwrap_or(0));
            } else {
                let _ = write!(out, "{}", big_to_decimal(neg, limbs));
            }
        }
        View::Float(f) => {
            let _ = write!(out, "{f:?}");
        }
        View::Atom(a) => push_atom(out, atom::name(a).unwrap_or("?")),
        View::Nil => out.push_str("[]"),
        View::Cons(..) => {
            if let Some(s) = printable_string(t) {
                let _ = write!(out, "{s:?}");
                return;
            }
            out.push('[');
            let mut cur = t;
            let mut first = true;
            while is_list(cur) {
                let (h, tl) = cons_parts(cur);
                if !first {
                    out.push(',');
                }
                first = false;
                format_into(h, out);
                cur = tl;
            }
            if cur != NIL {
                out.push('|');
                format_into(cur, out);
            }
            out.push(']');
        }
        View::Tuple(e) => {
            out.push('{');
            for (i, x) in e.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                format_into(*x, out);
            }
            out.push('}');
        }
        View::Map { keys, vals } => {
            out.push_str("#{");
            for i in 0..keys.len() {
                if i > 0 {
                    out.push(',');
                }
                format_into(keys[i], out);
                out.push_str(" => ");
                format_into(vals[i], out);
            }
            out.push('}');
        }
        View::Binary { data, bits, .. } => {
            // SAFETY: binary has ceil(bits/8) bytes.
            let bytes = unsafe { core::slice::from_raw_parts(data, bits.div_ceil(8)) };
            out.push_str("<<");
            if bits % 8 == 0 && !bytes.is_empty() && bytes.iter().all(|&b| (32..127).contains(&b)) {
                let _ = write!(out, "{:?}", core::str::from_utf8(bytes).unwrap_or(""));
            } else {
                for (i, b) in bytes.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let rem = bits - i * 8;
                    if rem < 8 {
                        let _ = write!(out, "{}:{}", b >> (8 - rem), rem);
                    } else {
                        let _ = write!(out, "{b}");
                    }
                }
            }
            out.push_str(">>");
        }
        View::LocalPid(id) => {
            let _ = write!(out, "<0.{}.{}>", id & 0xFFFF_FFFF, id >> 32);
        }
        View::ExtPid {
            node, id, serial, ..
        } => {
            let _ = write!(out, "<{}.{}.{}>", node_name(node), id, serial);
        }
        View::LocalPort(id) => {
            let _ = write!(out, "#Port<0.{id}>");
        }
        View::ExtPort { node, id, .. } => {
            let _ = write!(out, "#Port<{}.{}>", node_name(node), id);
        }
        View::LocalRef(w) => {
            out.push_str("#Ref<0");
            for x in w.iter().rev() {
                let _ = write!(out, ".{x}");
            }
            out.push('>');
        }
        View::ExtRef { node, words, .. } => {
            let _ = write!(out, "#Ref<{}", node_name(node));
            for x in words.iter().rev() {
                let _ = write!(out, ".{x}");
            }
            out.push('>');
        }
        View::Resource(r) => {
            let _ = super::resource::format_ref(out, unsafe { (*r).ref_id });
        }
        View::Export {
            module,
            function,
            arity,
        } => {
            out.push_str("fun ");
            push_atom(out, node_name(module));
            out.push(':');
            push_atom(out, node_name(function));
            let _ = write!(out, "/{arity}");
        }
        View::Fun { words } => {
            let _ = write!(
                out,
                "#Fun<{}.{}.{}>",
                node_name(words[4]),
                words[3],
                words[1]
            );
        }
        View::NonValue => out.push_str("THE_NON_VALUE"),
        View::Unknown(x) => {
            let _ = write!(out, "#Unknown<{x:#x}>");
        }
    }
}

/// Decimal text of a bignum magnitude.
pub fn big_to_decimal(neg: bool, limbs: &[u64]) -> String {
    let mut mag: Vec<u64> = limbs.to_vec();
    let mut digits = Vec::new();
    while mag.iter().any(|&l| l != 0) {
        let mut rem: u128 = 0;
        for l in mag.iter_mut().rev() {
            let cur = (rem << 64) | *l as u128;
            *l = (cur / 10_000_000_000_000_000_000) as u64;
            rem = cur % 10_000_000_000_000_000_000;
        }
        digits.push(rem as u64);
    }
    let mut s = String::new();
    if neg {
        s.push('-');
    }
    match digits.split_last() {
        None => s.push('0'),
        Some((top, rest)) => {
            s.push_str(&top.to_string());
            for d in rest.iter().rev() {
                s.push_str(&format!("{d:019}"));
            }
        }
    }
    s
}

/// Formats a term in Erlang syntax.
pub fn format_term(t: Term) -> String {
    let mut s = String::new();
    format_into(t, &mut s);
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_view_copy_compare() {
        let mut h = Heap::new();
        let ok = atom_term(abi::ATOM_OK);
        let f = h.float(1.5);
        let big = h.uint(u64::MAX);
        let bin = h.binary(b"hello");
        let lst = h.list(&[small(1), small(2)]);
        let t = h.tuple(&[ok, f, big, bin, lst]);
        assert_eq!(
            format_term(t),
            "{ok,1.5,18446744073709551615,<<\"hello\">>,[1,2]}"
        );
        let owned = OwnedTerm::new(t);
        drop(h);
        assert_eq!(
            format_term(owned.term()),
            "{ok,1.5,18446744073709551615,<<\"hello\">>,[1,2]}"
        );
        let mut h2 = Heap::new();
        let one_f = h2.float(1.0);
        assert_eq!(compare(small(1), one_f), Ordering::Equal);
        assert_eq!(compare_exact(small(1), one_f), Ordering::Less);
        assert_eq!(compare(small(5), ok), Ordering::Less);
        assert_eq!(compare(NIL, lst_of(&mut h2)), Ordering::Less);
        let neg = h2.int128(-(1i128 << 70));
        assert_eq!(compare(neg, small(-5)), Ordering::Less);
        assert_eq!(int_value(neg), Some(-(1i128 << 70)));
        assert_eq!(
            hash_exact(owned.term(), 0),
            hash_exact(owned.clone().term(), 0)
        );
    }

    fn lst_of(h: &mut Heap) -> Term {
        h.list(&[small(0)])
    }

    #[test]
    fn maps_and_refc_binaries() {
        let mut h = Heap::new();
        let m = h
            .map(&[(small(2), small(20)), (small(1), small(10))], true)
            .unwrap();
        assert_eq!(map_get(m, small(1)), Some(small(10)));
        let m2 = h.map_put(m, small(3), small(30)).unwrap();
        assert_eq!(format_term(m2), "#{1 => 10,2 => 20,3 => 30}");
        assert!(h
            .map(&[(small(1), small(1)), (small(1), small(2))], true)
            .is_none());
        let big = vec![7u8; 1000];
        let b = h.binary(&big);
        let s = h.slice_binary(b, 10, 20).unwrap();
        assert_eq!(binary_bytes(s).unwrap(), &big[10..30]);
        if let View::Binary {
            blob: Some(blob), ..
        } = view(b)
        {
            assert_eq!(unsafe { BinBlob::refcount(blob) }, 2);
            let o = OwnedTerm::new(s);
            assert_eq!(unsafe { BinBlob::refcount(blob) }, 3);
            drop(o);
            assert_eq!(unsafe { BinBlob::refcount(blob) }, 2);
        } else {
            panic!("expected refc binary");
        }
        assert_eq!(big_to_decimal(false, &[0, 1]), "18446744073709551616");
    }
}
