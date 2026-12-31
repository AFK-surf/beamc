//! Arena heap and thin compatibility facade over the runtime's single-source-of-truth
//! term layouts (`crate::term`, `crate::heap`, `crate::map`, `crate::binary`, `crate::record`),
//! shared by `nif`, `ets` and `dist`.
//!
//! Every boxed term built in a [`Heap`] has the **exact same bit-for-bit memory layout**
//! as terms on a process heap, so terms cross `nif`, `ets`, `dist/etf`, and process heaps
//! via canonical `crate::heap::copy_term` with zero format translation and zero layout drift.

use super::atom;
use super::resource::ResourceHdr;
use crate::binary;
use crate::heap::{self as rt_heap, TermAlloc};
use crate::map;
use crate::record;
use crate::term::{self, BoxedView, Eterm};
use beamc_core::abi;
use core::cmp::Ordering;
use core::mem::MaybeUninit;
use std::sync::atomic::AtomicU64;
use std::sync::{Arc, Weak};

/// A raw tagged term word (`Eterm::0`).
pub type Term = u64;

pub const NIL: Term = abi::TERM_NIL;
pub const NON_VALUE: Term = abi::TERM_THE_NON_VALUE;
pub use crate::binary::{BlobOwner, RcBinary as BinBlob};
pub use crate::term::{HEAP_BIN_LIMIT, MAX_SMALL, MIN_SMALL};

// ---------------------------------------------------------------------------
// Tag helpers (thin wrappers around `beamc_core::abi` / `crate::term::Eterm`)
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
    Eterm::small(v).0
}
#[inline]
pub const fn is_small(t: Term) -> bool {
    Eterm(t).is_small()
}
#[inline]
pub const fn small_value(t: Term) -> i64 {
    Eterm(t).small_value()
}
#[inline]
pub const fn is_atom(t: Term) -> bool {
    Eterm(t).is_atom()
}
#[inline]
pub const fn atom_id(t: Term) -> u32 {
    Eterm(t).atom_id()
}
#[inline]
pub const fn is_local_pid(t: Term) -> bool {
    Eterm(t).is_local_pid()
}
#[inline]
pub const fn local_pid(id: u64) -> Term {
    Eterm::from_pid(id).0
}
#[inline]
pub const fn is_local_port(t: Term) -> bool {
    Eterm(t).is_local_port()
}
#[inline]
pub const fn local_port(id: u64) -> Term {
    Eterm::from_port(id).0
}
#[inline]
pub const fn immed_payload(t: Term) -> u64 {
    t >> abi::IMMED2_SHIFT
}
#[inline]
pub const fn is_list(t: Term) -> bool {
    Eterm(t).is_cons()
}
#[inline]
pub const fn is_boxed(t: Term) -> bool {
    Eterm(t).is_boxed()
}
#[inline]
pub fn boxed_ptr(t: Term) -> *mut u64 {
    Eterm(t).boxed_ptr()
}
#[inline]
pub fn list_ptr(t: Term) -> *mut u64 {
    Eterm(t).cons_ptr()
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
    let e = Eterm(t);
    (e.head().0, e.tail().0)
}

#[inline]
fn as_eterms(s: &[Term]) -> &[Eterm] {
    // SAFETY: `Eterm` is `#[repr(transparent)]` over `u64` (`Term`).
    unsafe { core::slice::from_raw_parts(s.as_ptr() as *const Eterm, s.len()) }
}

#[inline]
fn as_eterm_pairs(s: &[(Term, Term)]) -> &[(Eterm, Eterm)] {
    // SAFETY: `Eterm` is `#[repr(transparent)]` over `u64` (`Term`).
    unsafe { core::slice::from_raw_parts(s.as_ptr() as *const (Eterm, Eterm), s.len()) }
}

#[inline]
fn as_terms(s: &[Eterm]) -> &[Term] {
    // SAFETY: `Eterm` is `#[repr(transparent)]` over `u64` (`Term`).
    unsafe { core::slice::from_raw_parts(s.as_ptr() as *const Term, s.len()) }
}

// ---------------------------------------------------------------------------
// Arena heap (implements `crate::heap::TermAlloc`)
// ---------------------------------------------------------------------------

const CHUNK_WORDS: usize = 1024;
/// Maximum capacity of the thread's reusable scratch heap.
pub(crate) const SPARE_WORDS: usize = 4096;

/// Bump-allocated term heap with stable addresses (chunks never move) plus an
/// off-heap ("MSO") list of canonical `HDR_REFC_BIN` / `HDR_RESOURCE_BIN` header pointers.
pub struct HeapArena {
    chunks: Vec<Box<[MaybeUninit<u64>]>>,
    top: usize,
    mso: Vec<*mut u64>,
}

// SAFETY: a heap exclusively owns its chunks; off-heap objects are refcounted atomically.
unsafe impl Send for HeapArena {}

impl Drop for HeapArena {
    fn drop(&mut self) {
        for obj in self.mso.drain(..) {
            // SAFETY: each MSO entry is a live canonical off-heap object owned by this heap.
            unsafe { rt_heap::release_offheap_obj(obj) };
        }
    }
}

impl TermAlloc for HeapArena {
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        self.alloc(words)
    }

    fn track_offheap(&mut self, obj: *mut u64) {
        self.mso.push(obj);
    }
}

impl HeapArena {
    pub const fn new() -> Self {
        Self {
            chunks: Vec::new(),
            top: 0,
            mso: Vec::new(),
        }
    }

    /// Allocates `words` contiguous words for the term builder to initialize.
    pub fn alloc(&mut self, words: usize) -> *mut u64 {
        let words = words.max(1);
        let fits = self
            .chunks
            .last()
            .is_some_and(|c| c.len() - self.top >= words);
        if !fits {
            let size = words.max(CHUNK_WORDS);
            self.chunks.push(Box::new_uninit_slice(size));
            self.top = 0;
        }
        let chunk = self.chunks.last_mut().expect("chunk");
        // SAFETY: `top + words <= chunk.len()`.
        let p = unsafe { chunk.as_mut_ptr().add(self.top).cast() };
        self.top += words;
        p
    }

    /// Releases all terms and off-heap references (keeps one chunk for reuse).
    pub fn clear(&mut self) {
        for obj in self.mso.drain(..) {
            // SAFETY: each MSO entry is a live canonical off-heap object owned by this heap.
            unsafe { rt_heap::release_offheap_obj(obj) };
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

    /// Moves everything from `other` into `self` (terms of `other` stay valid).
    fn absorb(&mut self, mut other: Self) {
        let mut chunks = core::mem::take(&mut other.chunks);
        let mut mso = core::mem::take(&mut other.mso);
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
        self.mso.append(&mut mso);
    }

    /// Total words reserved by this heap.
    pub fn capacity_words(&self) -> usize {
        self.chunks.iter().map(|c| c.len()).sum()
    }

}

impl Default for HeapArena {
    fn default() -> Self {
        Self::new()
    }
}

/// Term construction shared by privately owned arenas and the process heap.
/// Keeping the allocator generic leaves independent heap users monomorphic.
pub struct TermHeap<A> {
    pub(crate) allocator: A,
}

pub type Heap = TermHeap<HeapArena>;

impl Heap {
    pub const fn new() -> Self {
        Self { allocator: HeapArena::new() }
    }

    /// A heap with exactly `words` of capacity in a single chunk.
    pub fn with_capacity(words: usize) -> Self {
        let mut heap = Self::new();
        if words > 0 {
            heap.allocator.chunks.push(Box::new_uninit_slice(words));
        }
        heap
    }

    pub fn alloc(&mut self, words: usize) -> *mut u64 {
        self.allocator.alloc(words)
    }

    pub fn clear(&mut self) {
        self.allocator.clear();
    }

    pub fn absorb(&mut self, other: Self) {
        self.allocator.absorb(other.allocator);
    }

    pub fn capacity_words(&self) -> usize {
        self.allocator.capacity_words()
    }
}

impl Default for Heap {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: TermAlloc> TermAlloc for TermHeap<A> {
    #[inline]
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        self.allocator.alloc_words(words)
    }

    #[inline]
    fn track_offheap(&mut self, obj: *mut u64) {
        self.allocator.track_offheap(obj);
    }
}

impl<A: TermAlloc> TermHeap<A> {
    #[inline]
    pub fn from_alloc(allocator: A) -> Self {
        Self { allocator }
    }

    // ----- constructors (all delegate to canonical runtime builders) -------

    pub fn tuple(&mut self, elems: &[Term]) -> Term {
        rt_heap::make_tuple(self, as_eterms(elems)).0
    }

    pub fn cons(&mut self, head: Term, tail: Term) -> Term {
        rt_heap::make_cons(self, Eterm(head), Eterm(tail)).0
    }

    pub fn list_with_tail(&mut self, elems: &[Term], tail: Term) -> Term {
        rt_heap::make_list_with_tail(self, as_eterms(elems), Eterm(tail)).0
    }

    pub fn list(&mut self, elems: &[Term]) -> Term {
        rt_heap::make_list(self, as_eterms(elems)).0
    }

    /// A list of byte values (Erlang "string").
    pub fn string(&mut self, bytes: &[u8]) -> Term {
        rt_heap::make_bytelist(self, bytes).0
    }

    /// A list of Unicode code points.
    pub fn unicode_string(&mut self, s: &str) -> Term {
        rt_heap::make_charlist(self, s).0
    }

    pub fn float(&mut self, f: f64) -> Term {
        rt_heap::make_float(self, f).0
    }

    pub fn int(&mut self, v: i64) -> Term {
        rt_heap::make_int(self, v).0
    }

    pub fn uint(&mut self, v: u64) -> Term {
        rt_heap::make_uint(self, v).0
    }

    pub fn int128(&mut self, v: i128) -> Term {
        rt_heap::make_int_i128(self, v).0
    }

    /// An integer from sign + little-endian magnitude limbs (normalized to a small when it fits).
    pub fn big_from_mag(&mut self, neg: bool, limbs: &[u64]) -> Term {
        rt_heap::make_bignum(self, neg, limbs).0
    }

    /// Copies `bytes` into a new binary (heap binary when small, refc otherwise). For the
    /// runtime's own modules: memory that is not there ends the instance
    /// ([`crate::fatal::out_of_memory`]).
    pub fn binary(&mut self, bytes: &[u8]) -> Term {
        self.try_binary(bytes).unwrap_or_else(|| crate::fatal::out_of_memory(bytes.len()))
    }

    /// Fallible [`Heap::binary`] for `enif_*` entry points: `None` when the memory is not there,
    /// as OTP's `enif_*` functions fail.
    pub fn try_binary(&mut self, bytes: &[u8]) -> Option<Term> {
        let (t, data) = self.try_new_binary(bytes.len())?;
        // SAFETY: `data` has room for `bytes.len()` bytes.
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), data, bytes.len()) };
        Some(t)
    }

    /// Allocates an uninitialized binary of `size` bytes; returns the term and its data pointer.
    /// For the runtime's own modules: memory that is not there ends the instance.
    pub fn new_binary(&mut self, size: usize) -> (Term, *mut u8) {
        self.try_new_binary(size).unwrap_or_else(|| crate::fatal::out_of_memory(size))
    }

    /// Fallible [`Heap::new_binary`]: `None` when the off-heap allocation fails.
    pub fn try_new_binary(&mut self, size: usize) -> Option<(Term, *mut u8)> {
        if size <= HEAP_BIN_LIMIT {
            let (t, data) = binary::alloc_heap_binary(self, size);
            Some((t.0, data))
        } else {
            let blob = BinBlob::alloc(size)?;
            // SAFETY: fresh blob.
            let data = unsafe { (*blob).data() };
            Some((self.refc_binary_owned(blob, 0, size), data))
        }
    }

    /// Wraps an owned `RcBinary` reference (no refcount increment) into a canonical
    /// `HDR_REFC_BIN` over bytes `off..off + size` of `blob` (an `HDR_SUB_BIN` over the whole
    /// `HDR_REFC_BIN` when `off` is not 0). The bytes are named by offset, never by an address:
    /// a range outside `blob` is a defect and stops the instance.
    #[allow(clippy::not_unsafe_ptr_arg_deref)]
    pub fn refc_binary_owned(&mut self, blob: *mut BinBlob, off: usize, size: usize) -> Term {
        // SAFETY: `blob` is a live `RcBinary` whose ownership transfers to this heap.
        let full_len = unsafe { (*blob).published() };
        assert!(
            off.checked_add(size).is_some_and(|end| end <= full_len),
            "refc binary range outside its blob"
        );
        if off == 0 {
            rt_heap::make_refc_binary(self, blob, size).0
        } else {
            let orig = rt_heap::make_refc_binary(self, blob, full_len);
            rt_heap::make_sub_binary(self, orig, (off as u64) * 8, (size as u64) * 8).0
        }
    }

    /// A refc binary sharing `blob` (refcount incremented).
    ///
    /// # Safety
    /// `blob` must be live.
    pub unsafe fn refc_binary_shared(&mut self, blob: *mut BinBlob, off: usize, size: usize) -> Term {
        BinBlob::inc(blob);
        self.refc_binary_owned(blob, off, size)
    }

    /// A canonical `HDR_SUB_BIN` view of `bit_size` bits starting at byte pointer `data`
    /// inside binary `orig`.
    pub fn sub_binary(&mut self, orig: Term, data: *const u8, bit_size: usize) -> Term {
        let (root, _) = binary::unwrap_root(Eterm(orig));
        let (base, _, _) = binary::parts(root);
        let byte_off = if data.is_null() || base.is_null() {
            0
        } else {
            (data as usize).saturating_sub(base as usize)
        };
        rt_heap::make_sub_binary(self, root, (byte_off as u64) * 8, bit_size as u64).0
    }

    /// A bitstring with `bits` total bits (`bytes.len() == ceil(bits/8)`).
    pub fn bitstring(&mut self, bytes: &[u8], bits: u64) -> Term {
        let bin = self.binary(bytes);
        if whole_binary(bytes.len(), bits) {
            return bin;
        }
        rt_heap::make_sub_binary(self, Eterm(bin), 0, bits).0
    }

    /// Slices `bin` (a byte-aligned binary term) to `[pos, pos+len)`.
    pub fn slice_binary(&mut self, bin: Term, pos: usize, len: usize) -> Option<Term> {
        let t = Eterm(bin);
        if !t.is_bitstring() {
            return None;
        }
        let (base, off, bits) = binary::parts(t);
        if off % 8 != 0 || bits % 8 != 0 || pos.checked_add(len)? > (bits / 8) as usize {
            return None;
        }
        if let Some(rc) = binary::root_rc_binary(t) {
            // SAFETY: `bin` is a live refc-backed binary and `[pos, pos+len)` is in bounds.
            let start = unsafe { base.add((off / 8) as usize + pos) };
            let rc_off = unsafe { (*rc).offset_of(start, len) };
            return Some(unsafe { self.refc_binary_shared(rc, rc_off, len) });
        }
        let (root, root_off) = binary::unwrap_root(t);
        let new_off = root_off.checked_add((pos as u64).checked_mul(8)?)?;
        let new_bits = (len as u64).checked_mul(8)?;
        Some(rt_heap::make_sub_binary(self, root, new_off, new_bits).0)
    }

    /// A canonical 2-word `HDR_RESOURCE_BIN` term (takes its own reference).
    ///
    /// # Safety
    /// `res` must be a live resource.
    pub unsafe fn resource(&mut self, res: *mut ResourceHdr) -> Term {
        term::make_resource_box(self, res.cast()).0
    }

    pub fn local_ref(&mut self, words: &[u32]) -> Term {
        term::make_local_ref_words(self, words).0
    }

    pub fn ext_ref(&mut self, node: Term, creation: u32, words: &[u32]) -> Term {
        term::make_ext_ref(self, Eterm(node), creation, words).0
    }

    pub fn ext_pid(&mut self, node: Term, id: u32, serial: u32, creation: u32) -> Term {
        term::make_ext_pid(self, Eterm(node), id, serial, creation).0
    }

    pub fn ext_port(&mut self, node: Term, id: u64, creation: u32) -> Term {
        term::make_ext_port(self, Eterm(node), id, creation).0
    }

    pub fn export(&mut self, module: Term, function: Term, arity: u8) -> Term {
        rt_heap::make_export(self, Eterm(module), Eterm(function), arity as u32).0
    }

    #[allow(clippy::too_many_arguments)]
    pub fn fun(
        &mut self,
        arity: u8,
        uniq: [u8; 16],
        index: u32,
        module: Term,
        _old_index: Term,
        old_uniq: Term,
        _pid: Term,
        free: &[Term],
    ) -> Term {
        let old_uniq_u32 = int_value(old_uniq).unwrap_or(0) as u32;
        let fe = crate::program::resolve_fun_entry(
            Eterm(module),
            arity as u32,
            free.len() as u32,
            index,
            old_uniq_u32,
            uniq,
        );
        rt_heap::make_fun(self, fe, as_eterms(free)).0
    }

    /// Builds a canonical `HDR_NATIVE_RECORD` term.
    pub fn native_record(
        &mut self,
        module: Term,
        name: Term,
        exported: bool,
        fields: &[Term],
        values: &[Term],
    ) -> Term {
        record::make(
            self,
            Eterm(module),
            Eterm(name),
            exported,
            as_eterms(fields),
            as_eterms(values),
        )
        .0
    }

    /// Builds a canonical map (flat `<= 32` keys, HAMT `> 32` keys); later duplicates win
    /// unless `reject_dups`.
    pub fn map(&mut self, pairs: &[(Term, Term)], reject_dups: bool) -> Option<Term> {
        let eterm_pairs = as_eterm_pairs(pairs);
        if reject_dups {
            map::from_pairs_unique(self, eterm_pairs).map(|m| m.0)
        } else {
            Some(map::from_pairs(self, eterm_pairs).0)
        }
    }

    /// Builds a canonical map from already-sorted, de-duplicated pairs.
    pub fn map_sorted(&mut self, pairs: &[(Term, Term)]) -> Term {
        if pairs.is_empty() {
            map::empty(self).0
        } else {
            map::from_pairs(self, as_eterm_pairs(pairs)).0
        }
    }

    /// `maps:put/3`.
    pub fn map_put(&mut self, m: Term, key: Term, val: Term) -> Option<Term> {
        let mt = Eterm(m);
        if !mt.is_map() {
            return None;
        }
        Some(map::put(self, mt, Eterm(key), Eterm(val)).0)
    }

    /// `maps:remove/2`.
    pub fn map_remove(&mut self, m: Term, key: Term) -> Option<Term> {
        let mt = Eterm(m);
        if !mt.is_map() {
            return None;
        }
        Some(map::remove(self, mt, Eterm(key)).0)
    }
}

/// Builds an atom term from text (interning it).
pub fn mk_atom(name: &str) -> Term {
    atom_term(atom::atom(name))
}

// ---------------------------------------------------------------------------
// Views (thin compatibility adapter over `term::boxed_view`)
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
    /// Its entries are [`map::Entries`].
    Map,
    LocalRef,
    ExtRef {
        node: Term,
        creation: u32,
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
    let e = Eterm(t);
    if e.is_small() {
        return View::Small(e.small_value());
    }
    if e.is_cons() {
        return View::Cons(e.head().0, e.tail().0);
    }
    if e.is_boxed() {
        return match term::boxed_view(e) {
            BoxedView::Tuple(es) => View::Tuple(as_terms(es)),
            BoxedView::Float(f) => View::Float(f),
            BoxedView::Bignum { neg, limbs } => View::Big { neg, limbs },
            BoxedView::Bitstring => {
                let (base, off, bits) = binary::parts(e);
                let data = if off % 8 == 0 && !base.is_null() {
                    // SAFETY: byte-aligned bitstring offset lies within `base`.
                    unsafe { base.add((off / 8) as usize) }
                } else {
                    base
                };
                View::Binary {
                    data,
                    bits: bits as usize,
                    blob: binary::root_rc_binary(e),
                }
            }
            BoxedView::Map => View::Map,
            BoxedView::LocalRef => View::LocalRef,
            BoxedView::ExtRef { node, creation, .. } => View::ExtRef { node: node.0, creation },
            BoxedView::ExtPid {
                node,
                id,
                serial,
                creation,
            } => View::ExtPid {
                node: node.0,
                id,
                serial,
                creation,
            },
            BoxedView::ExtPort { node, id, creation } => View::ExtPort {
                node: node.0,
                id,
                creation,
            },
            BoxedView::Export {
                module,
                function,
                arity,
            } => View::Export {
                module: module.0,
                function: function.0,
                arity,
            },
            BoxedView::Fun { free, .. } => View::Fun {
                words: boxed_slice(t, 1, 1 + free.len()),
            },
            BoxedView::Resource(oh) => View::Resource(oh as *mut ResourceHdr),
            BoxedView::Record | BoxedView::Unknown(_) => View::Unknown(t),
        };
    }
    if t == NIL {
        View::Nil
    } else if t == NON_VALUE {
        View::NonValue
    } else if e.is_atom() {
        View::Atom(e.atom_id())
    } else if e.is_local_pid() {
        View::LocalPid(e.pid_id())
    } else if e.is_local_port() {
        View::LocalPort(e.port_id())
    } else {
        View::Unknown(t)
    }
}

fn whole_binary(bytes: usize, bits: u64) -> bool {
    (bytes as u64).checked_mul(8) == Some(bits)
}

#[cfg(test)]
#[test]
fn binary_bit_lengths_cross_the_32_bit_boundary() {
    let bytes = 1usize << 29;
    assert!(whole_binary(bytes, 1 << 32));
    assert!(!whole_binary(bytes, 0));
    assert!(!whole_binary(bytes, (1 << 32) - 1));
}

/// Byte data + bit size of a byte-offset-aligned bitstring term.
pub fn binary_data(t: Term) -> Option<(*const u8, u64)> {
    let e = Eterm(t);
    if !e.is_bitstring() {
        return None;
    }
    let (base, off, bits) = binary::parts(e);
    if off % 8 != 0 {
        return None;
    }
    // SAFETY: `off / 8` is within the underlying binary.
    let ptr = if base.is_null() {
        base
    } else {
        unsafe { base.add((off / 8) as usize) }
    };
    Some((ptr, bits))
}

/// Byte slice of a byte-aligned binary term.
pub fn binary_bytes<'a>(t: Term) -> Option<&'a [u8]> {
    let e = Eterm(t);
    if !e.is_bitstring() {
        return None;
    }
    binary::as_bytes(e)
}

pub fn tuple_elems<'a>(t: Term) -> Option<&'a [Term]> {
    let e = Eterm(t);
    if e.is_tuple() {
        Some(as_terms(e.tuple_elems()))
    } else {
        None
    }
}

pub fn map_get(m: Term, key: Term) -> Option<Term> {
    let e = Eterm(m);
    if !e.is_map() {
        return None;
    }
    map::get(e, Eterm(key)).map(|v| v.0)
}

pub fn float_value(t: Term) -> Option<f64> {
    let e = Eterm(t);
    if e.is_float() {
        Some(e.float_value())
    } else {
        None
    }
}

/// Integer value if it fits in `i128`.
pub fn int_value(t: Term) -> Option<i128> {
    let e = Eterm(t);
    if let Some(v) = e.as_small() {
        return Some(v as i128);
    }
    if !e.is_boxed() {
        return None;
    }
    match term::boxed_view(e) {
        BoxedView::Bignum { neg, limbs } if limbs.len() <= 2 => {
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
    Eterm(t).is_integer()
}

pub fn is_number(t: Term) -> bool {
    Eterm(t).is_number()
}

pub fn is_pid(t: Term) -> bool {
    Eterm(t).is_pid()
}

pub fn is_port(t: Term) -> bool {
    Eterm(t).is_port()
}

pub fn is_ref(t: Term) -> bool {
    let e = Eterm(t);
    e.is_ref() || matches!(e.is_boxed().then(|| term::boxed_view(e)), Some(BoxedView::Resource(_)))
}

pub fn is_fun(t: Term) -> bool {
    Eterm(t).is_fun()
}

/// Proper-list elements (`None` for improper lists). They take less room than the list, which its
/// scope has paid for.
pub fn list_to_vec(mut t: Term) -> Option<Vec<Term>> {
    let mut out = Vec::new();
    while is_list(t) {
        let (h, tl) = cons_parts(t);
        out.push(h);
        t = tl;
    }
    crate::scope::pass_wide(out.len());
    (t == NIL).then_some(out)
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
    binary::flatten_iolist(Eterm(t), out).is_ok()
}

// ---------------------------------------------------------------------------
// Term order, hashing, sizing, deep copy, formatting — SSOT delegation
// ---------------------------------------------------------------------------

/// Standard Erlang term order (`==` semantics: `1 == 1.0`).
#[inline]
pub fn compare(a: Term, b: Term) -> Ordering {
    term::cmp(Eterm(a), Eterm(b))
}

/// Exact total order (`=:=` semantics, used for map keys and set-table keys).
#[inline]
pub fn compare_exact(a: Term, b: Term) -> Ordering {
    term::cmp_exact(Eterm(a), Eterm(b))
}

#[inline]
pub fn eq_exact(a: Term, b: Term) -> bool {
    term::eq_exact(Eterm(a), Eterm(b))
}

/// Structural hash consistent with exact equality.
#[inline]
pub fn hash_exact(t: Term, salt: u64) -> u64 {
    term::hash_term(Eterm(t), salt)
}

/// Number of heap words `copy_term` needs for `t`.
#[inline]
pub fn size_words(t: Term) -> usize {
    rt_heap::size_of_term(Eterm(t))
}

/// Deep-copies `t` into `dst` using the runtime's iterative Cheney copier.
#[inline]
pub fn copy_term(t: Term, dst: &mut (impl TermAlloc + ?Sized)) -> Term {
    rt_heap::copy_term(Eterm(t), dst).0
}

/// Decimal text of a bignum magnitude.
pub fn big_to_decimal(neg: bool, limbs: &[u64]) -> String {
    let mut h = Heap::new();
    let t = h.big_from_mag(neg, limbs);
    format_term(t)
}

/// Formats a term in Erlang syntax.
#[inline]
pub fn format_term(t: Term) -> String {
    format!("{}", Eterm(t))
}

// ---------------------------------------------------------------------------
// OwnedTerm
// ---------------------------------------------------------------------------

enum OwnedBacking {
    /// Pooled runtime `HeapFrag` (uses thread-local `SMALL_POOL` + inline `FragMso` and
    /// supports zero-copy `Process::attach_frag` handoff on `ets:take`).
    Frag(rt_heap::HeapFrag),
    /// Legacy NIF `Heap` arena passed in via `OwnedTerm::from_heap` (boxed so `OwnedBacking`
    /// stays at `size_of::<HeapFrag>()`).
    Arena(Box<Heap>),
    Shared(Box<Shared>),
}

/// A self-contained term living in its own off-heap storage (for ETS objects,
/// `persistent_term`, messages and dist payloads).
pub struct OwnedTerm {
    backing: OwnedBacking,
    root: Term,
}

// SAFETY: an `OwnedTerm` is immutable after construction; shared off-heap data is atomically refcounted.
unsafe impl Send for OwnedTerm {}
unsafe impl Sync for OwnedTerm {}

/// The backing is shared only while an ETS search runs without the
/// shard guard. Keep the indirection out of the size of ordinary rows.
/// The row owns the only lasting strong reference to the key identity.
struct Shared {
    storage: Arc<OwnedTerm>,
    identity: Option<Arc<AtomicU64>>,
}

/// Neither a borrow of a slot nor a saved position. The tuple stays
/// immutable until the last pin on this particular version is gone.
pub(crate) struct RowPin {
    storage: Arc<OwnedTerm>,
    identity: Weak<AtomicU64>,
}

impl RowPin {
    /// Only under the same table's guard. An equal replacement can move
    /// the key to new storage. A detached key has no current word.
    pub(crate) fn current_key(&self) -> Option<Term> {
        self.identity.upgrade().map(|id| id.load(std::sync::atomic::Ordering::Relaxed))
    }

    pub(crate) fn term(&self) -> Term {
        self.storage.term()
    }

    pub(crate) fn release(self) -> Option<OwnedTerm> {
        Arc::into_inner(self.storage)
    }
}

impl OwnedTerm {
    fn share(&mut self, identity: Arc<AtomicU64>) {
        assert!(matches!(self.backing, OwnedBacking::Frag(_)));
        let backing = core::mem::replace(&mut self.backing, OwnedBacking::Frag(rt_heap::HeapFrag::new()));
        self.backing = OwnedBacking::Shared(Box::new(Shared {
            storage: Arc::new(OwnedTerm { backing, root: self.root }),
            identity: Some(identity),
        }));
    }

    /// The write guard protects both this transition and changes to
    /// the word for an equivalent key.
    pub(crate) fn pin(&mut self, key: Term) -> RowPin {
        if !matches!(self.backing, OwnedBacking::Shared(_)) {
            self.share(Arc::new(AtomicU64::new(key)));
        }
        let OwnedBacking::Shared(shared) = &self.backing else { unreachable!() };
        RowPin {
            storage: shared.storage.clone(),
            identity: Arc::downgrade(shared.identity.as_ref().unwrap()),
        }
    }

    #[inline]
    pub(crate) fn bound_to(&self, pin: &RowPin) -> bool {
        matches!(&self.backing, OwnedBacking::Shared(shared)
            if shared.identity.as_ref().is_some_and(|id| pin.identity.ptr_eq(&Arc::downgrade(id))))
    }

    #[inline]
    pub(crate) fn is_shared(&self) -> bool {
        matches!(self.backing, OwnedBacking::Shared(_))
    }

    #[inline]
    pub(crate) fn unbind(&mut self) {
        if let OwnedBacking::Shared(shared) = &mut self.backing {
            shared.identity = None;
        }
    }

    #[inline]
    pub(crate) fn replaced_by(&mut self, other: &mut Self, key: Term) {
        if let OwnedBacking::Shared(shared) = &mut self.backing {
            if let Some(id) = shared.identity.take() {
                if Arc::weak_count(&id) != 0 {
                    id.store(key, std::sync::atomic::Ordering::Relaxed);
                    other.share(id);
                }
            }
        }
    }

    #[inline]
    pub(crate) fn retire(self) -> Option<Self> {
        match self.backing {
            OwnedBacking::Shared(shared) => Arc::into_inner(shared.storage),
            _ => Some(self),
        }
    }
}

impl OwnedTerm {
    /// A tuple of immediate fields already describes its entire copy.
    /// Copying the header and fields once also gives literal rows mutable storage.
    #[inline]
    pub(crate) fn copy_row(t: Term) -> Self {
        Self::immediate_row(Eterm(t).tuple_elems()).unwrap_or_else(|| Self::new(t))
    }

    #[inline]
    fn immediate_row(fields: &[Eterm]) -> Option<Self> {
        if fields.len() <= 8 && fields.iter().all(|v| v.is_immed()) {
            let mut frag = rt_heap::HeapFrag::with_capacity(fields.len() + 1);
            let root = rt_heap::make_tuple(&mut frag, fields).0;
            Some(Self { backing: OwnedBacking::Frag(frag), root })
        } else {
            None
        }
    }

    pub fn new(t: Term) -> Self {
        let e = Eterm(t);
        // If `t` is a read-only literal tuple (e.g. inserted into ETS), clone the root tuple
        // onto `self.backing` so in-place `set_tuple_immediate` (`ets:update_counter`) never
        // writes to `.rodata`.
        if e.is_tuple() && rt_heap::is_literal(e.ptr_addr()) {
            let elems = e.tuple_elems();
            let mut frag = rt_heap::HeapFrag::with_capacity(1 + elems.len());
            let root = rt_heap::make_tuple(&mut frag, elems).0;
            return OwnedTerm {
                backing: OwnedBacking::Frag(frag),
                root,
            };
        }
        let Some(size) = rt_heap::copy_words(e) else {
            let mut frag = rt_heap::HeapFrag::new();
            let root = rt_heap::stub(e, &mut frag).0;
            return OwnedTerm { backing: OwnedBacking::Frag(frag), root };
        };
        let mut frag = rt_heap::HeapFrag::with_capacity(size);
        let root = rt_heap::copy_sized_term(e, &mut frag, size).0;
        OwnedTerm {
            backing: OwnedBacking::Frag(frag),
            root,
        }
    }

    /// Copies `elems` directly into a single fresh `HeapFrag` root tuple (one allocation,
    /// one copy per element, never pointing into `.rodata`).
    pub fn from_tuple_elems(elems: &[Term]) -> Self {
        if let Some(row) = Self::immediate_row(as_eterms(elems)) {
            return row;
        }
        let mut size = 1 + elems.len();
        for &e in elems {
            size += size_words(e);
        }
        let mut frag = rt_heap::HeapFrag::with_capacity(size);
        let mut stack = [Eterm::NIL; 8];
        let root = if elems.len() <= stack.len() {
            for (dst, &e) in stack[..elems.len()].iter_mut().zip(elems) {
                *dst = rt_heap::copy_term(Eterm(e), &mut frag);
            }
            rt_heap::make_tuple(&mut frag, &stack[..elems.len()]).0
        } else {
            let mut copied = Vec::with_capacity(elems.len());
            for &e in elems {
                copied.push(rt_heap::copy_term(Eterm(e), &mut frag));
            }
            rt_heap::make_tuple(&mut frag, &copied).0
        };
        OwnedTerm {
            backing: OwnedBacking::Frag(frag),
            root,
        }
    }

    /// The completed tuple and every nonliteral it points to belong to this fragment.
    pub(crate) fn from_fragment(frag: rt_heap::HeapFrag, root: Eterm) -> Self {
        Self { backing: OwnedBacking::Frag(frag), root: root.0 }
    }

    /// Wraps an existing heap whose terms include `root` (no copy).
    pub fn from_heap(heap: Heap, root: Term) -> Self {
        OwnedTerm {
            backing: OwnedBacking::Arena(Box::new(heap)),
            root,
        }
    }

    #[inline]
    pub fn term(&self) -> Term {
        self.root
    }

    #[inline]
    pub(crate) fn small_drop(&self) -> bool {
        matches!(&self.backing, OwnedBacking::Frag(frag) if frag.small_drop())
    }

    #[inline]
    pub(crate) fn clear_small(&mut self, batch: Option<&mut rt_heap::SmallReturns>) -> bool {
        if let OwnedBacking::Frag(frag) = &mut self.backing {
            if frag.clear_small(batch) {
                self.root = Eterm::NIL.0;
                return true;
            }
        }
        false
    }

    /// Extracts the underlying `HeapFrag` for zero-copy handoff into `Process::attach_frag`.
    /// Returns `Err((heap, root))` only for terms constructed via `OwnedTerm::from_heap`.
    #[inline]
    pub(crate) fn into_frag(self) -> Result<(rt_heap::HeapFrag, Term), (Heap, Term)> {
        match self.backing {
            OwnedBacking::Frag(frag) => Ok((frag, self.root)),
            OwnedBacking::Arena(heap) => Err((*heap, self.root)),
            OwnedBacking::Shared(_) => unreachable!("shared rows cannot be attached"),
        }
    }

    /// Capacity in 64-bit words of the backing off-heap storage (for `Frag`, pooled `Block`
    /// capacity rounds small allocations `<= 256` words up to power-of-two min 4 words).
    pub fn heap_words(&self) -> usize {
        match &self.backing {
            OwnedBacking::Frag(frag) => frag.allocated_bytes() / 8,
            OwnedBacking::Shared(shared) => shared.storage.heap_words(),
            OwnedBacking::Arena(heap) => heap.capacity_words(),
        }
    }

    /// Words the term takes.
    pub(crate) fn used_words(&self) -> usize {
        match &self.backing {
            OwnedBacking::Frag(frag) => frag.used_words(),
            OwnedBacking::Shared(shared) => shared.storage.used_words(),
            OwnedBacking::Arena(heap) => heap.capacity_words(),
        }
    }

    /// Element `i` (0-based) of the root tuple, if the root is a tuple that long.
    #[inline]
    pub fn tuple_elem(&self, i: usize) -> Option<Term> {
        tuple_elems(self.root).and_then(|e| e.get(i).copied())
    }

    /// Overwrites element `i` (0-based) of the root tuple in place with the immediate `v`
    /// (ETS `update_counter` / `update_element` on small integers and atoms: no copy, no
    /// allocation). Returns `false`, changing nothing, when the root is not a tuple with
    /// an element `i` or `v` is not an immediate.
    pub fn set_tuple_immediate(&mut self, i: usize, v: Term) -> bool {
        if self.is_shared() || is_list(v) || is_boxed(v) || self.tuple_elem(i).is_none() {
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
    debug_assert!(matches!(tuple_elems(t), Some(e) if i < e.len()));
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
