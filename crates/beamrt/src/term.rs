//! 64-bit tagged `Eterm` runtime representation matching `beamc_core::abi` bit-for-bit,
//! plus the heap object layouts, the Erlang total term order and exact equality.
//!
//! # Heap object layouts (boxed: `ptr = term - 2`, `ptr[0]` = header)
//!
//! Every header is `abi::make_header(subtag, arity)` where `arity` is the number of payload
//! words that follow the header, so an object always occupies `1 + arity` words. This lets
//! the GC copy any boxed object with a single `memcpy` and then scan it per subtag.
//!
//! | subtag | payload (word index after header) | GC-scanned words |
//! |---|---|---|
//! | `HDR_TUPLE` | `e0 .. e(n-1)` | all |
//! | `HDR_BIGNUM_POS/NEG` | little-endian `u64` magnitude limbs (normalized, never fits a small) | none |
//! | `HDR_FLOAT` | `f64` bits | none |
//! | `HDR_REF` | `[0] = unique id`, `[1] = owner pid id` (0 = none; non-zero = alias-capable) | none |
//! | `HDR_FUN` | `[0] = *const FunEntry` (raw), `[1..] = free variables`, and last an [`UnknownFun`] in a heap binary if the program does not have the fun | `[1..]` |
//! | `HDR_EXPORT` | `[0] = module atom`, `[1] = function atom`, `[2] = arity small` | all |
//! | `HDR_REFC_BIN` | `[0] = byte size` (raw), `[1] = *const RcBinary` (raw) | none (MSO list) |
//! | `HDR_RESOURCE_BIN` | `[0] = *const OffHeapHeader` (raw), `[1] = aux` (raw) | none (MSO list) |
//! | `HDR_HEAP_BIN` | `[0] = bit size` (raw; runtime-built ones are <= 64 bytes, beamc literals may be larger), `[1..] = bytes` | none |
//! | `HDR_SUB_BIN` | `[0] = bit size`, `[1] = bit offset` (raw), `[2] = orig heap/refc binary term` | `[2]` |
//! | `HDR_MAP` | `[0] = meta small` (`(x << 2) | kind`), rest see `map.rs` | all |
//! | `HDR_NATIVE_RECORD` | `[0] = module atom`, `[1] = name atom`, `[2..2+n] = field atoms`, `[2+n..2+2n] = values` (beamc literal layout) | all |
//! | `HDR_EXT_PID/PORT` | `[0] = node atom`, `[1] = id small/bignum` (pid packs `serial<<32\|id`), `[2] = creation small` | all |
//! | `HDR_EXT_REF` | `[0] = node atom`, `[1] = creation small`, `[2..] = id words as smalls` | all |
//!
//! Cons cells are two words `[car, cdr]`, `term = ptr | 1`.

use crate::atom;
use crate::scope::{self, Free, Meter, Walk};
use beamc_core::abi;
use core::cmp::Ordering;
use core::fmt;
use core::mem::MaybeUninit;
use std::borrow::Cow;
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Eterm(pub u64);

/// Static descriptor of a compiled closure (`make_fun`), referenced raw from `HDR_FUN` objects.
#[repr(C)]
#[derive(Debug)]
pub struct FunEntry {
    /// Boxed entry: `extern "C" fn(*mut ProcessCtx) -> u64`; arguments in `x_regs[0..arity]`,
    /// free variables in `x_regs[arity..arity + num_free]`.
    pub code: crate::abi_slot::AbiUsize,
    /// Module atom term.
    pub module: u64,
    /// Lifted lambda function-name atom term.
    pub name: u64,
    /// User-visible arity.
    pub arity: u32,
    pub num_free: u32,
    pub index: u32,
    pub uniq: u32,
}

/// `num_free` of the descriptors that the cells of funs the program does not have point to
/// (`heap::unknown_entry`): what the fun is is behind its free variables, in an [`UnknownFun`].
pub(crate) const NUM_FREE_UNKNOWN: u32 = u32::MAX;

/// A fun that the program does not have, as it was read from the external term format: no code, and
/// the 16-byte `uniq` it came with. Each fun has its own on the heap, which goes when the fun goes.
#[repr(C)]
#[derive(Debug)]
pub struct UnknownFun {
    pub entry: FunEntry,
    pub uniq: [u8; 16],
}

// It is kept as the bytes of a heap binary.
const _: () = assert!(
    size_of::<UnknownFun>() == size_of::<FunEntry>() + 16
        && size_of::<UnknownFun>() <= HEAP_BIN_LIMIT
        && align_of::<UnknownFun>() <= 8
);

/// Which function a local fun is of.
#[derive(Clone, Copy, Debug)]
pub enum FunId<'a> {
    Known(&'static FunEntry),
    Unknown(&'a UnknownFun),
}

impl<'a> FunId<'a> {
    #[inline]
    pub fn entry(self) -> &'a FunEntry {
        match self {
            Self::Known(entry) => entry,
            Self::Unknown(fun) => &fun.entry,
        }
    }

    /// The 16-byte `uniq` of the external term format.
    pub(crate) fn uniq16(self) -> [u8; 16] {
        match self {
            Self::Known(entry) => crate::program::fun_entry_uniq16(entry),
            Self::Unknown(fun) => fun.uniq,
        }
    }
}

/// Which function the local fun `t` (`HDR_FUN`) is of, and its free variables.
#[inline]
pub fn fun_view<'a>(t: Eterm) -> (FunId<'a>, &'a [Eterm]) {
    debug_assert!(t.subtag() == abi::HDR_FUN);
    // SAFETY: the first word of such a cell is a descriptor that is never freed, the others are terms.
    let (entry, rest) = unsafe {
        let rest = core::slice::from_raw_parts(t.boxed_ptr().add(2) as *const Eterm, t.arity() - 1);
        (&*(t.word(0) as *const FunEntry), rest)
    };
    if entry.num_free != NUM_FREE_UNKNOWN {
        return (FunId::Known(entry), rest);
    }
    let (fun, free) = rest.split_last().expect("what the fun is");
    // SAFETY: `heap::make_unknown_fun` wrote it into this heap binary, whose data is in whole words.
    let fun = unsafe { &*(fun.boxed_ptr().add(beamc_core::abi_names::term_layout::HEAP_BIN_DATA) as *const UnknownFun) };
    (FunId::Unknown(fun), free)
}

impl FunEntry {
    #[inline(always)]
    pub(crate) fn code(&self) -> usize {
        crate::abi_slot::unpack(&self.code)
    }
}

const _: () = assert!(
    core::mem::offset_of!(FunEntry, arity)
        == beamc_core::abi_names::term_layout::FUN_ENTRY_ARITY_OFFSET as usize
);

/// The local closure header and its payload offsets from a tagged pointer.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) mod local_fun_layout {
    use beamc_core::abi;
    use beamc_core::abi_names::term_layout::LOCAL_FUN_ENTRY;

    pub const SUBTAG: u64 = abi::HDR_FUN;
    pub const SUBTAG_MASK: u64 = abi::HDR_SUBTAG_MASK;
    pub const ARITY_SHIFT: u32 = abi::HDR_ARITY_SHIFT;
    pub const ENTRY: usize = LOCAL_FUN_ENTRY * core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    pub const CAPTURES: usize = ENTRY + core::mem::size_of::<u64>();
}

/// The external export fun header and its payload offsets from a tagged pointer.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) mod export_fun_layout {
    use beamc_core::abi;

    pub const SUBTAG: u64 = abi::HDR_EXPORT;
    pub const ARITY: u64 = 3;
    pub const MODULE: usize = core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    pub const FUNCTION: usize = 2 * core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    pub const ARITY_TERM: usize = 3 * core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
}

/// Header of every off-heap reference-counted object (refc binaries, NIF resources).
/// Placed first in the object so the GC can release any of them uniformly.
#[repr(C)]
pub struct OffHeapHeader {
    pub refc: crate::abi_slot::AbiSlot<core::sync::atomic::AtomicUsize>,
    /// Called once when `refc` drops to zero.
    pub destroy: crate::abi_slot::AbiSlot<unsafe fn(*mut OffHeapHeader)>,
}

impl OffHeapHeader {
    pub(crate) const fn new(destroy: unsafe fn(*mut Self)) -> Self {
        Self {
            refc: crate::abi_slot::pack(core::sync::atomic::AtomicUsize::new(1)),
            destroy: crate::abi_slot::pack(destroy),
        }
    }

    #[inline(always)]
    pub(crate) fn refc(&self) -> &core::sync::atomic::AtomicUsize {
        crate::abi_slot::as_ref(&self.refc)
    }

    #[inline(always)]
    pub(crate) unsafe fn destroy(ptr: *mut Self) {
        let destroy = crate::abi_slot::unpack(&(*ptr).destroy);
        destroy(ptr);
    }
}

/// Erlang term-order classes (`number < atom < reference < fun < port < pid < tuple <
/// record < map < [] < [_|_] < bitstring`, EEP 79 for native records).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TermClass {
    Number,
    Atom,
    Ref,
    Fun,
    Port,
    Pid,
    Tuple,
    Record,
    Map,
    Nil,
    List,
    Bitstring,
}

pub const MAX_SMALL: i64 = (1i64 << 59) - 1;
pub const MIN_SMALL: i64 = -(1i64 << 59);
/// Heap binaries hold at most this many bytes; larger ones are refc binaries.
pub const HEAP_BIN_LIMIT: usize = 64;

#[inline]
pub const fn header(subtag: u64, arity: usize) -> u64 {
    abi::make_header(subtag, arity as u64)
}
pub(crate) const TUPLE_2_HEADER: u64 = header(abi::HDR_TUPLE, 2);

/// Canonical boxed-term layout constants for the process-stack `beamrt_bif_cmp_thunk` fast path.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) mod cmp_fast_layout {
    use super::header;
    use beamc_core::abi;
    use beamc_core::abi_names::term_layout::{
        HEAP_BIN_DATA, MATCH_CTX_FLAG, MATCH_CTX_FLAG_BIT, RC_BINARY_DATA_OFFSET, REFC_BIN_BLOB,
        SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE,
    };

    pub const SUBTAG_MASK: u64 = abi::HDR_SUBTAG_MASK;
    pub const REF_SUBTAG: u64 = abi::HDR_REF;
    pub const REFC_BIN_SUBTAG: u64 = abi::HDR_REFC_BIN;
    pub const HEAP_BIN_SUBTAG: u64 = abi::HDR_HEAP_BIN;
    pub const SUB_BIN_SUBTAG: u64 = abi::HDR_SUB_BIN;
    pub const HEAP_BIN_OFF: u64 = abi::HDR_HEAP_BIN - abi::HDR_REFC_BIN;
    pub const BIN_SUBTAG_SPAN: u64 = abi::HDR_SUB_BIN - abi::HDR_REFC_BIN;
    pub const REF_2_HEADER: u64 = header(abi::HDR_REF, 2);
    pub(crate) use super::TUPLE_2_HEADER;
    pub const FIRST_WORD: usize =
        core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    /// Word 0 of `HDR_REFC_BIN`: raw **byte** length (always byte-aligned).
    pub const REFC_BIN_BYTE_LEN_OFF: usize = FIRST_WORD;
    /// Word 0 of `HDR_HEAP_BIN` and `HDR_SUB_BIN`: raw **bit** length.
    pub const BIN_BIT_LEN_OFF: usize = FIRST_WORD;
    pub const HEAP_BIN_DATA_OFF: usize =
        HEAP_BIN_DATA * core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    pub const REFC_BIN_BLOB_OFF: usize =
        REFC_BIN_BLOB * core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    pub const SUB_BIN_OFFSET_OFF: usize =
        SUB_BIN_OFFSET * core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    pub const SUB_BIN_ORIG_OFF: usize =
        SUB_BIN_ORIG * core::mem::size_of::<u64>() - abi::TAG_PRIMARY_BOXED as usize;
    pub const RC_BINARY_DATA_OFF: usize = RC_BINARY_DATA_OFFSET as usize;
    #[cfg(target_arch = "x86_64")]
    pub const MATCH_CTX_BIT: u8 = MATCH_CTX_FLAG_BIT;
    #[cfg(target_arch = "aarch64")]
    pub const MATCH_CTX_CLEAR_MASK: u64 = !MATCH_CTX_FLAG;

    const _: () = {
        assert!(abi::TAG_SMALL == abi::TAG_SMALL_MASK);
        assert!(abi::HDR_REFC_BIN + HEAP_BIN_OFF == abi::HDR_HEAP_BIN);
        assert!(abi::HDR_HEAP_BIN + HEAP_BIN_OFF == abi::HDR_SUB_BIN);
        assert!(SUB_BIN_SIZE == 1);
        assert!(SUB_BIN_OFFSET == 2);
        assert!(SUB_BIN_ORIG == 3);
        assert!(HEAP_BIN_DATA == 2);
        assert!(REFC_BIN_BLOB == 2);
        assert!(MATCH_CTX_FLAG == (1u64 << MATCH_CTX_FLAG_BIT));
    };

    #[cfg(test)]
    pub const EXT_REF_3_HEADER: u64 = header(abi::HDR_EXT_REF, 3);
    #[cfg(test)]
    pub const TUPLE_3_HEADER: u64 = header(abi::HDR_TUPLE, 3);
    #[cfg(test)]
    pub const fn heap_bin_header(words: usize) -> u64 {
        header(abi::HDR_HEAP_BIN, 1 + words)
    }
}

#[inline]
pub const fn header_subtag(h: u64) -> u64 {
    h & abi::HDR_SUBTAG_MASK
}
#[inline]
pub const fn header_arity(h: u64) -> usize {
    (h >> abi::HDR_ARITY_SHIFT) as usize
}
#[inline]
pub const fn is_header_word(w: u64) -> bool {
    w & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_HEADER
}

// `proofs/BeamcProofs/Spec/Value.lean` models a local pid word as `(n << IMMED2_SHIFT) |
// TAG_PID` and `Spec/ValueAbi.lean` ties only the constants to `beamc_core::abi`; these
// assertions tie the assembly formula of `from_pid` / `from_port` to the same constants.
const _: () = assert!(Eterm::from_pid(1).0 == (1 << abi::IMMED2_SHIFT) | abi::TAG_PID);
const _: () = assert!(Eterm::from_port(1).0 == (1 << abi::IMMED2_SHIFT) | abi::TAG_PORT);

impl Eterm {
    pub const NIL: Self = Self(abi::TERM_NIL);
    pub const THE_NON_VALUE: Self = Self(abi::TERM_THE_NON_VALUE);
    pub const FALSE: Self = Self::from_atom(abi::ATOM_FALSE);
    pub const TRUE: Self = Self::from_atom(abi::ATOM_TRUE);
    pub const OK: Self = Self::from_atom(abi::ATOM_OK);
    pub const ERROR: Self = Self::from_atom(abi::ATOM_ERROR);
    pub const UNDEFINED: Self = Self::from_atom(abi::ATOM_UNDEFINED);
    pub const NORMAL: Self = Self::from_atom(abi::ATOM_NORMAL);
    pub const KILL: Self = Self::from_atom(abi::ATOM_KILL);
    pub const KILLED: Self = Self::from_atom(abi::ATOM_KILLED);
    pub const BADARG: Self = Self::from_atom(abi::ATOM_BADARG);
    pub const BADARITH: Self = Self::from_atom(abi::ATOM_BADARITH);
    pub const SYSTEM_LIMIT: Self = Self::from_atom(abi::ATOM_SYSTEM_LIMIT);

    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }

    // ---- small integers ----
    #[inline]
    pub const fn from_small(val: i64) -> Option<Self> {
        match abi::encode_small(val) {
            Some(bits) => Some(Self(bits)),
            None => None,
        }
    }
    /// Caller guarantees `MIN_SMALL <= val <= MAX_SMALL`.
    #[inline]
    pub const fn small(val: i64) -> Self {
        Self(((val as u64) << abi::SMALL_SHIFT) | abi::TAG_SMALL)
    }
    #[inline]
    pub const fn is_small(self) -> bool {
        (self.0 & abi::TAG_SMALL_MASK) == abi::TAG_SMALL
    }
    #[inline]
    pub const fn as_small(self) -> Option<i64> {
        if self.is_small() {
            Some((self.0 as i64) >> abi::SMALL_SHIFT)
        } else {
            None
        }
    }
    #[inline]
    pub const fn small_value(self) -> i64 {
        (self.0 as i64) >> abi::SMALL_SHIFT
    }

    // ---- immediates ----
    #[inline]
    pub const fn from_atom(atom_id: u32) -> Self {
        Self(abi::encode_atom(atom_id))
    }
    #[inline]
    pub const fn is_atom(self) -> bool {
        (self.0 & abi::TAG_IMMED2_MASK) == abi::TAG_ATOM
    }
    #[inline]
    pub const fn atom_id(self) -> u32 {
        (self.0 >> abi::IMMED2_SHIFT) as u32
    }
    #[inline]
    pub const fn from_bool(b: bool) -> Self {
        if b {
            Self::TRUE
        } else {
            Self::FALSE
        }
    }
    #[inline]
    pub const fn is_boolean(self) -> bool {
        self.0 == Self::TRUE.0 || self.0 == Self::FALSE.0
    }
    #[inline]
    pub const fn from_pid(id: u64) -> Self {
        Self((id << abi::IMMED2_SHIFT) | abi::TAG_PID)
    }
    #[inline]
    pub const fn is_local_pid(self) -> bool {
        (self.0 & abi::TAG_IMMED2_MASK) == abi::TAG_PID
    }
    #[inline]
    pub const fn pid_id(self) -> u64 {
        self.0 >> abi::IMMED2_SHIFT
    }
    #[inline]
    pub const fn from_port(id: u64) -> Self {
        Self((id << abi::IMMED2_SHIFT) | abi::TAG_PORT)
    }
    #[inline]
    pub const fn is_local_port(self) -> bool {
        (self.0 & abi::TAG_IMMED2_MASK) == abi::TAG_PORT
    }
    #[inline]
    pub const fn port_id(self) -> u64 {
        self.0 >> abi::IMMED2_SHIFT
    }
    #[inline]
    pub const fn is_nil(self) -> bool {
        self.0 == abi::TERM_NIL
    }
    #[inline]
    pub const fn is_non_value(self) -> bool {
        self.0 == abi::TERM_THE_NON_VALUE
    }
    #[inline]
    pub const fn is_immed(self) -> bool {
        self.0 & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_IMMED
    }

    /// Immediate terms whose exact equality is fully determined by their tagged word.
    /// Local pids and ports can also have an equivalent boxed encoding.
    #[inline]
    pub(crate) const fn is_word_only_immed(self) -> bool {
        self.is_immed() && !self.is_local_pid() && !self.is_local_port()
    }

    // ---- pointers ----
    #[inline]
    pub const fn is_cons(self) -> bool {
        self.0 & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_LIST
    }
    #[inline]
    pub const fn is_list(self) -> bool {
        self.is_cons() || self.is_nil()
    }
    #[inline]
    pub const fn is_boxed(self) -> bool {
        self.0 & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_BOXED
    }
    #[inline]
    pub fn make_cons(ptr: *const u64) -> Self {
        Self(ptr as u64 | abi::TAG_PRIMARY_LIST)
    }
    #[inline]
    pub fn make_boxed(ptr: *const u64) -> Self {
        Self(ptr as u64 | abi::TAG_PRIMARY_BOXED)
    }
    #[inline]
    pub const fn cons_ptr(self) -> *mut u64 {
        (self.0 - abi::TAG_PRIMARY_LIST) as *mut u64
    }
    #[inline]
    pub const fn boxed_ptr(self) -> *mut u64 {
        (self.0 - abi::TAG_PRIMARY_BOXED) as *mut u64
    }
    /// Heap address of the object (cons or boxed); 0 for immediates.
    #[inline]
    pub fn ptr_addr(self) -> usize {
        if self.is_cons() {
            self.cons_ptr() as usize
        } else if self.is_boxed() {
            self.boxed_ptr() as usize
        } else {
            0
        }
    }

    // Safety model: an `Eterm` reaching these accessors is a well-formed term whose heap
    // pointers are valid (runtime invariant upheld by codegen and the GC).
    #[inline]
    pub fn head(self) -> Eterm {
        debug_assert!(self.is_cons());
        unsafe { Eterm(*self.cons_ptr()) }
    }
    #[inline]
    pub fn tail(self) -> Eterm {
        debug_assert!(self.is_cons());
        unsafe { Eterm(*self.cons_ptr().add(1)) }
    }
    #[inline]
    pub fn header(self) -> u64 {
        debug_assert!(self.is_boxed());
        unsafe { *self.boxed_ptr() }
    }
    #[inline]
    pub fn subtag(self) -> u64 {
        header_subtag(self.header())
    }
    #[inline]
    pub fn arity(self) -> usize {
        header_arity(self.header())
    }
    /// Payload word `i` (0-based, after the header).
    #[inline]
    pub fn word(self, i: usize) -> u64 {
        unsafe { *self.boxed_ptr().add(1 + i) }
    }
    #[inline]
    pub fn word_term(self, i: usize) -> Eterm {
        Eterm(self.word(i))
    }
    #[inline]
    pub fn payload(self) -> &'static [u64] {
        unsafe { core::slice::from_raw_parts(self.boxed_ptr().add(1), self.arity()) }
    }
    #[inline]
    fn has_subtag(self, st: u64) -> bool {
        self.is_boxed() && self.subtag() == st
    }

    pub fn is_tuple(self) -> bool {
        self.has_subtag(abi::HDR_TUPLE)
    }
    pub fn tuple_elems(self) -> &'static [Eterm] {
        debug_assert!(self.is_tuple());
        unsafe {
            core::slice::from_raw_parts(self.boxed_ptr().add(1) as *const Eterm, self.arity())
        }
    }
    pub fn is_float(self) -> bool {
        self.has_subtag(abi::HDR_FLOAT)
    }
    pub fn float_value(self) -> f64 {
        f64::from_bits(self.word(0))
    }
    pub fn is_bignum(self) -> bool {
        self.is_boxed() && matches!(self.subtag(), abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG)
    }
    pub fn is_integer(self) -> bool {
        self.is_small() || self.is_bignum()
    }
    pub fn is_number(self) -> bool {
        self.is_small()
            || (self.is_boxed()
                && matches!(
                    self.subtag(),
                    abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG | abi::HDR_FLOAT
                ))
    }
    pub fn is_ref(self) -> bool {
        self.is_boxed()
            && matches!(
                self.subtag(),
                abi::HDR_REF | abi::HDR_EXT_REF | abi::HDR_RESOURCE_BIN
            )
    }
    pub fn is_local_ref(self) -> bool {
        self.has_subtag(abi::HDR_REF)
    }
    pub(crate) fn resource_ref(self) -> Option<*mut crate::nif::resource::ResourceHdr> {
        self.has_subtag(abi::HDR_RESOURCE_BIN)
            .then(|| self.word(0) as *mut _)
    }
    pub fn is_fun(self) -> bool {
        self.is_boxed() && matches!(self.subtag(), abi::HDR_FUN | abi::HDR_EXPORT)
    }
    pub fn is_map(self) -> bool {
        self.has_subtag(abi::HDR_MAP)
    }
    pub fn is_record(self) -> bool {
        self.has_subtag(abi::HDR_NATIVE_RECORD)
    }
    /// Decodes a nonnegative integer representable as one machine word.
    pub(crate) fn unsigned_u64(self) -> Option<u64> {
        if let Some(value) = self.as_small() {
            u64::try_from(value).ok()
        } else if self.is_boxed() && self.subtag() == abi::HDR_BIGNUM_POS && self.arity() == 1 {
            Some(self.word(0))
        } else {
            None
        }
    }

    pub fn is_pid(self) -> bool {
        self.is_local_pid() || self.has_subtag(abi::HDR_EXT_PID)
    }
    pub fn is_port(self) -> bool {
        self.is_local_port() || self.has_subtag(abi::HDR_EXT_PORT)
    }
    pub(crate) fn is_match_ctx(self) -> bool {
        use beamc_core::abi_names::term_layout::{MATCH_CTX_FLAG, SUB_BIN_OFFSET};
        self.is_boxed()
            && self.subtag() == abi::HDR_SUB_BIN
            && self.word(SUB_BIN_OFFSET - 1) & MATCH_CTX_FLAG != 0
    }
    pub fn is_bitstring(self) -> bool {
        self.is_boxed()
            && matches!(
                self.subtag(),
                abi::HDR_HEAP_BIN | abi::HDR_REFC_BIN | abi::HDR_SUB_BIN
            )
    }
    pub fn is_binary(self) -> bool {
        self.is_bitstring() && crate::binary::bit_size(self).is_multiple_of(8)
    }

    /// Term-order class of this term.
    pub fn class(self) -> TermClass {
        if self.is_small() {
            return TermClass::Number;
        }
        match self.0 & abi::TAG_PRIMARY_MASK {
            abi::TAG_PRIMARY_LIST => TermClass::List,
            abi::TAG_PRIMARY_BOXED => match self.subtag() {
                abi::HDR_TUPLE => TermClass::Tuple,
                abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG | abi::HDR_FLOAT => TermClass::Number,
                abi::HDR_REF | abi::HDR_EXT_REF | abi::HDR_RESOURCE_BIN => TermClass::Ref,
                abi::HDR_FUN | abi::HDR_EXPORT => TermClass::Fun,
                abi::HDR_REFC_BIN | abi::HDR_HEAP_BIN | abi::HDR_SUB_BIN => TermClass::Bitstring,
                abi::HDR_MAP => TermClass::Map,
                abi::HDR_NATIVE_RECORD => TermClass::Record,
                abi::HDR_EXT_PID => TermClass::Pid,
                _ => TermClass::Port,
            },
            _ => match self.0 & abi::TAG_IMMED2_MASK {
                abi::TAG_ATOM => TermClass::Atom,
                abi::TAG_PID => TermClass::Pid,
                abi::TAG_PORT => TermClass::Port,
                _ => TermClass::Nil,
            },
        }
    }

    /// Iterates a proper or improper list's elements (stops at the first non-cons tail).
    pub fn list_iter(self) -> ListIter {
        ListIter { cur: self }
    }

    /// The elements of a proper list, `None` if improper.
    pub fn proper_list(self) -> Option<ListIter> {
        self.proper_list_len().map(|_| self.list_iter())
    }

    /// Length of a proper list, `None` if improper.
    pub fn proper_list_len(self) -> Option<usize> {
        let mut n = 0usize;
        let mut t = self;
        while t.is_cons() {
            n += 1;
            t = t.tail();
        }
        scope::pass_wide(n);
        if t.is_nil() {
            Some(n)
        } else {
            None
        }
    }
}

#[derive(Clone)]
pub struct ListIter {
    pub cur: Eterm,
}
impl Iterator for ListIter {
    type Item = Eterm;
    fn next(&mut self) -> Option<Eterm> {
        if self.cur.is_cons() {
            let h = self.cur.head();
            self.cur = self.cur.tail();
            Some(h)
        } else {
            None
        }
    }
}

// ------------------------------------------------------------------------------------------
// Canonical boxed layout helpers (SSOT for nif/heap, nif_bridge, dist/etf)
// ------------------------------------------------------------------------------------------

/// Decoded shape of a boxed term, borrowing the term's heap.
/// Single source of truth for inspecting boxed headers outside the core layout modules.
#[derive(Debug, Clone, Copy)]
pub enum BoxedView<'a> {
    Tuple(&'a [Eterm]),
    Float(f64),
    Bignum {
        neg: bool,
        limbs: &'a [u64],
    },
    Bitstring,
    Map,
    Record,
    LocalRef,
    ExtRef {
        node: Eterm,
        creation: u32,
        words: [u32; 5],
        len: usize,
    },
    ExtPid {
        node: Eterm,
        id: u32,
        serial: u32,
        creation: u32,
    },
    ExtPort {
        node: Eterm,
        id: u64,
        creation: u32,
    },
    Export {
        module: Eterm,
        function: Eterm,
        arity: u8,
    },
    Fun {
        id: FunId<'a>,
        free: &'a [Eterm],
    },
    Resource(*mut OffHeapHeader),
    Unknown(u64),
}

/// Inspects a boxed term according to the single canonical layout.
pub fn boxed_view<'a>(t: Eterm) -> BoxedView<'a> {
    debug_assert!(t.is_boxed());
    match t.subtag() {
        abi::HDR_TUPLE => BoxedView::Tuple(t.tuple_elems()),
        abi::HDR_FLOAT => BoxedView::Float(t.float_value()),
        abi::HDR_BIGNUM_POS => BoxedView::Bignum {
            neg: false,
            limbs: t.payload(),
        },
        abi::HDR_BIGNUM_NEG => BoxedView::Bignum {
            neg: true,
            limbs: t.payload(),
        },
        abi::HDR_HEAP_BIN | abi::HDR_REFC_BIN | abi::HDR_SUB_BIN => BoxedView::Bitstring,
        abi::HDR_MAP => BoxedView::Map,
        abi::HDR_NATIVE_RECORD => BoxedView::Record,
        abi::HDR_REF => BoxedView::LocalRef,
        abi::HDR_EXT_REF => {
            let (node, creation, words, len) = ext_ref_parts(t);
            BoxedView::ExtRef {
                node,
                creation,
                words,
                len,
            }
        }
        abi::HDR_EXT_PID => {
            let (node, id, serial, creation) = ext_pid_parts(t);
            BoxedView::ExtPid {
                node,
                id,
                serial,
                creation,
            }
        }
        abi::HDR_EXT_PORT => {
            let (node, id, creation) = ext_port_parts(t);
            BoxedView::ExtPort { node, id, creation }
        }
        abi::HDR_EXPORT => BoxedView::Export {
            module: t.word_term(0),
            function: t.word_term(1),
            arity: t.word_term(2).small_value() as u8,
        },
        abi::HDR_FUN => {
            let (id, free) = fun_view(t);
            BoxedView::Fun { id, free }
        }
        abi::HDR_RESOURCE_BIN => BoxedView::Resource(t.word(0) as *mut OffHeapHeader),
        _ => BoxedView::Unknown(t.0),
    }
}

impl Eterm {
    /// The unique id of a reference of the runtime's own layout `[id, owner]`.
    #[inline]
    pub fn local_ref_id(self) -> Option<u64> {
        (self.is_boxed() && self.header() == header(abi::HDR_REF, 2)).then(|| self.word(0))
    }
}

/// Extracts the `u32` words (1..=5) of a canonical local `HDR_REF` term.
///
/// Supports both the 2-word runtime layout `[unique_id, owner_pid]` and the 4-word
/// multi-word layout `[w0|(w1<<32), 0, w2|(w3<<32), w4|(len<<32)]` (used when ETF/NIF
/// supplies 1, 3, 4 or 5 `u32` words).
pub fn local_ref_words(t: Eterm) -> ([u32; 5], usize) {
    let a = t.arity();
    if a == 2 {
        // The owner word is routing state for aliases, independent of ref identity.
        let id = t.word(0);
        ([id as u32, (id >> 32) as u32, 0, 0, 0], 2)
    } else if a >= 4 {
        let w01 = t.word(0);
        let w23 = t.word(2);
        let w4n = t.word(3);
        let n = ((w4n >> 32) as usize).clamp(1, 5);
        (
            [
                w01 as u32,
                (w01 >> 32) as u32,
                w23 as u32,
                (w23 >> 32) as u32,
                w4n as u32,
            ],
            n,
        )
    } else if a == 1 {
        ([t.word(0) as u32, 0, 0, 0, 0], 1)
    } else {
        ([0; 5], 1)
    }
}

/// The last of the five words a reference with an owner (an alias, or a monitor's reference,
/// which can be one) has in the external format: `[id, owner, ALIAS_REF_MARK]`, 32 bits each.
/// The owner is the process an alias message goes to, so it has to come back with the
/// reference when another node sends to it (`DOP_ALIAS_SEND`), as OTP's references to a
/// process carry it (`erl_term.h` pid references, up to five words since OTP 24).
const ALIAS_REF_MARK: u32 = 0xA11A_5EF5;

/// The external words of `t`, a local reference, when it has an owner.
pub(crate) fn alias_ref_words(t: Eterm) -> Option<[u32; 5]> {
    if t.arity() != 2 || t.word(1) == 0 {
        return None;
    }
    let (id, owner) = (t.word(0), t.word(1));
    Some([id as u32, (id >> 32) as u32, owner as u32, (owner >> 32) as u32, ALIAS_REF_MARK])
}

/// `(id, owner)` of a reference of this node whose external words [`alias_ref_words`] wrote.
pub(crate) fn alias_ref_parts(words: &[u32]) -> Option<(u64, u64)> {
    match *words {
        [lo, hi, olo, ohi, ALIAS_REF_MARK] if (olo, ohi) != (0, 0) => Some((
            u64::from(lo) | (u64::from(hi) << 32),
            u64::from(olo) | (u64::from(ohi) << 32),
        )),
        _ => None,
    }
}

/// Builds a canonical `HDR_REF` from 1..=5 `u32` reference words.
/// 2-word refs use the compact `[id, 0]` layout matching `heap::make_ref(a, id, 0)`.
pub fn make_local_ref_words<A: crate::heap::TermAlloc + ?Sized>(a: &mut A, words: &[u32]) -> Eterm {
    let n = words.len().clamp(1, 5);
    let w0 = words.first().copied().unwrap_or(0) as u64;
    let w1 = words.get(1).copied().unwrap_or(0) as u64;
    if n == 2 {
        return crate::heap::make_ref(a, w0 | (w1 << 32), 0);
    }
    let w2 = words.get(2).copied().unwrap_or(0) as u64;
    let w3 = words.get(3).copied().unwrap_or(0) as u64;
    let w4 = words.get(4).copied().unwrap_or(0) as u64;
    let p = a.alloc_words(5);
    unsafe {
        *p = header(abi::HDR_REF, 4);
        *p.add(1) = w0 | (w1 << 32);
        *p.add(2) = 0; // owner_pid = 0 (not an alias ref)
        *p.add(3) = w2 | (w3 << 32);
        *p.add(4) = w4 | ((n as u64) << 32);
    }
    Eterm::make_boxed(p)
}

/// Builds a canonical 3-word `HDR_EXT_PID` (`[node, id_and_serial_int, creation_small]`).
pub fn make_ext_pid<A: crate::heap::TermAlloc + ?Sized>(
    a: &mut A,
    node: Eterm,
    id: u32,
    serial: u32,
    creation: u32,
) -> Eterm {
    let combined = ((serial as u64) << 32) | (id as u64);
    let id_term = crate::heap::make_uint(a, combined);
    let p = a.alloc_words(4);
    unsafe {
        *p = header(abi::HDR_EXT_PID, 3);
        *p.add(1) = node.0;
        *p.add(2) = id_term.0;
        *p.add(3) = Eterm::small(creation as i64).0;
    }
    Eterm::make_boxed(p)
}

/// Decodes a canonical `HDR_EXT_PID` into `(node, id, serial, creation)`.
pub fn ext_pid_parts(t: Eterm) -> (Eterm, u32, u32, u32) {
    let node = t.word_term(0);
    let combined = t.word_term(1).unsigned_u64().unwrap_or_default();
    let creation = t.word_term(2).unsigned_u64().unwrap_or_default() as u32;
    (node, combined as u32, (combined >> 32) as u32, creation)
}

/// Builds a canonical 3-word `HDR_EXT_PORT` (`[node, id_int, creation_small]`).
pub fn make_ext_port<A: crate::heap::TermAlloc + ?Sized>(
    a: &mut A,
    node: Eterm,
    id: u64,
    creation: u32,
) -> Eterm {
    let id_term = crate::heap::make_uint(a, id);
    let p = a.alloc_words(4);
    unsafe {
        *p = header(abi::HDR_EXT_PORT, 3);
        *p.add(1) = node.0;
        *p.add(2) = id_term.0;
        *p.add(3) = Eterm::small(creation as i64).0;
    }
    Eterm::make_boxed(p)
}

/// Decodes a canonical `HDR_EXT_PORT` into `(node, id, creation)`.
pub fn ext_port_parts(t: Eterm) -> (Eterm, u64, u32) {
    let node = t.word_term(0);
    let id = t.word_term(1).unsigned_u64().unwrap_or_default();
    let creation = t.word_term(2).unsigned_u64().unwrap_or_default() as u32;
    (node, id, creation)
}

/// Builds a canonical `HDR_EXT_REF` (`[node, creation_small, w0_small..w(n-1)_small]`).
pub fn make_ext_ref<A: crate::heap::TermAlloc + ?Sized>(
    a: &mut A,
    node: Eterm,
    creation: u32,
    words: &[u32],
) -> Eterm {
    let n = words.len().clamp(1, 5);
    let p = a.alloc_words(3 + n);
    unsafe {
        *p = header(abi::HDR_EXT_REF, 2 + n);
        *p.add(1) = node.0;
        *p.add(2) = Eterm::small(creation as i64).0;
        for i in 0..n {
            *p.add(3 + i) = Eterm::small(*words.get(i).unwrap_or(&0) as i64).0;
        }
    }
    Eterm::make_boxed(p)
}

/// Decodes a canonical `HDR_EXT_REF` into `(node, creation, words, len)`.
pub fn ext_ref_parts(t: Eterm) -> (Eterm, u32, [u32; 5], usize) {
    let node = t.word_term(0);
    let creation = t.word_term(1).unsigned_u64().unwrap_or_default() as u32;
    let n = t.arity().saturating_sub(2).clamp(1, 5);
    let mut words = [0u32; 5];
    for (i, slot) in words.iter_mut().enumerate().take(n) {
        if 2 + i < t.arity() {
            *slot = t.word_term(2 + i).unsigned_u64().unwrap_or_default() as u32;
        }
    }
    (node, creation, words, n)
}

/// Space for the resource header and its two payload words.
pub(crate) const RESOURCE_BOX_WORDS: usize = 3;

/// Builds a canonical 2-word `HDR_RESOURCE_BIN` (`[OffHeapHeader*, 0]`), incrementing its refcount
/// and registering the object on `a`'s MSO list.
///
/// # Safety
/// `oh` must be a live off-heap resource header the caller holds a reference to.
pub unsafe fn make_resource_box<A: crate::heap::TermAlloc + ?Sized>(
    a: &mut A,
    oh: *mut OffHeapHeader,
) -> Eterm {
    crate::heap::offheap_incref(oh);
    let p = a.alloc_words(RESOURCE_BOX_WORDS);
    *p = header(abi::HDR_RESOURCE_BIN, RESOURCE_BOX_WORDS - 1);
    *p.add(1) = oh as u64;
    *p.add(2) = 0;
    a.track_offheap(p);
    Eterm::make_boxed(p)
}

// ------------------------------------------------------------------------------------------
// Pid / port / ref identity (local + external), used by ordering and dist.
// ------------------------------------------------------------------------------------------

#[cfg(test)]
std::thread_local! {
    static TEST_LOCAL_NODE_OVERRIDE: std::cell::Cell<Option<(Eterm, u32)>> =
        const { std::cell::Cell::new(None) };
}

/// The local node name atom (`nonode@nohost` until distribution starts).
pub fn local_node() -> Eterm {
    local_node_and_creation().0
}

#[inline]
fn local_node_and_creation() -> (Eterm, u32) {
    #[cfg(test)]
    if let Some(id) = TEST_LOCAL_NODE_OVERRIDE.with(|c| c.get()) {
        return id;
    }
    let (node, creation) = crate::dist::local_node_identity();
    (Eterm(node), creation)
}

pub(crate) fn node_of(t: Eterm) -> Eterm {
    if t.is_immed() || t.is_local_ref() || t.resource_ref().is_some() {
        local_node()
    } else {
        t.word_term(0)
    }
}

/// Returns the canonical word count of a reference with trailing high-order zero words stripped,
/// matching OTP `erts/emulator/beam/utils.c` where `[1]` and `[1, 0]` compare equal.
#[inline]
fn ref_effective_len(words: &[u32; 5], len: usize) -> usize {
    let mut n = len.min(5);
    while n > 1 && words[n - 1] == 0 {
        n -= 1;
    }
    n
}

/// Extracts the canonical 3-word magic-reference representation (`[lo, hi, 0xFFFF_FFFF]`)
/// of a `HDR_RESOURCE_BIN`, matching `dist::etf` wire encoding.
#[inline]
fn resource_ref_words(t: Eterm) -> ([u32; 5], usize) {
    let r = t.word(0) as *const crate::nif::resource::ResourceHdr;
    let id = unsafe { (*r).ref_id };
    ([id as u32, (id >> 32) as u32, 0xFFFF_FFFF, 0, 0], 3)
}

fn cmp_ref_words(a: ([u32; 5], usize), b: ([u32; 5], usize)) -> Ordering {
    let na = ref_effective_len(&a.0, a.1);
    let nb = ref_effective_len(&b.0, b.1);
    na.cmp(&nb).then_with(|| {
        for i in (0..na).rev() {
            let o = a.0[i].cmp(&b.0[i]);
            if o != Ordering::Equal {
                return o;
            }
        }
        Ordering::Equal
    })
}

fn cmp_ident(a: Eterm, b: Eterm, class: TermClass) -> Ordering {
    let (ln, lc) = local_node_and_creation();
    match class {
        TermClass::Pid => {
            // OTP `erts/emulator/beam/utils.c`: serial -> num(id) -> node name -> creation.
            let (sa, ia, na, ca) = if a.is_local_pid() {
                let id = a.pid_id();
                ((id >> 32) as u32, id as u32, ln, lc)
            } else {
                let (node, id, serial, creation) = ext_pid_parts(a);
                (serial, id, node, creation)
            };
            let (sb, ib, nb, cb) = if b.is_local_pid() {
                let id = b.pid_id();
                ((id >> 32) as u32, id as u32, ln, lc)
            } else {
                let (node, id, serial, creation) = ext_pid_parts(b);
                (serial, id, node, creation)
            };
            sa.cmp(&sb)
                .then_with(|| ia.cmp(&ib))
                .then_with(|| cmp_atoms(na, nb))
                .then_with(|| ca.cmp(&cb))
        }
        TermClass::Port => {
            // OTP `erts/emulator/beam/utils.c`: node name -> creation -> id.
            let (na, ca, ia) = if a.is_local_port() {
                (ln, lc, a.port_id())
            } else {
                let (node, id, creation) = ext_port_parts(a);
                (node, creation, id)
            };
            let (nb, cb, ib) = if b.is_local_port() {
                (ln, lc, b.port_id())
            } else {
                let (node, id, creation) = ext_port_parts(b);
                (node, creation, id)
            };
            cmp_atoms(na, nb)
                .then_with(|| ca.cmp(&cb))
                .then_with(|| ia.cmp(&ib))
        }
        TermClass::Ref => {
            // OTP `erts/emulator/beam/utils.c`: node name -> creation -> ref words (trailing zeros ignored).
            // `HDR_RESOURCE_BIN` shares canonical ref identity `[lo, hi, 0xFFFF_FFFF]` with local/ext refs.
            let ref_parts = |t: Eterm| -> (Eterm, u32, u8, ([u32; 5], usize), u64) {
                match t.subtag() {
                    abi::HDR_REF => (ln, lc, 0, local_ref_words(t), 0),
                    abi::HDR_EXT_REF => {
                        let (node, creation, words, len) = ext_ref_parts(t);
                        (node, creation, 0, (words, len), 0)
                    }
                    abi::HDR_RESOURCE_BIN => (ln, lc, 0, resource_ref_words(t), 0),
                    _ => (ln, lc, 1, ([0; 5], 1), t.word(0)),
                }
            };
            let (na, ca, ka, wa, ra) = ref_parts(a);
            let (nb, cb, kb, wb, rb) = ref_parts(b);
            cmp_atoms(na, nb)
                .then_with(|| ca.cmp(&cb))
                .then_with(|| ka.cmp(&kb))
                .then_with(|| match ka {
                    0 => cmp_ref_words(wa, wb),
                    _ => ra.cmp(&rb),
                })
        }
        _ => Ordering::Equal,
    }
}

// ------------------------------------------------------------------------------------------
// Ordering and equality
// ------------------------------------------------------------------------------------------

fn cmp_atoms(a: Eterm, b: Eterm) -> Ordering {
    if a.0 == b.0 {
        return Ordering::Equal;
    }
    let (a, b) = (a.atom_id(), b.atom_id());
    if let Some(order) = atom::cmp_program_atoms(a, b) {
        return order;
    }
    let na = atom::name(a).unwrap_or("");
    let nb = atom::name(b).unwrap_or("");
    na.as_bytes().cmp(nb.as_bytes())
}

/// Compares two numbers (small, bignum, float). In exact order all integers
/// precede all floats, as in OTP's map key order.
pub fn cmp_numbers(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    if a.is_small() && b.is_small() {
        return a.small_value().cmp(&b.small_value());
    }
    let af = a.is_float();
    let bf = b.is_float();
    match (af, bf) {
        (true, true) => {
            let (x, y) = (a.float_value(), b.float_value());
            if !exact && x == y {
                return Ordering::Equal;
            }
            // -0.0 =/= 0.0 since OTP 27, and NaN never compares equal to finite floats.
            x.total_cmp(&y)
        }
        (false, false) => crate::bignum::cmp_int_terms(a, b),
        (true, false) if exact => Ordering::Greater,
        (false, true) if exact => Ordering::Less,
        (true, false) => crate::bignum::cmp_int_float(b, a.float_value()).reverse(),
        (false, true) => crate::bignum::cmp_int_float(a, b.float_value()),
    }
}

/// Erlang total term order with `==` semantics for numbers (`1 == 1.0`).
#[inline]
pub fn cmp(a: Eterm, b: Eterm) -> Ordering {
    cmp_pair::<2, false>(a, b, false)
}

/// [`cmp`] as [`equal_again`] is `==`.
pub(crate) fn cmp_again(a: Eterm, b: Eterm) -> Ordering {
    cmp_pair::<2, true>(a, b, false)
}

/// Sorts `entries` by key in the exact term order of map keys ([`cmp_exact`]), keeping
/// entries with equal keys in their original order.
///
/// The one instance of the standard sort for term-keyed pairs: every caller (generic ones
/// over a term allocator included) shares it instead of monomorphizing its own driftsort
/// per closure and allocator type.
#[inline(never)]
pub fn sort_pairs_by_key_exact(entries: &mut [(Eterm, Eterm)]) {
    sort_by_term(entries, |entry| entry.0, true);
}

/// Sorts `items` by a term of each; what is equal stays in its order. In a scope with a limit every
/// comparison counts, and one that gives up contradicts others, for which the standard sort may end
/// the instance.
pub(crate) fn sort_by_term<T: Copy>(items: &mut [T], key: impl Fn(T) -> Eterm, exact: bool) {
    match scope::confined() {
        None => items.sort_by(|a, b| cmp_pair::<2, false>(key(*a), key(*b), exact)),
        Some(confined) => merge_sort(items, |a, b| (confined.compare)(key(a), key(b), exact, false, None)),
    }
}

/// Sorts `items` unless the scope ends, and returns whatever `order` says, which is to count itself.
#[inline(never)]
pub(crate) fn merge_sort<T: Copy>(items: &mut [T], order: impl Fn(T, T) -> Ordering) {
    let mut merged = Vec::new();
    if !scope::grow(&mut merged, items.len()) {
        return;
    }
    let mut width = 1;
    while width < items.len() {
        for run in items.chunks_mut(2 * width).filter(|run| run.len() > width) {
            if !scope::pass(1) {
                return;
            }
            let (mut left, mut right) = run.split_at(width);
            if order(left[width - 1], right[0]).is_le() {
                continue;
            }
            merged.clear();
            while let ([a, after_a @ ..], [b, after_b @ ..]) = (left, right) {
                if order(*a, *b).is_le() {
                    merged.push(*a);
                    left = after_a;
                } else {
                    merged.push(*b);
                    right = after_b;
                }
            }
            merged.extend_from_slice(left);
            // What is left of the right half is where it belongs.
            run[..merged.len()].copy_from_slice(&merged);
        }
        width *= 2;
    }
}

/// A map key in a tree that is made for one walk, where it is compared again and again.
#[derive(Clone, Copy)]
pub(crate) struct ExactKey(pub(crate) Eterm);

impl PartialEq for ExactKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for ExactKey {}

impl PartialOrd for ExactKey {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactKey {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        cmp_pair::<2, true>(self.0, other.0, true)
    }
}

/// Total order used for map keys, including exact numeric types.
#[inline]
pub fn cmp_exact(a: Eterm, b: Eterm) -> Ordering {
    cmp_pair::<2, false>(a, b, true)
}

/// Depth-bounded fast path for total term ordering (`2 -> 1 -> 0`) without setting up
/// [`Compares`] or calling `Eterm::class()` on common ETS `ordered_set`, `gb_trees`,
/// and flat-map keys (smalls, floats, atoms, bitstrings, any-arity tuples, and 2-level nested tuples).
/// Deeper or mixed-type terms delegate to iterative `cmp_impl::<false>`.
/// `AGAIN`: it is one of many comparisons with what can be the same term each time.
#[inline(always)]
fn cmp_pair<const DEPTH: usize, const AGAIN: bool>(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    if a.0 == b.0 {
        return Ordering::Equal;
    }
    if a.is_small() && b.is_small() {
        return a.small_value().cmp(&b.small_value());
    }
    if a.is_atom() && b.is_atom() {
        return cmp_atoms(a, b);
    }
    if a.is_boxed() && b.is_boxed() {
        let (ha, hb) = (a.header(), b.header());
        let ta = header_subtag(ha);
        let tb = header_subtag(hb);
        if ta == abi::HDR_TUPLE && tb == abi::HDR_TUPLE {
            let arity_a = header_arity(ha);
            let arity_b = header_arity(hb);
            let ord = arity_a.cmp(&arity_b);
            if ord != Ordering::Equal {
                return ord;
            }
            if DEPTH > 0 && !if AGAIN { scope::confined().is_some() } else { scope::is_counted(arity_a) } {
                for index in 0..arity_a {
                    let elem_ord = match DEPTH {
                        2 => cmp_pair::<1, AGAIN>(a.word_term(index), b.word_term(index), exact),
                        _ => cmp_pair::<0, AGAIN>(a.word_term(index), b.word_term(index), exact),
                    };
                    if elem_ord != Ordering::Equal {
                        return elem_ord;
                    }
                }
                return Ordering::Equal;
            }
        } else if matches!(
            ta,
            abi::HDR_HEAP_BIN | abi::HDR_REFC_BIN | abi::HDR_SUB_BIN
        ) && matches!(
            tb,
            abi::HDR_HEAP_BIN | abi::HDR_REFC_BIN | abi::HDR_SUB_BIN
        ) {
            return crate::binary::cmp_bitstrings(a, b);
        } else if ta == abi::HDR_FLOAT && tb == abi::HDR_FLOAT {
            return cmp_numbers(a, b, exact);
        }
    }
    cmp_impl::<false>(a, b, exact)
}

/// `=:=`
#[inline]
pub fn eq_exact(a: Eterm, b: Eterm) -> bool {
    if a == b {
        return true;
    }
    if a.is_immed() && b.is_immed() {
        return false;
    }
    eq_exact_slow(a, b)
}

#[inline(never)]
fn eq_exact_slow(a: Eterm, b: Eterm) -> bool {
    eq_pair::<2>(a, b, true)
}

/// `==`
pub fn eq(a: Eterm, b: Eterm) -> bool {
    eq_pair::<2>(a, b, false)
}

#[inline(always)]
fn equal_tuple<const CHILD_DEPTH: usize>(a: Eterm, b: Eterm, arity: usize, exact: bool) -> bool {
    for index in 0..arity {
        if !eq_pair::<CHILD_DEPTH>(a.word_term(index), b.word_term(index), exact) {
            return false;
        }
    }
    true
}

/// Fast path for flat-map equality without setting up [`Compares`].
/// Bounded to compile-time `CHILD_DEPTH`: deeper nested structures delegate to `equal_compound`.
fn equal_flat_map<const CHILD_DEPTH: usize>(a: Eterm, b: Eterm, exact: bool) -> bool {
    let (Some((ka, va)), Some((kb, vb))) = (crate::map::flat_parts(a), crate::map::flat_parts(b))
    else {
        return equal_compound(a, b, exact);
    };
    if ka.len() != kb.len() {
        return false;
    }
    if scope::is_counted(2 * ka.len()) {
        return equal_compound(a, b, exact);
    }
    for (&xk, &yk) in ka.iter().zip(kb) {
        if !eq_pair::<CHILD_DEPTH>(Eterm(xk), Eterm(yk), true) {
            if crate::map::has_ordered_flat_parts(a) && crate::map::has_ordered_flat_parts(b) {
                return false;
            }
            return equal_compound(a, b, exact);
        }
    }
    for (&xv, &yv) in va.iter().zip(vb) {
        if !eq_pair::<CHILD_DEPTH>(Eterm(xv), Eterm(yv), exact) {
            return false;
        }
    }
    true
}

/// Strictly iterative fast path for cons spines without setting up [`Compares`].
/// Non-identical heads resolve through depth-bounded `eq_pair::<CHILD_DEPTH>` (handling
/// binaries, numbers, atoms, and flat tuples inline); deeper nesting falls back to `equal_compound`.
fn equal_list<const CHILD_DEPTH: usize>(mut a: Eterm, mut b: Eterm, exact: bool) -> bool {
    if scope::confined().is_some() {
        return equal_compound(a, b, exact);
    }
    while a.is_cons() && b.is_cons() {
        if a == b {
            return true;
        }
        let ha = a.head();
        let hb = b.head();
        if ha != hb && !eq_pair::<CHILD_DEPTH>(ha, hb, exact) {
            return false;
        }
        a = a.tail();
        b = b.tail();
    }
    if a == b {
        return true;
    }
    eq_pair::<CHILD_DEPTH>(a, b, exact)
}

/// `=:=` (`==` if not `exact`) for one of many comparisons with what can be the same term each time.
#[inline]
pub(crate) fn equal_again(a: Eterm, b: Eterm, exact: bool) -> bool {
    a == b || !(a.is_immed() && b.is_immed()) && equal_again_slow(a, b, exact)
}

#[inline(never)]
fn equal_again_slow(a: Eterm, b: Eterm, exact: bool) -> bool {
    match scope::confined() {
        Some(confined) => (confined.compare)(a, b, exact, true, None).is_eq(),
        None => or_differ(cmp_walk::<true, _>(a, b, exact, None, HashWork(0))).is_eq(),
    }
}

/// Whether one of `terms` is `=:=` to `t`, by comparisons as [`equal_again`]'s.
pub(crate) fn is_among(t: Eterm, mut terms: impl ExactSizeIterator<Item = Eterm>) -> bool {
    let guarded = terms.len() > scope::WIDE;
    let mut visited = 0;
    let found = terms.any(|x| {
        visited += 1;
        equal_again(x, t, true)
    });
    crate::work::after_pass(visited, crate::work::BAG_OBJECTS, guarded);
    found
}

fn equal_compound(a: Eterm, b: Eterm, exact: bool) -> bool {
    cmp_impl::<true>(a, b, exact) == Ordering::Equal
}

/// Resolve equality without classifying both terms or setting up a structural walk.
/// `DEPTH` is a compile-time recursion bound (2 -> 1 -> 0); at `DEPTH == 0`, compound
/// containers delegate to iterative `equal_compound` (never unbounded OS-stack recursion).
#[inline(always)]
fn eq_pair<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool) -> bool {
    if a == b {
        return true;
    }
    if (a.0 ^ b.0) & abi::TAG_PRIMARY_MASK != 0 {
        let (boxed, other) = if a.is_boxed() { (a, b) } else { (b, a) };
        if !boxed.is_boxed() {
            return false;
        }
        // Local and external encodings can denote the same pid or port.
        if other.is_local_pid() {
            return boxed.has_subtag(abi::HDR_EXT_PID)
                && cmp_ident(a, b, TermClass::Pid) == Ordering::Equal;
        }
        if other.is_local_port() {
            return boxed.has_subtag(abi::HDR_EXT_PORT)
                && cmp_ident(a, b, TermClass::Port) == Ordering::Equal;
        }
        return !exact
            && other.is_small()
            && boxed.has_subtag(abi::HDR_FLOAT)
            && cmp_numbers(a, b, false) == Ordering::Equal;
    }
    if a.is_immed() {
        return false;
    }
    if !a.is_boxed() {
        return match DEPTH {
            2 => equal_list::<1>(a, b, exact),
            1 => equal_list::<0>(a, b, exact),
            _ => equal_compound(a, b, exact),
        };
    }

    let (ha, hb) = (a.header(), b.header());
    let ta = header_subtag(ha);
    if ta == abi::HDR_TUPLE {
        return ha == hb
            && match DEPTH {
                _ if scope::is_counted(header_arity(ha)) => equal_compound(a, b, exact),
                2 => equal_tuple::<1>(a, b, header_arity(ha), exact),
                1 => equal_tuple::<0>(a, b, header_arity(ha), exact),
                _ => equal_compound(a, b, exact),
            };
    }
    let tb = header_subtag(hb);
    let bitstring = |tag| {
        matches!(
            tag,
            abi::HDR_HEAP_BIN | abi::HDR_REFC_BIN | abi::HDR_SUB_BIN
        )
    };
    if bitstring(ta) {
        return bitstring(tb) && crate::binary::eq_bitstrings(a, b);
    }
    if ta != tb {
        let is_ref = |tag| {
            matches!(
                tag,
                abi::HDR_REF | abi::HDR_EXT_REF | abi::HDR_RESOURCE_BIN
            )
        };
        if is_ref(ta) && is_ref(tb) {
            return cmp_ident(a, b, TermClass::Ref) == Ordering::Equal;
        }
        let is_integer = |tag| matches!(tag, abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG);
        let numeric =
            (ta == abi::HDR_FLOAT && is_integer(tb)) || (tb == abi::HDR_FLOAT && is_integer(ta));
        return !exact && numeric && cmp_numbers(a, b, false) == Ordering::Equal;
    }
    match ta {
        abi::HDR_FLOAT => {
            let (x, y) = (a.float_value(), b.float_value());
            if exact {
                x.to_bits() == y.to_bits()
            } else {
                x == y || (x.is_nan() && y.is_nan() && x.to_bits() == y.to_bits())
            }
        }
        abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG => {
            ha == hb && (header_arity(ha) <= scope::WIDE || scope::pass(header_arity(ha))) && a.payload() == b.payload()
        }
        abi::HDR_REF if header_arity(ha) == 2 && header_arity(hb) == 2 => {
            // The other payload word is alias routing state, independent of identity.
            a.word(0) == b.word(0)
        }
        abi::HDR_REF => cmp_ref_words(local_ref_words(a), local_ref_words(b)) == Ordering::Equal,
        abi::HDR_MAP => match DEPTH {
            2 => equal_flat_map::<1>(a, b, exact),
            1 => equal_flat_map::<0>(a, b, exact),
            _ => equal_compound(a, b, exact),
        },
        _ => equal_compound(a, b, exact),
    }
}

/// Validates adjacent literal keys without entering the compound term walker.
pub(crate) fn simple_key_order(a: Eterm, b: Eterm) -> Option<Ordering> {
    if a == b {
        return Some(Ordering::Equal);
    }
    let ca = a.class();
    let cb = b.class();
    if ca != cb {
        return Some(ca.cmp(&cb));
    }
    match ca {
        TermClass::Number => Some(cmp_numbers(a, b, true)),
        TermClass::Atom => Some(cmp_atoms(a, b)),
        TermClass::Bitstring => Some(crate::binary::cmp_bitstrings(a, b)),
        _ => None,
    }
}

pub(crate) type MapOrders = HashMap<Eterm, Vec<(Eterm, Eterm)>>;

/// A key's structure can contain maps that themselves need sorting. Compute
/// those orders bottom-up so the sort comparator never starts another sort.
pub(crate) fn sort_map_entries(entries: &mut [(Eterm, Eterm)]) {
    if let Some(orders) = orders_in(entries) {
        sort_in_map_order(entries, &orders);
    }
}

/// The orders of the maps in the keys of `entries`; `None` if the scope has no room for what that takes.
fn orders_in(entries: &[(Eterm, Eterm)]) -> Option<MapOrders> {
    if !scope::admit(entries.iter().map(|entry| entry.0)) {
        return None;
    }
    // Whether there can be a map in it.
    let nests = |t: Eterm| t.is_cons() || t.is_boxed() && !t.is_bitstring() && !t.is_number();
    let (mut visited, mut orders) = (HashMap::new(), MapOrders::new());
    let mut pending = InlineStack::<(Eterm, bool)>::new();
    for &(key, _) in entries.iter().filter(|entry| nests(entry.0)) {
        pending.push((key, false)).ok()?;
        while let Some((t, after_children)) = pending.pop() {
            if after_children {
                // (Small ones too: they are kept.)
                if !scope::has_room_for::<(Eterm, Eterm)>(crate::map::size(t)) || !scope::has_place(&orders) {
                    return None;
                }
                let mut nested = crate::map::entries(t);
                sort_in_map_order(&mut nested, &orders);
                orders.insert(t, nested);
                continue;
            }
            if !scope::has_place(&visited) {
                return None;
            }
            if visited.insert(t, ()).is_some() {
                continue;
            }
            if t.is_map() && !crate::map::has_ordered_flat_parts(t) {
                pending.push((t, true)).ok()?;
            }
            let mut pushed = Ok(());
            let mut push = |child| {
                if nests(child) && pushed.is_ok() {
                    pushed = pending.push((child, false));
                }
            };
            if t.is_map() {
                crate::map::for_each(t, &mut |key, value| {
                    push(key);
                    push(value);
                });
            } else {
                crate::heap::for_each_child(t, push);
            }
            pushed.ok()?;
        }
    }
    Some(orders)
}

/// Sorts entries by key in map order, nested map keys ordered by `orders` (one instance of
/// the standard sort for both of `sort_map_entries`' sorts).
fn sort_in_map_order(entries: &mut [(Eterm, Eterm)], orders: &MapOrders) {
    if orders.is_empty() {
        return sort_pairs_by_key_exact(entries);
    }
    match scope::confined() {
        None => entries.sort_by(|a, b| or_differ(cmp_walk::<false, _>(a.0, b.0, true, Some(orders), Free))),
        Some(confined) => merge_sort(entries, |a, b| (confined.compare)(a.0, b.0, true, false, Some(orders))),
    }
}

#[cold]
fn entries_in_order(m: Eterm, orders: Option<&MapOrders>) -> Cow<'_, [(Eterm, Eterm)]> {
    match orders {
        Some(orders) => match orders.get(&m) {
            Some(entries) => Cow::Borrowed(entries),
            // A map absent from this cache is an already ordered flatmap.
            None => Cow::Owned(crate::map::entries(m)),
        },
        None => Cow::Owned(crate::map::sorted_entries(m)),
    }
}

#[derive(Clone, Copy)]
enum CompareFrame {
    Pair(Eterm, Eterm, bool),
    /// Terms next to each other, as many in both.
    Rest(&'static [u64], &'static [u64], bool),
    TieBreak(Ordering),
}

/// Pending work for an iterative term traversal. Shallow terms never reach the allocator.
pub(crate) struct InlineStack<T: Copy, const N: usize = 16> {
    inline: [MaybeUninit<T>; N],
    len: usize,
    spill: Vec<T>,
}

/// The scope has no room for what a traversal keeps for later, and ends.
#[derive(Debug)]
pub(crate) struct Refused;

impl<T: Copy, const N: usize> Default for InlineStack<T, N> {
    #[inline]
    fn default() -> Self {
        Self {
            inline: [const { MaybeUninit::uninit() }; N],
            len: 0,
            spill: Vec::new(),
        }
    }
}

impl<T: Copy> InlineStack<T> {
    #[inline]
    pub(crate) fn new() -> Self {
        Self::default()
    }
}

impl<T: Copy, const N: usize> InlineStack<T, N> {
    /// To begin with `first`.
    #[inline]
    pub(crate) fn with(first: T) -> Self {
        let mut stack = Self::default();
        stack.inline[0].write(first);
        stack.len = 1;
        stack
    }

    /// The same work once more.
    pub(crate) fn again(&self) -> Result<Self, Refused> {
        let mut copy = Self { inline: self.inline, len: self.len, spill: Vec::new() };
        copy.extend(self.spill.iter().copied())?;
        Ok(copy)
    }

    pub(crate) fn extend(&mut self, work: impl IntoIterator<Item = T>) -> Result<(), Refused> {
        work.into_iter().try_for_each(|work| self.push(work))
    }

    #[inline]
    pub(crate) fn push(&mut self, frame: T) -> Result<(), Refused> {
        if self.len < self.inline.len() {
            self.inline[self.len].write(frame);
            self.len += 1;
            return Ok(());
        }
        if !scope::grow(&mut self.spill, 1) {
            return Err(Refused);
        }
        // SAFETY: there is room for one more. (`push` would look again.)
        unsafe {
            self.spill.as_mut_ptr().add(self.spill.len()).write(frame);
            self.spill.set_len(self.spill.len() + 1);
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        if let Some(last) = self.spill.pop() {
            Some(last)
        } else if self.len > 0 {
            self.len -= 1;
            // push initialized every slot below the previous length.
            Some(unsafe { self.inline[self.len].assume_init_read() })
        } else {
            None
        }
    }
}

/// What a comparison has still to go through.
struct Compares {
    /// Comes before what is on the stack.
    rest: (&'static [u64], &'static [u64], bool),
    stack: InlineStack<CompareFrame>,
}

impl Compares {
    /// To go through these first, in order.
    #[inline(always)]
    fn all(&mut self, a: &'static [u64], b: &'static [u64], exact: bool) -> Result<(), Refused> {
        let (rest_a, rest_b, rest_exact) = core::mem::replace(&mut self.rest, (a, b, exact));
        if !rest_a.is_empty() {
            self.stack.push(CompareFrame::Rest(rest_a, rest_b, rest_exact))?;
        }
        Ok(())
    }

    /// To go on with this, before all else there is.
    #[inline(always)]
    fn push(&mut self, frame: CompareFrame) -> Result<(), Refused> {
        self.all(&[], &[], false)?;
        self.stack.push(frame)
    }

    /// To go through all these before all else there is, the last of them first.
    #[inline(always)]
    fn pairs(&mut self, pairs: impl Iterator<Item = (Eterm, Eterm)>, exact: bool) -> Result<(), Refused> {
        self.all(&[], &[], false)?;
        self.stack.extend(pairs.filter(|(a, b)| a != b).map(|(a, b)| CompareFrame::Pair(a, b, exact)))
    }
}

fn cmp_impl<const EQUALITY: bool>(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    match scope::confined() {
        None => or_differ(cmp_walk::<EQUALITY, _>(a, b, exact, None, Free)),
        Some(confined) => (confined.compare)(a, b, exact, EQUALITY, None),
    }
}

/// Structural work in a runtime operation. Direct compiled comparisons
/// still have their own entry points with a distinct effect contract.
pub(crate) fn work_cmp(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    if a == b || (a.is_immed() && b.is_immed()) {
        return if exact { cmp_exact(a, b) } else { cmp(a, b) };
    }
    match scope::confined() {
        None => or_differ(cmp_walk::<false, _>(a, b, exact, None, HashWork(0))),
        Some(confined) => (confined.compare)(a, b, exact, false, None),
    }
}

/// [`cmp_impl`] in a scope with a limit.
pub(crate) fn compare_metered(a: Eterm, b: Eterm, exact: bool, equality: bool, orders: Option<&MapOrders>) -> Ordering {
    or_differ(if equality {
        cmp_walk::<true, _>(a, b, exact, orders, Meter::new())
    } else {
        cmp_walk::<false, _>(a, b, exact, orders, Meter::new())
    })
}

/// A walk that gives up says that the terms differ: compiled code goes on until its turn ends, and
/// takes what is said to be equal to a term for what that is.
#[inline]
fn or_differ(order: Result<Ordering, Refused>) -> Ordering {
    order.unwrap_or(Ordering::Less)
}

fn cmp_walk<const EQUALITY: bool, W: Walk>(
    a0: Eterm,
    b0: Eterm,
    exact0: bool,
    orders: Option<&MapOrders>,
    mut walk: W,
) -> Result<Ordering, Refused> {
    // Keep shallow comparisons off the allocator and spill when the pending work
    // no longer fits. Neither nested terms nor wide terms use the OS call stack.
    let mut next = Compares { rest: (&[], &[], false), stack: InlineStack::new() };
    let (mut a, mut b, mut exact) = (a0, b0, exact0);
    loop {
        if a != b {
            if EQUALITY && a.is_immed() && b.is_immed() {
                return Ok(Ordering::Less);
            }
            if !walk.object(a) {
                return Err(Refused);
            }
            let ca = a.class();
            let cb = b.class();
            if ca != cb {
                return Ok(ca.cmp(&cb));
            }
            match ca {
                TermClass::Number => {
                    let o = cmp_numbers(a, b, exact);
                    if o != Ordering::Equal {
                        return Ok(o);
                    }
                }
                TermClass::Atom => {
                    let o = cmp_atoms(a, b);
                    if o != Ordering::Equal {
                        return Ok(o);
                    }
                }
                TermClass::Nil => {}
                TermClass::Pid | TermClass::Port | TermClass::Ref => {
                    let o = cmp_ident(a, b, ca);
                    if o != Ordering::Equal {
                        return Ok(o);
                    }
                }
                TermClass::Bitstring => {
                    let o = if W::COUNT_BYTES {
                        crate::binary::cmp_bits::<true>(a, b)
                    } else if EQUALITY {
                        if crate::binary::eq_bitstrings(a, b) {
                            Ordering::Equal
                        } else {
                            Ordering::Less
                        }
                    } else {
                        crate::binary::cmp_bitstrings(a, b)
                    };
                    if o != Ordering::Equal {
                        return Ok(o);
                    }
                }
                TermClass::Fun => {
                    let ea = a.subtag() == abi::HDR_EXPORT;
                    let eb = b.subtag() == abi::HDR_EXPORT;
                    match (ea, eb) {
                        (true, true) => {
                            next.all(&a.payload()[..3], &b.payload()[..3], exact)?;
                        }
                        // OTP `erts/emulator/beam/utils.c`: local closures precede external funs.
                        (true, false) => return Ok(Ordering::Greater),
                        (false, true) => return Ok(Ordering::Less),
                        (false, false) => {
                            // OTP `erts/emulator/beam/utils.c`:
                            // - non-exact (`cmp` / `==`): module -> old_index -> old_uniq -> num_free -> env
                            // - exact (`cmp_exact` / `=:=`, map keys): env first, then 16B `uniq` / `arity` tie-break.
                            let ((ia, free_a), (ib, free_b)) = (fun_view(a), fun_view(b));
                            let (fa, fb) = (ia.entry(), ib.entry());
                            let o = cmp_atoms(Eterm(fa.module), Eterm(fb.module))
                                .then(fa.index.cmp(&fb.index))
                                .then(fa.uniq.cmp(&fb.uniq))
                                .then(free_a.len().cmp(&free_b.len()));
                            if o != Ordering::Equal {
                                return Ok(o);
                            }
                            let tie = if exact && !core::ptr::eq(fa, fb) {
                                ia.uniq16()
                                    .cmp(&ib.uniq16())
                                    .then(fa.arity.cmp(&fb.arity))
                            } else {
                                Ordering::Equal
                            };
                            if EQUALITY && tie != Ordering::Equal {
                                return Ok(tie);
                            }
                            if tie != Ordering::Equal {
                                next.push(CompareFrame::TieBreak(tie))?;
                            }
                            let env = 1..1 + free_a.len();
                            next.all(&a.payload()[env.clone()], &b.payload()[env], exact)?;
                        }
                    }
                }
                TermClass::Map => {
                    let sa = crate::map::size(a);
                    let sb = crate::map::size(b);
                    if sa != sb {
                        return Ok(sa.cmp(&sb));
                    }
                    let flat = crate::map::flat_parts(a).zip(crate::map::flat_parts(b)).filter(|((ka, _), (kb, _))| {
                        EQUALITY && ka == kb || crate::map::has_ordered_flat_parts(a) && crate::map::has_ordered_flat_parts(b)
                    });
                    if let Some(((ka, va), (kb, vb))) = flat {
                        // The keys before the values.
                        next.all(va, vb, exact)?;
                        next.all(ka, kb, true)?;
                    } else if sa > 0 {
                        if sa > scope::WIDE && !walk.room(2 * sa * size_of::<(Eterm, Eterm)>()) {
                            return Err(Refused);
                        }
                        let simple = |key: Eterm| key.is_immed() || key.is_bitstring() || key.is_number();
                        let entries = EQUALITY.then(|| crate::map::entries(a));
                        if let Some(entries) = entries.filter(|entries| entries.iter().all(|&(key, _)| simple(key))) {
                            // By hash lookup, without sorting either side. The comparison of such a key
                            // never walks into a nested map (no OS-stack recursion through `cmp_impl`).
                            // As many keys, and all of `a` in `b`: these are the same.
                            let mut missing = false;
                            let pairs = entries.iter().rev().map_while(|&(key, value)| {
                                let other = crate::map::get(b, key);
                                missing = other.is_none();
                                Some((value, other?))
                            });
                            next.pairs(pairs, exact)?;
                            if missing {
                                return Ok(Ordering::Less);
                            }
                        } else {
                            let ea = entries_in_order(a, orders);
                            let eb = entries_in_order(b, orders);
                            // Values are compared after all keys (LIFO: push values first, then keys).
                            let both = ea.iter().zip(&*eb).rev();
                            next.pairs(both.clone().map(|(a, b)| (a.1, b.1)), exact)?;
                            next.pairs(both.map(|(a, b)| (a.0, b.0)), true)?;
                        }
                    }
                }
                TermClass::Record => {
                    let o = crate::record::cmp_definitions(a, b, cmp_atoms);
                    if o != Ordering::Equal {
                        return Ok(o);
                    }
                    next.all(crate::record::values(a), crate::record::values(b), exact)?;
                }
                TermClass::Tuple => {
                    let (ea, eb) = (a.payload(), b.payload());
                    if ea.len() != eb.len() {
                        return Ok(ea.len().cmp(&eb.len()));
                    }
                    next.all(ea, eb, exact)?;
                }
                TermClass::List => {
                    // Fast path along flat spines of equal or immediate heads without stack growth.
                    while a.is_cons() && b.is_cons() {
                        if a.0 == b.0 {
                            break;
                        }
                        if !walk.words(1) {
                            return Err(Refused);
                        }
                        let ha = a.head();
                        let hb = b.head();
                        if ha.0 == hb.0 {
                            a = a.tail();
                            b = b.tail();
                            continue;
                        }
                        if ha.is_immed() && hb.is_immed() {
                            if EQUALITY {
                                return Ok(Ordering::Less);
                            }
                            let ca = ha.class();
                            let cb = hb.class();
                            let o = if ca != cb {
                                ca.cmp(&cb)
                            } else {
                                match ca {
                                    TermClass::Number => ha.small_value().cmp(&hb.small_value()),
                                    TermClass::Atom => cmp_atoms(ha, hb),
                                    TermClass::Pid | TermClass::Port => cmp_ident(ha, hb, ca),
                                    _ => Ordering::Equal,
                                }
                            };
                            if o != Ordering::Equal {
                                return Ok(o);
                            }
                            a = a.tail();
                            b = b.tail();
                            continue;
                        }
                        if a.tail() != b.tail() {
                            next.push(CompareFrame::Pair(a.tail(), b.tail(), exact))?;
                        }
                        a = ha;
                        b = hb;
                        break;
                    }
                    if a.0 != b.0 {
                        continue;
                    }
                }
            }
        }
        loop {
            let (rest_a, rest_b, rest_exact) = next.rest;
            if let Some(i) = rest_a.iter().zip(rest_b).position(|(a, b)| a != b) {
                (a, b, exact) = (Eterm(rest_a[i]), Eterm(rest_b[i]), rest_exact);
                next.rest = (&rest_a[i + 1..], &rest_b[i + 1..], exact);
                break;
            }
            match next.stack.pop() {
                Some(CompareFrame::Pair(next_a, next_b, next_exact)) => {
                    next.rest = (&[], &[], false);
                    (a, b, exact) = (next_a, next_b, next_exact);
                    break;
                }
                Some(CompareFrame::Rest(a, b, exact)) => next.rest = (a, b, exact),
                Some(CompareFrame::TieBreak(order)) => return Ok(order),
                None => return Ok(Ordering::Equal),
            }
        }
    }
}

// ------------------------------------------------------------------------------------------
// Structural hashing (copy-invariant; consistent with `=:=`, strictly iterative)
// ------------------------------------------------------------------------------------------

#[inline]
fn mix(h: u64, v: u64) -> u64 {
    let x = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^ (x >> 29)
}

#[inline]
fn hash_atom_into(mut h: u64, id: u32) -> u64 {
    let n = atom::name(id).unwrap_or("");
    h = mix(h, 0xA7);
    let (words, tail) = n.as_bytes().as_chunks::<8>();
    for &word in words {
        h = mix(h, u64::from_le_bytes(word));
    }
    if !tail.is_empty() {
        let mut word = [0; 8];
        word[..tail.len()].copy_from_slice(tail);
        h = mix(h, u64::from_le_bytes(word));
    }
    mix(h, n.len() as u64)
}

#[inline]
fn hash_tuple_header(h: u64, subtag: u64, arity: usize) -> u64 {
    mix(h, subtag | ((arity as u64) << 8))
}

#[derive(Clone, Copy)]
enum HashFrame {
    Term(Eterm),
    Terms(&'static [u64]),
    MapEntries(crate::map::NodeEntries),
    MapValue(Eterm),
    MapPair(u64),
    // Pair hashes are combined without depending on entry order or HAMT shape.
    // Save the enclosing map's partial sum while hashing this nested map.
    MapEnd {
        base: u64,
        size: u64,
        outer_acc: u64,
    },
}

#[inline]
fn defer_hash_siblings(stack: &mut InlineStack<HashFrame>, words: &mut &'static [u64]) -> Result<(), Refused> {
    if !words.is_empty() {
        stack.push(HashFrame::Terms(core::mem::take(words)))?;
    }
    Ok(())
}

#[inline]
fn hash_bitstring(h: u64, term: Eterm, charge: bool) -> Result<u64, Refused> {
    let (base, off, bits) = crate::binary::parts(term);
    let mut h = mix(mix(h, abi::HDR_HEAP_BIN), bits);
    if bits == 0 {
        return Ok(h);
    }
    // Meter::object already charged the entire view on a confined walk.
    if charge {
        let guarded = bits > 8 * scope::LONG_BYTES as u64;
        if guarded && !scope::pass_bytes((bits / 8) as usize) {
            return Err(Refused);
        }
        crate::work::after_pass((bits / 8) as usize, crate::work::SCAN_BYTES, guarded);
    }
    if off.is_multiple_of(8) {
        // SAFETY: parts identifies a live binary and these bytes lie wholly within its view.
        let bytes = unsafe {
            core::slice::from_raw_parts(base.add((off / 8) as usize), (bits / 8) as usize)
        };
        let (words, tail) = bytes.as_chunks::<8>();
        for &word in words {
            h = mix(h, u64::from_le_bytes(word));
        }
        if !tail.is_empty() || !bits.is_multiple_of(8) {
            let mut word = [0; 8];
            word[..tail.len()].copy_from_slice(tail);
            let remaining = (bits % 8) as u32;
            if remaining != 0 {
                let last =
                    crate::binary::read_bits(base, off + bits - u64::from(remaining), remaining);
                word[tail.len()] = (last << (8 - remaining)) as u8;
            }
            h = mix(h, u64::from_le_bytes(word));
        }
    } else {
        let mut i = 0;
        while i < bits {
            let n = (bits - i).min(64) as u32;
            let word = crate::binary::read_bits(base, off + i, n) << (64 - n);
            h = mix(h, u64::from_le_bytes(word.to_be_bytes()));
            i += u64::from(n);
        }
    }
    Ok(h)
}

/// VM-local structural 64-bit hash: equal (`=:=`) terms hash equally regardless of heap location.
/// Immediate atoms use their interned IDs, which are stable within the VM.
/// The explicit work stack spills for deep terms, so nesting cannot overflow the OS stack.
pub fn hash_term(t: Eterm, seed: u64) -> u64 {
    finalize_hash(hash_term_raw(t, seed))
}

#[inline]
fn finalize_hash(hash: u64) -> u64 {
    // Shards and HAMT levels use the low bits. Mix the upper half into them.
    let wide = u128::from(hash) * 0x9E37_79B9_7F4A_7C15_u128;
    (wide as u64) ^ ((wide >> 64) as u64)
}

#[inline]
fn hash_term_raw(t: Eterm, seed: u64) -> u64 {
    let init = seed ^ 0xA076_1D64_78BD_642F;
    if t.is_immed() {
        return mix(init, t.0);
    }
    if t.is_bitstring() {
        return hash_bitstring(init, t, true).unwrap_or(init);
    }
    if t.is_tuple() && !scope::is_counted(t.arity()) {
        let mut words = t.payload();
        crate::work::count(words.len(), crate::work::HASH_WORDS);
        let mut h = hash_tuple_header(init, abi::HDR_TUPLE, words.len());
        while let Some((&word, rest)) = words.split_first() {
            let child = Eterm(word);
            if child.is_immed() {
                h = mix(h, word);
            } else if child.is_bitstring() {
                let Ok(next) = hash_bitstring(h, child, true) else { return h };
                h = next;
            } else {
                return hash_compound(child, rest, init, h);
            }
            words = rest;
        }
        return h;
    }
    hash_compound(t, &[], init, init)
}

#[inline(never)]
fn hash_compound(t: Eterm, siblings: &'static [u64], init: u64, h: u64) -> u64 {
    match scope::confined() {
        None => hash_walk(t, siblings, init, h, HashWork(0)).unwrap_or(h),
        Some(confined) => (confined.hash)(t, siblings, init, h),
    }
}

/// [`hash_compound`] in a scope with a limit.
pub(crate) fn hash_metered(t: Eterm, siblings: &'static [u64], init: u64, h: u64) -> u64 {
    hash_walk(t, siblings, init, h, Meter::new()).unwrap_or(h)
}

// The confined walker has its own polling and refusal rules. In the root
// scope accumulate locally, including the tight loop over immediate heads.
struct HashWork(usize);

impl Walk for HashWork {
    const COUNT_BYTES: bool = true;
    fn words(&mut self, n: usize) -> bool {
        self.0 = self.0.saturating_add(n);
        true
    }
    fn object(&mut self, t: Eterm) -> bool {
        self.words(if t.is_cons() { 2 } else if t.is_immed() { 1 } else if t.is_map() { 2 * crate::map::size(t) } else { 1 + t.arity() })
    }
    fn room(&self, _: usize) -> bool { true }
}

impl Drop for HashWork {
    fn drop(&mut self) {
        crate::work::count(self.0, crate::work::HASH_WORDS);
    }
}

fn hash_walk<W: Walk>(t: Eterm, mut siblings: &'static [u64], init: u64, mut h: u64, mut walk: W) -> Result<u64, Refused> {
    use crate::map::{node_entries, NodeEntries};

    let mut map_acc = 0u64;
    let mut stack = InlineStack::new();
    let mut cur = Some(t);
    loop {
        let term = if let Some(x) = cur.take() {
            x
        } else if let Some((&first, rest)) = siblings.split_first() {
            siblings = rest;
            Eterm(first)
        } else {
            match stack.pop() {
                Some(HashFrame::Term(x)) => x,
                Some(HashFrame::Terms(words)) => {
                    siblings = words;
                    continue;
                }
                Some(HashFrame::MapEntries(entries)) => {
                    let (key, value) = match entries {
                        NodeEntries::Flat(keys, values) => {
                            let (Some((&k, keys)), Some((&v, values))) =
                                (keys.split_first(), values.split_first())
                            else {
                                continue;
                            };
                            if !keys.is_empty() {
                                stack.push(HashFrame::MapEntries(NodeEntries::Flat(keys, values)))?;
                            }
                            (Eterm(k), Eterm(v))
                        }
                        NodeEntries::Collision(entries) => {
                            let Some((&[k, v], rest)) = entries.split_first() else {
                                continue;
                            };
                            if !rest.is_empty() {
                                stack.push(HashFrame::MapEntries(NodeEntries::Collision(rest)))?;
                            }
                            (Eterm(k), Eterm(v))
                        }
                        NodeEntries::Children(children) => {
                            let Some((&child, rest)) = children.split_first() else {
                                continue;
                            };
                            if !rest.is_empty() {
                                stack.push(HashFrame::MapEntries(NodeEntries::Children(rest)))?;
                            }
                            let child = Eterm(child);
                            if !child.is_cons() {
                                stack.push(HashFrame::MapEntries(node_entries(child)))?;
                                continue;
                            }
                            (child.head(), child.tail())
                        }
                    };
                    stack.push(HashFrame::MapValue(value))?;
                    h = init;
                    cur = Some(key);
                    continue;
                }
                Some(HashFrame::MapValue(value)) => {
                    stack.push(HashFrame::MapPair(h))?;
                    h = init;
                    cur = Some(value);
                    continue;
                }
                Some(HashFrame::MapPair(key_hash)) => {
                    map_acc = map_acc.wrapping_add(
                        (key_hash ^ h.rotate_left(17)).wrapping_mul(0x9E37_79B9_7F4A_7C15),
                    );
                    continue;
                }
                Some(HashFrame::MapEnd {
                    base,
                    size,
                    outer_acc,
                }) => {
                    h = base ^ map_acc ^ size;
                    map_acc = outer_acc;
                    continue;
                }
                None => return Ok(h),
            }
        };
        if term.is_immed() {
            h = mix(h, term.0);
            continue;
        }
        if !walk.object(term) {
            return Err(Refused);
        }
        if term.is_cons() {
            // Fast loop along flat spines of immediate heads without pushing to the stack.
            let mut list = term;
            loop {
                h = mix(h, 0x11);
                let hd = list.head();
                let tl = list.tail();
                if hd.is_immed() {
                    h = mix(h, hd.0);
                    if tl.is_cons() {
                        if !walk.words(2) {
                            return Err(Refused);
                        }
                        list = tl;
                        continue;
                    }
                    cur = Some(tl);
                    break;
                } else {
                    defer_hash_siblings(&mut stack, &mut siblings)?;
                    stack.push(HashFrame::Term(tl))?;
                    cur = Some(hd);
                    break;
                }
            }
            continue;
        }
        let hdr = term.header();
        let st = header_subtag(hdr);
        match st {
            abi::HDR_TUPLE | abi::HDR_EXPORT => {
                let payload = term.payload();
                h = hash_tuple_header(h, st, payload.len());
                if !payload.is_empty() {
                    defer_hash_siblings(&mut stack, &mut siblings)?;
                    siblings = payload;
                }
            }
            abi::HDR_EXT_PID => {
                // Hash identically to local immediate PIDs without depending on mutable
                // `(local_node, local_creation)` so keys stay valid across `net_kernel:start`.
                let (_, id, serial, _) = ext_pid_parts(term);
                let id = ((serial as u64) << 32) | id as u64;
                h = mix(h, Eterm::from_pid(id).0);
            }
            abi::HDR_EXT_PORT => {
                let (_, id, _) = ext_port_parts(term);
                h = mix(h, Eterm::from_port(id).0);
            }
            abi::HDR_EXT_REF => {
                let (_, _, words, len) = ext_ref_parts(term);
                let eff_len = ref_effective_len(&words, len);
                h = mix(h, abi::HDR_REF | ((eff_len as u64) << 8));
                for &w in &words[..eff_len] {
                    h = mix(h, w as u64);
                }
            }
            abi::HDR_REF => {
                let (words, len) = local_ref_words(term);
                let eff_len = ref_effective_len(&words, len);
                h = mix(h, abi::HDR_REF | ((eff_len as u64) << 8));
                for &w in &words[..eff_len] {
                    h = mix(h, w as u64);
                }
            }
            abi::HDR_NATIVE_RECORD => {
                let n = crate::record::field_count(term);
                h = mix(h, st | ((n as u64) << 8));
                h = hash_atom_into(h, crate::record::module(term).atom_id());
                h = hash_atom_into(h, crate::record::name(term).atom_id());
                h = mix(h, u64::from(crate::record::exported(term)));
                for i in 0..n {
                    h = hash_atom_into(h, crate::record::field(term, i).atom_id());
                }
                if n > 0 {
                    defer_hash_siblings(&mut stack, &mut siblings)?;
                    siblings = crate::record::values(term);
                }
            }
            abi::HDR_MAP => {
                let n = crate::map::size(term);
                h = mix(h, st | ((n as u64) << 8));
                if n != 0 {
                    defer_hash_siblings(&mut stack, &mut siblings)?;
                    stack.push(HashFrame::MapEnd {
                        base: h,
                        size: n as u64,
                        outer_acc: map_acc,
                    })?;
                    stack.push(HashFrame::MapEntries(node_entries(term)))?;
                    map_acc = 0;
                }
            }
            abi::HDR_FUN => {
                let (id, free) = fun_view(term);
                let fe = id.entry();
                h = mix(h, st | ((1 + free.len() as u64) << 8));
                h = hash_atom_into(h, Eterm(fe.module).atom_id());
                h = mix(h, ((fe.index as u64) << 32) | fe.uniq as u64);
                // Not the rest, which may be where the code is: the order of a map tells of hashes.
                let uniq = id.uniq16();
                h = mix(h, u64::from_le_bytes(uniq[..8].try_into().unwrap()));
                h = mix(h, fe.arity as u64);
                let free = &term.payload()[1..1 + free.len()];
                if !free.is_empty() {
                    defer_hash_siblings(&mut stack, &mut siblings)?;
                    siblings = free;
                }
            }
            abi::HDR_REFC_BIN | abi::HDR_HEAP_BIN | abi::HDR_SUB_BIN => {
                h = hash_bitstring(h, term, W::COUNT_BYTES)?;
            }
            abi::HDR_RESOURCE_BIN => {
                let (words, len) = resource_ref_words(term);
                let eff_len = ref_effective_len(&words, len);
                h = mix(h, abi::HDR_REF | ((eff_len as u64) << 8));
                for &w in &words[..eff_len] {
                    h = mix(h, w as u64);
                }
            }
            _ => {
                // Bignums, floats: raw payload identity.
                h = mix(h, st | ((term.arity() as u64) << 8));
                for &w in term.payload() {
                    h = mix(h, w);
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------
// Printing (Erlang syntax; used by tests, error messages and `io:format("~p")`-like paths)
// ------------------------------------------------------------------------------------------

fn atom_needs_quotes(s: &str) -> bool {
    let mut cs = s.chars();
    match cs.next() {
        Some(c) if c.is_ascii_lowercase() => {}
        _ => return true,
    }
    if matches!(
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
            | "end"
            | "fun"
            | "if"
            | "let"
            | "not"
            | "of"
            | "or"
            | "orelse"
            | "receive"
            | "rem"
            | "try"
            | "when"
            | "xor"
            | "maybe"
            | "else"
    ) {
        return true;
    }
    !cs.all(|c| c.is_alphanumeric() || c == '_' || c == '@')
}

pub fn format_atom(id: u32) -> String {
    let n = atom::name(id).unwrap_or("?");
    if atom_needs_quotes(n) {
        format!("'{}'", n.replace('\\', "\\\\").replace('\'', "\\'"))
    } else {
        n.to_owned()
    }
}

/// Erlang shortest-roundtrip float formatting (`1.0`, `0.1`, `1.0e20`).
pub fn format_float(f: f64) -> String {
    let s = format!("{f:?}");
    if s.contains('e') {
        let (m, e) = s.split_once('e').unwrap_or((&s, "0"));
        let m = if m.contains('.') {
            m.to_owned()
        } else {
            format!("{m}.0")
        };
        format!("{m}e{e}")
    } else if s.contains('.') {
        s
    } else {
        format!("{s}.0")
    }
}

struct PrintLimit(Option<usize>);

impl PrintLimit {
    fn consume(&mut self) -> fmt::Result {
        if let Some(count) = self.0.as_mut() {
            if *count == 0 {
                return Err(fmt::Error);
            }
            *count -= 1;
        }
        Ok(())
    }

    fn atom(&mut self, name: u32) -> fmt::Result {
        if let Some(count) = self.0.as_mut() {
            *count = count.saturating_sub(atom::name(name).map_or(0, str::len));
            if *count == 0 {
                return Err(fmt::Error);
            }
        }
        Ok(())
    }
}

fn fmt_term(t: Eterm, f: &mut impl fmt::Write, depth: usize, lim: &mut PrintLimit) -> fmt::Result {
    lim.consume()?;
    if depth > 200 {
        return f.write_str("...");
    }
    if let Some(v) = t.as_small() {
        return write!(f, "{v}");
    }
    if t.is_atom() {
        f.write_str(&format_atom(t.atom_id()))?;
        return lim.atom(t.atom_id());
    }
    if t.is_nil() {
        return f.write_str("[]");
    }
    if t.is_non_value() {
        return f.write_str("THE_NON_VALUE");
    }
    if t.is_local_pid() {
        let id = t.pid_id();
        return write!(f, "<0.{}.{}>", id & 0xFFFF_FFFF, id >> 32);
    }
    if t.is_local_port() {
        return write!(f, "#Port<0.{}>", t.port_id());
    }
    if t.is_cons() {
        // Printable strings.
        let last = if lim.0.is_none() { char::MAX } else { '\u{FF}' };
        if let Some(characters) = crate::binary::printable_charlist(t, last) {
            if lim.0.is_none() {
                return write!(f, "{:?}", characters.collect::<String>());
            }
            f.write_char('"')?;
            for character in characters {
                lim.consume()?;
                match character {
                    '\n' => f.write_str("\\n")?,
                    '"' => f.write_str("\\\"")?,
                    other => f.write_char(other)?,
                }
            }
            return f.write_char('"');
        }
        f.write_str("[")?;
        let mut cur = t;
        let mut first = true;
        while cur.is_cons() {
            if !first {
                f.write_str(",")?;
            }
            first = false;
            fmt_term(cur.head(), f, depth + 1, lim)?;
            cur = cur.tail();
        }
        if !cur.is_nil() {
            f.write_str("|")?;
            fmt_term(cur, f, depth + 1, lim)?;
        }
        return f.write_str("]");
    }
    if !t.is_boxed() {
        return write!(f, "#Immed<{:#x}>", t.0);
    }
    match t.subtag() {
        abi::HDR_TUPLE => {
            f.write_str("{")?;
            for (i, e) in t.tuple_elems().iter().enumerate() {
                if i > 0 {
                    f.write_str(",")?;
                }
                fmt_term(*e, f, depth + 1, lim)?;
            }
            f.write_str("}")
        }
        abi::HDR_FLOAT => {
            if lim.0.is_none() {
                f.write_str(&format_float(t.float_value()))
            } else {
                let rendered = format!("{:.6e}", t.float_value());
                let (mantissa, exponent) = rendered.split_once('e').ok_or(fmt::Error)?;
                let exponent: i32 = exponent.parse().map_err(|_| fmt::Error)?;
                write!(f, "{mantissa}e{exponent:+03}")
            }
        }
        abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG => {
            f.write_str(&crate::bignum::to_string_radix(t, 10))
        }
        abi::HDR_REF => {
            // OTP prints every local reference as `#Ref<0.A.B.C>` (three id words).
            // Process-local refs (id + owner) use the same 64-bit id encoding as resource
            // refs, so `list_to_ref/1` maps the text back to the same id.
            if t.arity() == 2 {
                return crate::nif::resource::format_ref(f, t.word(0));
            }
            let (words, len) = local_ref_words(t);
            // Refs equal under `eq` (same effective words) must print the same: a word
            // ref whose significant words fit in 64 bits prints like the 2-word form.
            if ref_effective_len(&words, len) <= 2 {
                let id = u64::from(words[0]) | (u64::from(words[1]) << 32);
                return crate::nif::resource::format_ref(f, id);
            }
            f.write_str("#Ref<0")?;
            for &w in words[..len.max(3)].iter().rev() {
                write!(f, ".{w}")?;
            }
            f.write_str(">")
        }
        abi::HDR_FUN => {
            let fe = fun_view(t).0.entry();
            write!(
                f,
                "#Fun<{}.{}.{}>",
                format_atom(Eterm(fe.module).atom_id()),
                fe.index,
                fe.uniq
            )
        }
        abi::HDR_EXPORT => {
            write!(f, "fun ")?;
            fmt_term(t.word_term(0), f, depth + 1, lim)?;
            f.write_str(":")?;
            fmt_term(t.word_term(1), f, depth + 1, lim)?;
            write!(f, "/{}", t.word_term(2).small_value())
        }
        abi::HDR_REFC_BIN | abi::HDR_HEAP_BIN | abi::HDR_SUB_BIN => {
            let bits = crate::binary::bit_size(t);
            let bytes = crate::binary::to_bytes(t);
            if bytes.is_empty() && bits != 0 {
                return Ok(());
            }
            let whole = (bits / 8) as usize;
            let rem = bits % 8;
            if rem == 0
                && !bytes.is_empty()
                && bytes.iter().all(|&c| {
                    (0x20..0x7f).contains(&c) || lim.0.is_none() && (c == b'\n' || c == b'\t')
                })
            {
                if lim.0.is_none() {
                    let s: String = bytes.iter().map(|&c| c as char).collect();
                    return write!(f, "<<{s:?}>>");
                }
                f.write_str("<<\"")?;
                for byte in bytes {
                    let character = char::from(byte);
                    if character == '"' {
                        f.write_char('\\')?;
                    }
                    f.write_char(character)?;
                    lim.consume()?;
                }
                return f.write_str("\">>");
            }
            f.write_str("<<")?;
            for (i, b) in bytes[..whole].iter().enumerate() {
                if i > 0 {
                    f.write_str(",")?;
                }
                write!(f, "{b}")?;
                lim.consume()?;
            }
            if rem != 0 {
                if whole > 0 {
                    f.write_str(",")?;
                }
                write!(f, "{}:{}", bytes[whole] >> (8 - rem), rem)?;
            }
            f.write_str(">>")
        }
        abi::HDR_MAP => {
            f.write_str("#{")?;
            let size = crate::map::size(t);
            if size > scope::WIDE && !scope::has_room_for::<(Eterm, Eterm)>(size) {
                return Err(fmt::Error);
            }
            let mut entries = Vec::with_capacity(size);
            crate::map::for_each(t, &mut |k, v| entries.push((k, v)));
            sort_pairs_by_key_exact(&mut entries);
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    f.write_str(",")?;
                }
                fmt_term(*k, f, depth + 1, lim)?;
                f.write_str(if lim.0.is_some() { "=>" } else { " => " })?;
                fmt_term(*v, f, depth + 1, lim)?;
            }
            f.write_str("}")
        }
        abi::HDR_NATIVE_RECORD => {
            write!(
                f,
                "#{}:{}{{",
                format_atom(crate::record::module(t).atom_id()),
                format_atom(crate::record::name(t).atom_id())
            )?;
            for i in 0..crate::record::field_count(t) {
                if i > 0 {
                    f.write_str(",")?;
                }
                let fld = crate::record::field(t, i);
                write!(f, "{} = ", format_atom(fld.atom_id()))?;
                fmt_term(crate::record::value(t, i), f, depth + 1, lim)?;
            }
            f.write_str("}")
        }
        abi::HDR_EXT_PID => {
            let (node, id, serial, _) = ext_pid_parts(t);
            write!(
                f,
                "<{}.{}.{}>",
                atom::name(node.atom_id()).unwrap_or("?"),
                id,
                serial
            )
        }
        abi::HDR_EXT_PORT => {
            let (node, id, _) = ext_port_parts(t);
            write!(
                f,
                "#Port<{}.{}>",
                atom::name(node.atom_id()).unwrap_or("?"),
                id
            )
        }
        abi::HDR_EXT_REF => {
            let (node, _, words, len) = ext_ref_parts(t);
            write!(f, "#Ref<{}", atom::name(node.atom_id()).unwrap_or("?"))?;
            for &w in words[..len].iter().rev() {
                write!(f, ".{w}")?;
            }
            f.write_str(">")
        }
        abi::HDR_RESOURCE_BIN => {
            let resource = t.word(0) as *const crate::nif::resource::ResourceHdr;
            crate::nif::resource::format_ref(f, unsafe { (*resource).ref_id })
        }
        st => write!(f, "#Unknown<{st:#x}>"),
    }
}

/// The text of a term as a builtin makes it: it ends where the scope has no room for more, or ends.
struct Text {
    text: String,
    /// Bytes since the scope was last asked.
    unasked: usize,
}

impl Text {
    const ASK_BYTES: usize = 1 << 12;
    /// Bytes a byte takes, here and in the list that is made of the text.
    const BYTES_EACH: usize = 1 + 2 * size_of::<Eterm>();
}

impl fmt::Write for Text {
    fn write_str(&mut self, part: &str) -> fmt::Result {
        self.unasked += part.len();
        if self.unasked >= Self::ASK_BYTES {
            let bytes = self.text.len() + part.len();
            if !scope::has_room_for::<[u8; Self::BYTES_EACH]>(bytes) || !scope::pass(self.unasked) {
                return Err(fmt::Error);
            }
            self.unasked = 0;
        }
        self.text.push_str(part);
        Ok(())
    }
}

pub(crate) fn diagnostic_format(term: Eterm, limit: usize) -> String {
    let mut output = Text { text: String::new(), unasked: 0 };
    let mut limit = PrintLimit(Some(limit));
    if fmt_term(term, &mut output, 0, &mut limit).is_err() || limit.0 == Some(0) {
        output.text.push_str("... ");
    }
    output.text
}

impl fmt::Display for Eterm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_term(*self, f, 0, &mut PrintLimit(None))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    type MakeHashTestKey = fn(&mut crate::heap::HeapFrag, i64) -> Eterm;

    #[test]
    fn local_refs_print_three_id_words_like_otp() {
        let mut heap = crate::heap::HeapFrag::new();
        // Process-local ref (id + owner word): small ids still print as `#Ref<0.A.B.C>`.
        let small = crate::heap::make_ref(&mut heap, 4144, 77);
        assert_eq!(small.to_string(), "#Ref<0.0.0.4144>");
        let id = (3u64 << 50) | (0xdead_beefu64 << 18) | 5;
        let big = crate::heap::make_ref(&mut heap, id, 0);
        assert_eq!(big.to_string(), format!("#Ref<0.3.{}.5>", 0xdead_beefu32));
        // Two id words become a process-local ref and print through the same encoding.
        let short = make_local_ref_words(&mut heap, &[9, 8]);
        assert_eq!(short.to_string(), format!("#Ref<0.0.{}.9>", (8u64 << 32) >> 18));
        // A one-word ref is padded to three words.
        let one = make_local_ref_words(&mut heap, &[7]);
        assert_eq!(one.to_string(), "#Ref<0.0.0.7>");
        // Equal refs print equally: [9, 8, 0] (word form) == [9, 8] (process-local form).
        let padded = make_local_ref_words(&mut heap, &[9, 8, 0]);
        assert!(eq(padded, short));
        assert_eq!(padded.to_string(), short.to_string());
        let three = make_local_ref_words(&mut heap, &[11, 0, 1]);
        assert_eq!(three.to_string(), "#Ref<0.1.0.11>");
    }

    pub(crate) const HASH_TEST_KEYS: [(&str, MakeHashTestKey); 5] = {
        use crate::heap::{make_binary, make_float, make_tuple};

        [
            ("big-endian binary", |heap, i| {
                make_binary(heap, &i.to_be_bytes())
            }),
            ("prefixed binary", |heap, i| {
                make_binary(heap, format!("user_config_{i:04}").as_bytes())
            }),
            ("float", |heap, i| make_float(heap, i as f64)),
            ("tuple with binary tail", |heap, i| {
                let tail = make_binary(heap, &i.to_be_bytes());
                make_tuple(heap, &[Eterm::small(7), tail])
            }),
            ("small integer", |_, i| Eterm::small(i)),
        ]
    };

    #[test]
    fn equality_fast_paths_match_the_structural_order() {
        use crate::heap;
        let mut heap = heap::HeapFrag::new();
        let zero = heap::make_float(&mut heap, 0.0);
        let negative_zero = heap::make_float(&mut heap, -0.0);
        let positive_one = heap::make_float(&mut heap, 1.0);
        let nan = heap::make_float(&mut heap, f64::NAN);
        let big = heap::make_bignum(&mut heap, false, &[1 << 60]);
        let same_big = heap::make_bignum(&mut heap, false, &[1 << 60]);
        let big_neg = heap::make_bignum(&mut heap, true, &[1 << 60]);
        let big_float = heap::make_float(&mut heap, (1u64 << 60) as f64);
        let ref_a = heap::make_ref(&mut heap, 11, 77);
        let ref_b = heap::make_ref(&mut heap, 11, 99);
        let ref_c = make_local_ref_words(&mut heap, &[11, 0, 1]);
        let a = heap::make_binary(&mut heap, &[42; 4]);
        let backing = heap::make_binary(&mut heap, &[42; 80]);
        let sub = heap::make_sub_binary(&mut heap, backing, 8, 32);
        let shifted = heap::make_sub_binary(&mut heap, backing, 9, 32);
        let pid = make_ext_pid(&mut heap, local_node(), 17, 0, 0);
        let port = make_ext_port(&mut heap, local_node(), 17, 0);
        let tuple = heap::make_tuple(&mut heap, &[a, ref_a]);
        let same_tuple = heap::make_tuple(&mut heap, &[sub, ref_b]);
        let three = heap::make_tuple(&mut heap, &[tuple, Eterm::from_pid(17), zero]);
        let same_three = heap::make_tuple(&mut heap, &[same_tuple, pid, zero]);
        let numeric_three = heap::make_tuple(&mut heap, &[same_tuple, pid, Eterm::small(0)]);
        let shorter = heap::make_tuple(&mut heap, &[a]);
        let list = heap::make_list(&mut heap, &[tuple, zero]);
        let same_list = heap::make_list(&mut heap, &[same_tuple, negative_zero]);
        let terms = [
            zero,
            negative_zero,
            positive_one,
            nan,
            big,
            same_big,
            big_neg,
            big_float,
            ref_a,
            ref_b,
            ref_c,
            tuple,
            same_tuple,
            three,
            same_three,
            numeric_three,
            shorter,
            list,
            same_list,
            a,
            backing,
            sub,
            shifted,
            Eterm::small(0),
            Eterm::small(1),
            Eterm::NIL,
            Eterm::TRUE,
            Eterm::from_pid(17),
            Eterm::from_port(17),
            pid,
            port,
        ];
        assert!(!eq_exact(zero, negative_zero));
        assert!(eq(zero, negative_zero));
        assert!(eq_exact(ref_a, ref_b));
        assert!(eq_exact(a, sub));
        assert!(!eq_exact(tuple, shorter));
        for &a in &terms {
            for &b in &terms {
                for exact in [false, true] {
                    assert_eq!(
                        if exact { eq_exact(a, b) } else { eq(a, b) },
                        cmp_impl::<false>(a, b, exact) == Ordering::Equal,
                        "a={a:?}, b={b:?}, exact={exact}"
                    );
                }
            }
        }
    }

    #[test]
    fn bitstring_hash_matches_packed_byte_hash() {
        use crate::{binary, heap};
        let mut arena = heap::HeapFrag::new();
        let contents: Vec<_> = (0..104).map(|n| (n * 127 + 51) as u8).collect();
        let backing = heap::make_binary(&mut arena, &contents);
        let seed = 17;
        for off in 0..16 {
            for bits in [0, 1, 7, 8, 9, 56, 63, 64, 65, 127, 128, 129, 643] {
                let view = heap::make_sub_binary(&mut arena, backing, off, bits);
                let packed = binary::to_bytes(view);
                let mut expected = mix(mix(seed ^ 0xA076_1D64_78BD_642F, abi::HDR_HEAP_BIN), bits);
                for chunk in packed.chunks(8) {
                    let mut word = [0; 8];
                    word[..chunk.len()].copy_from_slice(chunk);
                    expected = mix(expected, u64::from_le_bytes(word));
                }
                assert_eq!(
                    hash_term(view, seed),
                    finalize_hash(expected),
                    "offset {off}, size {bits}"
                );
            }
        }
    }

    #[test]
    fn flat_tuple_hash_matches_the_compound_walker() {
        use crate::{atom, heap, map};
        let mut arena = heap::HeapFrag::new();
        let small = Eterm::small(-19);
        let interned = atom::atom("flat_tuple_hash_matches_the_compound_walker");
        let pid = Eterm::from_pid(42);
        let bin = heap::make_binary(&mut arena, b"test");
        let refc = heap::make_binary(&mut arena, &[0x51; 129]);
        let sub = heap::make_sub_binary(&mut arena, refc, 3, 71);
        let aligned = heap::make_sub_binary(&mut arena, refc, 8, 72);
        let empty = heap::make_binary(&mut arena, b"");
        let immeds_and_bits = [
            small,
            Eterm::TRUE,
            interned,
            Eterm::NIL,
            pid,
            bin,
            refc,
            sub,
            aligned,
            empty,
        ];
        let float = heap::make_float(&mut arena, -0.0);
        let big = heap::make_bignum(&mut arena, true, &[0, 31]);
        let reference = heap::make_ref(&mut arena, 11, 77);
        let ext_pid = make_ext_pid(&mut arena, local_node(), 42, 0, 0);
        let list = heap::make_cons(&mut arena, sub, reference);
        let nested = heap::make_tuple(&mut arena, &[list, big]);
        let flatmap = map::from_pairs(&mut arena, &[(small, float), (bin, nested)]);
        let pairs: Vec<_> = (0..40).map(|i| (Eterm::small(i), flatmap)).collect();
        let hamt = map::from_pairs(&mut arena, &pairs);
        let compound = [float, big, reference, ext_pid, list, nested, flatmap, hamt];
        let mut terms = Vec::from(immeds_and_bits);
        terms.extend(compound);
        for arity in [0, 1, 2, 3, 4, 8, 9, 32, 65] {
            let mut elems: Vec<_> = immeds_and_bits.into_iter().cycle().take(arity).collect();
            terms.push(heap::make_tuple(&mut arena, &elems));
            if arity == 0 {
                continue;
            }
            for &child in &compound {
                for index in [0, arity / 2, arity - 1] {
                    let simple = std::mem::replace(&mut elems[index], child);
                    terms.push(heap::make_tuple(&mut arena, &elems));
                    elems[index] = simple;
                }
            }
        }
        for seed in [0, 17, u64::MAX] {
            let init = seed ^ 0xA076_1D64_78BD_642F;
            for &term in &terms {
                assert_eq!(
                    hash_term(term, seed),
                    finalize_hash(hash_compound(term, &[], init, init))
                );
            }
        }
    }

    #[test]
    fn hash_deep_maps_and_hamt_entries() {
        use crate::{heap, map};
        let mut arena = heap::HeapFrag::new();
        let key = Eterm::small(42);
        let seed = 17;
        let init = seed ^ 0xA076_1D64_78BD_642F;
        let mut nested = Eterm::small(0);
        let mut expected = mix(init, nested.0);
        let key_hash = mix(init, key.0);
        for _ in 0..200_000 {
            nested = map::from_pairs(&mut arena, &[(key, nested)]);
            let pair = (key_hash ^ expected.rotate_left(17)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            expected = mix(init, abi::HDR_MAP | 1 << 8) ^ pair ^ 1;
        }
        assert_eq!(hash_term(nested, seed), finalize_hash(expected));

        let pairs: Vec<_> = (0..127)
            .map(|i| (Eterm::small(i), Eterm::small(-i)))
            .collect();
        let hamt = map::from_pairs(&mut arena, &pairs);
        assert!(map::flat_parts(hamt).is_none());
        let base = mix(init, abi::HDR_MAP | (pairs.len() as u64) << 8);
        let pairs_hash = pairs.iter().fold(0u64, |sum, &(k, v)| {
            let h = (mix(init, k.0) ^ mix(init, v.0).rotate_left(17))
                .wrapping_mul(0x9E37_79B9_7F4A_7C15);
            sum.wrapping_add(h)
        });
        assert_eq!(
            hash_term(hamt, seed),
            finalize_hash(base ^ pairs_hash ^ pairs.len() as u64)
        );
    }

    #[test]
    fn map_comparison_preserves_key_order_and_exactness() {
        use crate::{heap, map};
        use beamc_core::abi_names::term_layout::MAP_KIND_SHIFT;

        let mut heap = heap::HeapFrag::new();
        let a = Eterm::small(1);
        let b = Eterm::small(2);
        let c = Eterm::small(3);
        let f = heap::make_float(&mut heap, 1.0);

        // Compiled flatmaps preserve their serialized order. Give a literal
        // deliberately reversed keys and register its backing memory.
        let literal = Box::leak(Box::new([
            header(abi::HDR_MAP, 7),
            Eterm::small(3 << MAP_KIND_SHIFT).0,
            c.0,
            b.0,
            a.0,
            a.0,
            b.0,
            c.0,
        ]));
        heap::register_literal_area(literal.as_ptr() as usize, core::mem::size_of_val(literal));
        let literal = Eterm::make_boxed(literal.as_mut_ptr());
        let sorted = map::from_pairs(&mut heap, &[(a, c), (b, b), (c, a)]);
        assert!(eq_exact(literal, sorted));
        assert_eq!(cmp(literal, sorted), Ordering::Equal);
        let by_value = map::from_pairs(&mut heap, &[(a, b), (b, b), (c, c)]);
        assert_eq!(cmp(literal, by_value), Ordering::Greater);
        let removed = map::remove(&mut heap, literal, c);
        let expected = map::from_pairs(&mut heap, &[(a, c), (b, b)]);
        assert!(eq_exact(removed, expected));
        let updated = map::put(&mut heap, literal, a, f);
        let expected = map::from_pairs(&mut heap, &[(a, f), (b, b), (c, a)]);
        assert!(eq_exact(updated, expected));

        let left = map::from_pairs(&mut heap, &[(a, a)]);
        let right = map::from_pairs(&mut heap, &[(a, f)]);
        let other_key = map::from_pairs(&mut heap, &[(f, a)]);
        assert!(eq(left, right));
        assert!(!eq_exact(left, right));
        assert!(!eq(left, other_key));
        assert_eq!(cmp(left, other_key), Ordering::Less);
        let left = map::from_pairs(&mut heap, &[(a, c), (b, b)]);
        let right = map::from_pairs(&mut heap, &[(a, a), (c, b)]);
        assert_eq!(cmp(left, right), Ordering::Less); // key b precedes key c
    }

    #[test]
    fn hamt_order_sorts_nested_maps_in_compound_keys() {
        use crate::{heap, map};

        let mut heap = heap::HeapFrag::new();
        let padding: Vec<_> = (0..map::FLAT_MAX as i64)
            .map(|i| (Eterm::small(i), Eterm::NIL))
            .collect();
        let mut left = Eterm::small(0);
        let mut right = Eterm::small(1);
        for _ in 0..12 {
            let left_key = heap::make_tuple(&mut heap, &[left]);
            let right_key = heap::make_tuple(&mut heap, &[right]);
            let mut left_entries = padding.clone();
            left_entries.extend([(right_key, Eterm::NIL), (left_key, Eterm::NIL)]);
            let mut right_entries = padding.clone();
            right_entries.extend([(right_key, Eterm::OK), (left_key, Eterm::NIL)]);
            left = map::from_pairs(&mut heap, &left_entries);
            right = map::from_pairs(&mut heap, &right_entries);
        }
        let (copy, _storage) = heap::copy_to_frag(left);
        assert_eq!(cmp(left, copy), Ordering::Equal);
        assert!(eq_exact(left, copy));
        assert!(!eq_exact(left, right));
        assert_eq!(cmp(left, right), Ordering::Greater);
    }

    #[test]
    fn large_map_equality_looks_up_keys_without_sorting() {
        use crate::{heap, map};

        let mut heap = heap::HeapFrag::new();
        let n = 4 * map::FLAT_MAX as i64;
        let big = heap::make_bignum(&mut heap, false, &[0, 1 << 20]);
        let bin = heap::make_binary(&mut heap, b"key");
        let float = heap::make_float(&mut heap, 1.5);
        let mut pairs: Vec<_> = (0..n)
            .map(|i| (Eterm::small(i), Eterm::small(i % 3)))
            .collect();
        pairs.extend([(big, Eterm::NIL), (bin, Eterm::OK), (float, Eterm::NIL)]);
        let left = map::from_pairs(&mut heap, &pairs);
        assert!(map::flat_parts(left).is_none(), "the test needs a HAMT map");
        pairs.reverse();
        let same = map::from_pairs(&mut heap, &pairs);
        let (copy, _storage) = heap::copy_to_frag(left);
        assert!(eq_exact(left, same));
        assert!(eq_exact(left, copy));
        assert_eq!(cmp(left, same), Ordering::Equal);

        // Same size, but one key of `left` is missing from the other map.
        let mut other = pairs.clone();
        other[0].0 = Eterm::small(n + 7);
        let missing = map::from_pairs(&mut heap, &other);
        assert!(!eq_exact(left, missing));
        assert!(!eq(left, missing));
        assert_ne!(cmp(left, missing), Ordering::Equal);

        // Equal keys, one value differs.
        let mut changed = pairs.clone();
        changed[3].1 = Eterm::small(99);
        let changed = map::from_pairs(&mut heap, &changed);
        assert!(!eq_exact(left, changed));

        // A value equal only under `==`.
        let mut values: Vec<_> = (0..n).map(|i| (Eterm::small(i), Eterm::small(1))).collect();
        let ints = map::from_pairs(&mut heap, &values);
        values[5].1 = heap::make_float(&mut heap, 1.0);
        let with_float = map::from_pairs(&mut heap, &values);
        assert!(eq(ints, with_float));
        assert!(!eq_exact(ints, with_float));
        // Map keys match exactly, also under `==`.
        let mut keys: Vec<_> = (0..n).map(|i| (Eterm::small(i), Eterm::NIL)).collect();
        let int_keys = map::from_pairs(&mut heap, &keys);
        keys[5].0 = heap::make_float(&mut heap, 5.0);
        let float_key = map::from_pairs(&mut heap, &keys);
        assert!(!eq(int_keys, float_key));
    }

    #[test]
    fn small_int_roundtrip() {
        for v in [
            0i64,
            1,
            -1,
            42,
            -42,
            (1 << 58) - 1,
            -(1 << 58),
            MAX_SMALL,
            MIN_SMALL,
        ] {
            let t = Eterm::from_small(v).expect("fits in 60-bit fixnum");
            assert!(t.is_small());
            assert_eq!(t.as_small(), Some(v));
            assert_eq!(t.class(), TermClass::Number);
        }
        assert!(Eterm::from_small(MAX_SMALL + 1).is_none());
        assert!(Eterm::from_small(MIN_SMALL - 1).is_none());
    }

    #[test]
    fn immediate_tags_match_abi() {
        assert_eq!(Eterm::from_atom(abi::ATOM_TRUE).0 & 0x3F, abi::TAG_ATOM);
        assert_eq!(Eterm::from_pid(5).0, (5 << 6) | 0x03);
        assert_eq!(Eterm::from_port(5).0, (5 << 6) | 0x07);
        assert!(Eterm::NIL.is_nil() && Eterm::NIL.is_immed() && !Eterm::NIL.is_small());
        assert!(!Eterm::THE_NON_VALUE.is_small() && !Eterm::THE_NON_VALUE.is_atom());
        assert_eq!(Eterm::NIL.class(), TermClass::Nil);
        assert!(Eterm::TRUE.is_boolean());
    }

    #[test]
    fn immediate_order() {
        let one = Eterm::small(1);
        let a = atom::atom("a");
        let b = atom::atom("b");
        let pid = Eterm::from_pid(3);
        let port = Eterm::from_port(3);
        assert_eq!(cmp(one, a), Ordering::Less);
        assert_eq!(cmp(a, b), Ordering::Less);
        assert_eq!(cmp(port, pid), Ordering::Less);
        assert_eq!(cmp(pid, Eterm::NIL), Ordering::Less);
    }

    #[test]
    fn depth_bounded_equality_matches_structural_order_for_wide_tuples_lists_and_maps() {
        let mut h1 = crate::heap::HeapFrag::new();
        let mut h2 = crate::heap::HeapFrag::new();
        let res_atom = atom::atom("resource");
        let q_atom = atom::atom("queue");
        let vhost1 = crate::heap::make_binary(&mut h1, b"/");
        let vhost2 = crate::heap::make_binary(&mut h2, b"/");
        let name1 = crate::heap::make_binary(&mut h1, b"w3d57.queue.alpha");
        let name2 = crate::heap::make_binary(&mut h2, b"w3d57.queue.alpha");
        let name_diff = crate::heap::make_binary(&mut h2, b"w3d57.queue.beta");

        // 4-tuple (record shape) + 2-level nested tuple + 4-level deep fallback.
        let r1 = crate::heap::make_tuple(&mut h1, &[res_atom, vhost1, q_atom, name1]);
        let r2 = crate::heap::make_tuple(&mut h2, &[res_atom, vhost2, q_atom, name2]);
        let r_diff = crate::heap::make_tuple(&mut h2, &[res_atom, vhost2, q_atom, name_diff]);
        assert!(eq_exact(r1, r2));
        assert!(eq(r1, r2));
        assert!(!eq_exact(r1, r_diff));
        assert!(!eq(r1, r_diff));

        let f1 = crate::heap::make_float(&mut h2, 1.0);
        let nested1 = crate::heap::make_tuple(&mut h1, &[Eterm::small(1), r1, vhost1, name1]);
        let nested2 = crate::heap::make_tuple(&mut h2, &[Eterm::small(1), r2, vhost2, name2]);
        let nested_f = crate::heap::make_tuple(&mut h2, &[f1, r2, vhost2, name2]);
        assert!(eq_exact(nested1, nested2));
        assert!(!eq_exact(nested1, nested_f));
        assert!(eq(nested1, nested_f));

        // 4-level nested tuple exercises DEPTH == 0 -> equal_compound fallback.
        let mid1 = crate::heap::make_tuple(&mut h1, &[nested1]);
        let mid2 = crate::heap::make_tuple(&mut h2, &[nested2]);
        let midf = crate::heap::make_tuple(&mut h2, &[nested_f]);
        let d1 = crate::heap::make_tuple(&mut h1, &[mid1]);
        let d2 = crate::heap::make_tuple(&mut h2, &[mid2]);
        let df = crate::heap::make_tuple(&mut h2, &[midf]);
        assert!(eq_exact(d1, d2));
        assert!(!eq_exact(d1, df));
        assert!(eq(d1, df));

        // Lists of binaries and tuples (proper + improper tail).
        let l1 = crate::heap::make_list(&mut h1, &[vhost1, name1, r1]);
        let l2 = crate::heap::make_list(&mut h2, &[vhost2, name2, r2]);
        let l_diff = crate::heap::make_list(&mut h2, &[vhost2, name_diff, r2]);
        assert!(eq_exact(l1, l2));
        assert!(!eq_exact(l1, l_diff));
        let imp1 = crate::heap::make_cons(&mut h1, r1, name1);
        let imp2 = crate::heap::make_cons(&mut h2, r2, name2);
        let imp_diff = crate::heap::make_cons(&mut h2, r2, name_diff);
        assert!(eq_exact(imp1, imp2));
        assert!(!eq_exact(imp1, imp_diff));

        // Flat maps keyed by 4-tuples with exact vs numeric value comparison.
        let m1 = crate::map::from_pairs(&mut h1, &[(r1, Eterm::small(1))]);
        let m2 = crate::map::from_pairs(&mut h2, &[(r2, Eterm::small(1))]);
        let mf = crate::map::from_pairs(&mut h2, &[(r2, f1)]);
        assert!(eq_exact(m1, m2));
        assert!(!eq_exact(m1, mf));
        assert!(eq(m1, mf));

        // Depth-bounded `cmp` / `cmp_exact` must match `cmp_impl::<false>` identically across
        // wide tuples, 2-level & 4-level nested tuples, binaries, and numeric exactness.
        let samples = [
            Eterm::small(1),
            f1,
            vhost1,
            name1,
            name_diff,
            r1,
            r2,
            r_diff,
            nested1,
            nested2,
            nested_f,
            d1,
            d2,
            df,
        ];
        for &x in &samples {
            for &y in &samples {
                assert_eq!(cmp(x, y), cmp_impl::<false>(x, y, false));
                assert_eq!(cmp_exact(x, y), cmp_impl::<false>(x, y, true));
            }
        }
    }

    #[test]
    fn otp29_total_order_pid_port_ref_fun_and_hash_consistency() {
        struct LocalNodeGuard;
        impl Drop for LocalNodeGuard {
            fn drop(&mut self) {
                TEST_LOCAL_NODE_OVERRIDE.with(|c| c.set(None));
            }
        }
        let _guard = LocalNodeGuard;

        let mut heap = crate::heap::HeapFrag::new();
        let node_a = Eterm::from_atom(atom::intern("a@otp29"));
        let node_b = Eterm::from_atom(atom::intern("b@otp29"));

        // 1. Local PID / Port / Ref must use real local node creation (e.g. 4), never hardcoded 0.
        TEST_LOCAL_NODE_OVERRIDE.with(|c| c.set(Some((node_a, 4))));
        let local_pid = Eterm::from_pid((2u64 << 32) | 10);
        let ext_pid_c0 = make_ext_pid(&mut heap, node_a, 10, 2, 0);
        let ext_pid_c4 = make_ext_pid(&mut heap, node_a, 10, 2, 4);
        assert_eq!(cmp(ext_pid_c0, local_pid), Ordering::Less);
        assert_eq!(cmp_exact(ext_pid_c0, local_pid), Ordering::Less);
        assert!(!eq(ext_pid_c0, local_pid));
        assert!(!eq_exact(ext_pid_c0, local_pid));
        assert_eq!(cmp(ext_pid_c4, local_pid), Ordering::Equal);
        assert!(eq_exact(ext_pid_c4, local_pid));
        assert_eq!(hash_term(ext_pid_c4, 17), hash_term(local_pid, 17));

        let local_port = Eterm::from_port(42);
        let ext_port_c0 = make_ext_port(&mut heap, node_a, 42, 0);
        let ext_port_c4 = make_ext_port(&mut heap, node_a, 42, 4);
        assert_eq!(cmp(ext_port_c0, local_port), Ordering::Less);
        assert!(!eq_exact(ext_port_c0, local_port));
        assert_eq!(cmp(ext_port_c4, local_port), Ordering::Equal);
        assert!(eq_exact(ext_port_c4, local_port));
        assert_eq!(hash_term(ext_port_c4, 17), hash_term(local_port, 17));

        let local_ref = make_local_ref_words(&mut heap, &[1, 0]);
        let ext_ref_c0 = make_ext_ref(&mut heap, node_a, 0, &[1]);
        let ext_ref_c4 = make_ext_ref(&mut heap, node_a, 4, &[1]);
        assert_eq!(cmp(ext_ref_c0, local_ref), Ordering::Less);
        assert!(!eq_exact(ext_ref_c0, local_ref));
        assert_eq!(cmp(ext_ref_c4, local_ref), Ordering::Equal);
        assert!(eq_exact(ext_ref_c4, local_ref));
        assert_eq!(hash_term(ext_ref_c4, 17), hash_term(local_ref, 17));

        // 2. Cross-node PID ordering: serial -> num(id) -> node -> creation.
        let pid_a_id1_s2 = make_ext_pid(&mut heap, node_a, 1, 2, 1);
        let pid_b_id2_s1 = make_ext_pid(&mut heap, node_b, 2, 1, 1);
        let pid_a_id2_s1 = make_ext_pid(&mut heap, node_a, 2, 1, 1);
        let pid_a_id1_s1_c1 = make_ext_pid(&mut heap, node_a, 1, 1, 1);
        let pid_a_id1_s1_c2 = make_ext_pid(&mut heap, node_a, 1, 1, 2);
        let pid_b_id1_s1_c1 = make_ext_pid(&mut heap, node_b, 1, 1, 1);
        assert_eq!(cmp(pid_b_id2_s1, pid_a_id1_s2), Ordering::Less); // s1 < s2 beats node a < b
        assert_eq!(cmp(pid_b_id1_s1_c1, pid_a_id2_s1), Ordering::Less); // id1 < id2 beats node a < b
        assert_eq!(cmp(pid_a_id1_s1_c2, pid_b_id1_s1_c1), Ordering::Less); // node a < b beats c2 > c1
        assert_eq!(cmp(pid_a_id1_s1_c1, pid_a_id1_s1_c2), Ordering::Less); // c1 < c2

        // 3. Reference trailing high-order zero words compare & hash equal.
        let r_ext_1 = make_ext_ref(&mut heap, node_b, 1, &[1]);
        let r_ext_10 = make_ext_ref(&mut heap, node_b, 1, &[1, 0]);
        let r_ext_100 = make_ext_ref(&mut heap, node_b, 1, &[1, 0, 0]);
        let r_ext_2 = make_ext_ref(&mut heap, node_b, 1, &[2]);
        let r_ext_01 = make_ext_ref(&mut heap, node_b, 1, &[0, 1]);
        let r_loc_1 = make_local_ref_words(&mut heap, &[1]);
        let r_loc_10 = make_local_ref_words(&mut heap, &[1, 0]);
        assert_eq!(cmp(r_ext_1, r_ext_10), Ordering::Equal);
        assert_eq!(cmp(r_ext_1, r_ext_100), Ordering::Equal);
        assert!(eq_exact(r_ext_1, r_ext_10));
        assert!(eq_exact(r_ext_1, r_ext_100));
        assert_eq!(hash_term(r_ext_1, 31), hash_term(r_ext_10, 31));
        assert_eq!(hash_term(r_ext_1, 31), hash_term(r_ext_100, 31));
        assert_eq!(cmp(r_ext_10, r_ext_2), Ordering::Less);
        assert_eq!(cmp(r_ext_2, r_ext_01), Ordering::Less);
        assert!(!eq_exact(r_ext_1, r_ext_01));
        assert_eq!(cmp(r_loc_1, r_loc_10), Ordering::Equal);
        assert!(eq_exact(r_loc_1, r_loc_10));
        assert_eq!(hash_term(r_loc_1, 31), hash_term(r_loc_10, 31));

        // 4. Local closure precedes external fun in both `cmp` and `cmp_exact`.
        let entry = FunEntry {
            code: crate::abi_slot::pack(0),
            arity: 1,
            num_free: 0,
            module: Eterm::from_atom(atom::intern("lists")).0,
            index: 0,
            uniq: 0,
            name: Eterm::from_atom(atom::intern("-test/0-fun-0-")).0,
        };
        let local_fun = crate::heap::make_fun(&mut heap, &entry as *const FunEntry, &[]);
        let ext_fun = crate::heap::make_export(
            &mut heap,
            Eterm::from_atom(atom::intern("lists")),
            Eterm::from_atom(atom::intern("reverse")),
            1,
        );
        assert_eq!(cmp(local_fun, ext_fun), Ordering::Less);
        assert_eq!(cmp(ext_fun, local_fun), Ordering::Greater);
        assert_eq!(cmp_exact(local_fun, ext_fun), Ordering::Less);
        assert_eq!(cmp_exact(ext_fun, local_fun), Ordering::Greater);
        assert!(!eq(local_fun, ext_fun));
        assert!(!eq_exact(local_fun, ext_fun));

        // 5. (R2 P1) Hash invariance across local node/creation switches (persistent_term safety).
        let h_pid_before = hash_term(ext_pid_c4, 17);
        let h_port_before = hash_term(ext_port_c4, 17);
        let h_ref_before = hash_term(ext_ref_c4, 17);
        TEST_LOCAL_NODE_OVERRIDE.with(|c| c.set(Some((node_b, 9))));
        assert_eq!(hash_term(ext_pid_c4, 17), h_pid_before);
        assert_eq!(hash_term(ext_port_c4, 17), h_port_before);
        assert_eq!(hash_term(ext_ref_c4, 17), h_ref_before);
        assert_eq!(hash_term(ext_pid_c0, 17), hash_term(local_pid, 17));
        assert_eq!(hash_term(ext_port_c0, 17), hash_term(local_port, 17));
        assert_eq!(hash_term(ext_ref_c0, 17), hash_term(local_ref, 17));
        TEST_LOCAL_NODE_OVERRIDE.with(|c| c.set(Some((node_a, 4))));

        // 6. (R2 P2-1) HDR_RESOURCE_BIN shares canonical [lo, hi, 0xFFFF_FFFF] ref identity & hash.
        let load_env = crate::nif::env::ErlNifEnv::new(crate::nif::env::EnvKind::Load);
        let rtype = crate::nif::resource::open_type(
            &load_env,
            Some("otp29_term_test"),
            "res",
            crate::nif::ffi::ErlNifResourceTypeInit {
                dtor: None,
                stop: None,
                down: None,
                members: 1,
                dyncall: None,
            },
            crate::nif::ffi::ERL_NIF_RT_CREATE | crate::nif::ffi::ERL_NIF_RT_TAKEOVER,
            None,
        );
        assert!(!rtype.is_null());
        let (res_term, res_id) = unsafe {
            let ptr = crate::nif::resource::alloc(rtype, 8);
            let hdr = crate::nif::resource::hdr_of(ptr);
            let id = (*hdr).ref_id;
            let term = make_resource_box(&mut heap, hdr.cast());
            crate::nif::resource::release(hdr);
            (term, id)
        };
        let res_words = [res_id as u32, (res_id >> 32) as u32, 0xFFFF_FFFF, 0];
        let local_magic_ref = make_local_ref_words(&mut heap, &res_words);
        let ext_magic_ref = make_ext_ref(&mut heap, node_a, 4, &res_words);
        let ext_magic_ref_c0 = make_ext_ref(&mut heap, node_a, 0, &res_words);
        assert_eq!(cmp(res_term, local_magic_ref), Ordering::Equal);
        assert_eq!(cmp_exact(res_term, local_magic_ref), Ordering::Equal);
        assert!(eq_exact(res_term, local_magic_ref));
        assert_eq!(cmp(res_term, ext_magic_ref), Ordering::Equal);
        assert!(eq_exact(res_term, ext_magic_ref));
        assert_eq!(cmp(ext_magic_ref_c0, res_term), Ordering::Less);
        assert!(!eq_exact(ext_magic_ref_c0, res_term));
        assert_eq!(hash_term(res_term, 23), hash_term(local_magic_ref, 23));
        assert_eq!(hash_term(res_term, 23), hash_term(ext_magic_ref, 23));

        // 7. (R2 P2-2) ETF rejects non-finite floats (NaN/Inf), and NaN never equals finite floats.
        let mut etf_heap = crate::nif::heap::Heap::new();
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let mut buf = vec![131u8, 70u8]; // VERSION, NEW_FLOAT_EXT
            buf.extend_from_slice(&bad.to_bits().to_be_bytes());
            assert!(crate::dist::etf::decode(&buf, &mut etf_heap).is_err());
        }
        for bad_str in ["NaN", "inf", "-inf"] {
            let mut buf = vec![131u8, 99u8]; // VERSION, FLOAT_EXT
            let mut field = [0u8; 31];
            field[..bad_str.len()].copy_from_slice(bad_str.as_bytes());
            buf.extend_from_slice(&field);
            assert!(crate::dist::etf::decode(&buf, &mut etf_heap).is_err());
        }
        let nan_term = crate::heap::make_float(&mut heap, f64::NAN);
        let neg_nan_term = crate::heap::make_float(&mut heap, -f64::NAN);
        let neg_one_float = crate::heap::make_float(&mut heap, -1.0);
        let one_float = crate::heap::make_float(&mut heap, 1.0);
        assert!(!eq(nan_term, one_float));
        assert!(!eq_exact(nan_term, one_float));
        assert!(!eq(nan_term, Eterm::small(0)));
        assert_ne!(cmp(nan_term, one_float), Ordering::Equal);
        assert_ne!(cmp_exact(nan_term, one_float), Ordering::Equal);
        // Acyclic total order for signed NaN vs integers & finite floats: -NaN < -1.0 < 0 < +NaN.
        assert_eq!(cmp(neg_nan_term, neg_one_float), Ordering::Less);
        assert_eq!(cmp(neg_one_float, Eterm::small(0)), Ordering::Less);
        assert_eq!(cmp(neg_nan_term, Eterm::small(0)), Ordering::Less);
        assert_eq!(cmp(Eterm::small(0), neg_nan_term), Ordering::Greater);
        assert_eq!(cmp(Eterm::small(0), nan_term), Ordering::Less);
        assert_eq!(cmp(nan_term, Eterm::small(0)), Ordering::Greater);

        // 8. (R2/R4 P1/P2) Remote closures differing only in 16-byte `uniq`:
        //    - non-exact (`cmp`/`==`): module -> index -> old_uniq -> num_free -> env
        //    - exact (`cmp_exact`/`=:=`/map keys): also distinguish full 16B `uniq` and `arity`.
        let mod_m = Eterm::from_atom(atom::intern("otp29_fun_mod"));
        let mut u1 = [0u8; 16];
        let mut u2 = [0u8; 16];
        u1[15] = 1;
        u2[15] = 2;
        let mut fun = |arity, uniq, free| {
            let unknown = crate::program::resolve_fun_entry(mod_m, arity, 1, 0, 10, uniq).expect_err("no such fun");
            crate::heap::make_unknown_fun(&mut heap, unknown, &[Eterm::small(free)])
        };
        let f_u1_e1 = fun(1, u1, 1);
        let f_u2_e1 = fun(1, u2, 1);
        let f_u1_e2 = fun(1, u1, 2);
        let f_a2_e1 = fun(2, u1, 1);
        assert!(eq_exact(f_u1_e1, fun(1, u1, 1)));
        assert!(eq(f_u1_e1, f_u2_e1));
        assert!(!eq_exact(f_u1_e1, f_u2_e1));
        assert_eq!(cmp(f_u1_e1, f_u2_e1), Ordering::Equal);
        assert_eq!(cmp_exact(f_u1_e1, f_u2_e1), Ordering::Less);
        assert_eq!(cmp_exact(f_u2_e1, f_u1_e1), Ordering::Greater);
        assert_eq!(cmp(f_u1_e2, f_u2_e1), Ordering::Greater); // env [2] > [1]
        assert_eq!(cmp(f_a2_e1, f_u1_e2), Ordering::Less); // env [1] < [2] beats arity 2 > 1
        assert_eq!(cmp_exact(f_u1_e2, f_u2_e1), Ordering::Greater); // exact: env precedes uniq16
        assert_eq!(cmp_exact(f_a2_e1, f_u1_e2), Ordering::Less); // exact: env precedes arity
        let fun_map = crate::map::from_pairs(
            &mut heap,
            &[(f_u1_e1, Eterm::small(1)), (f_u2_e1, Eterm::small(2))],
        );
        assert_eq!(crate::map::size(fun_map), 2);
        assert_eq!(crate::map::get(fun_map, f_u1_e1), Some(Eterm::small(1)));
        assert_eq!(crate::map::get(fun_map, f_u2_e1), Some(Eterm::small(2)));
    }
}
