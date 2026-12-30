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
//! | `HDR_FUN` | `[0] = *const FunEntry` (raw), `[1..] = free variables` | `[1..]` |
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
use crate::pieces::Row;
use crate::scope::{self, Free, Meter, Walk};
use beamc_core::abi;
use core::cmp::Ordering;
use core::fmt;
use core::mem::MaybeUninit;

mod compare;
mod hash;
mod turns;

#[cfg(target_arch = "wasm32")]
pub(crate) use compare::equal_at_a_look;
pub(crate) use compare::{compare_metered, order_at_a_look, Comparison, Glance};
use hash::finalize_hash;
pub use hash::hash_term;
pub(crate) use hash::{hash_at_a_look, hash_metered, key_words, Hashing, A_LOOK};
pub(crate) use turns::{equal_with, order_with, Turn};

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
    /// The bits of a size in bits, as a fixnum, that are set where it is not a whole number of bytes or
    /// more than a comparison goes through at once.
    pub const LONG_OR_PART_BITS: i64 = -(8 * crate::scope::WIDE_BYTES as i64) | 7;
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
        entry: &'static FunEntry,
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
            let entry = unsafe { &*(t.word(0) as *const FunEntry) };
            let free = unsafe {
                core::slice::from_raw_parts(
                    t.boxed_ptr().add(2) as *const Eterm,
                    t.arity().saturating_sub(1),
                )
            };
            BoxedView::Fun { entry, free }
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
    let p = a.alloc_words(3);
    *p = header(abi::HDR_RESOURCE_BIN, 2);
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

#[inline]
pub(crate) fn cmp_atoms(a: Eterm, b: Eterm) -> Ordering {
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
    compare::order(a, b, false)
}

/// Sorts `entries` by key in the exact term order of map keys ([`cmp_exact`]), keeping
/// entries with equal keys in their original order.
///
/// The one instance of the standard sort for term-keyed pairs: every caller (generic ones
/// over a term allocator included) shares it instead of monomorphizing its own driftsort
/// per closure and allocator type.
#[inline(never)]
pub fn sort_pairs_by_key_exact(entries: &mut [(Eterm, Eterm)]) {
    // A sort may end the instance when comparisons contradict each other: none may give up.
    if scope::admit(entries.iter().map(|entry| entry.0)) {
        sort_terms(entries, |a, b| cmp_exact(a.0, b.0));
    }
}

/// Sorts by an order of terms, keeping equal entries in their order; false if the scope ends before that is
/// done. The standard sort may end the instance where answers contradict each other, as they do once a
/// comparison gives up: what has a limit is put in order by merges, which take any answers.
pub(crate) fn sort_terms<T: Copy>(entries: &mut [T], order: impl Fn(&T, &T) -> Ordering) -> bool {
    let Some(confined) = scope::confined() else {
        entries.sort_by(order);
        return true;
    };
    let Some(sorted) = (confined.sorted)(entries.len(), &|a, b| order(&entries[a], &entries[b])) else {
        return false;
    };
    // Each goes to its place along the cycle it is in.
    let mut sorted = sorted;
    for start in 0..sorted.len() {
        let mut at = start;
        while sorted[at] != start {
            let from = std::mem::replace(&mut sorted[at], at);
            entries.swap(at, from);
            at = from;
        }
        sorted[at] = at;
    }
    true
}

/// The numbers below `n` in `order`, by merges; `None` if the scope ends.
pub(crate) fn merged_order(n: usize, order: &dyn Fn(usize, usize) -> Ordering) -> Option<Vec<usize>> {
    let scope = scope::current();
    if !scope::has_room(2 * n * size_of::<usize>()) {
        return None;
    }
    let (mut from, mut to): (Vec<_>, _) = ((0..n).collect(), Vec::with_capacity(n));
    let mut width = 1;
    while width < n {
        if !scope::pass(n) {
            return None;
        }
        for run in from.chunks(2 * width) {
            let (mut a, mut b) = run.split_at(width.min(run.len()));
            // What is in order already is gone through once.
            if b.first().is_some_and(|&y| order(y, a[a.len() - 1]) != Ordering::Less) {
                to.extend_from_slice(run);
                continue;
            }
            while let (Some((&x, after_x)), Some((&y, after_y))) = (a.split_first(), b.split_first()) {
                if scope.is_ending() {
                    return None;
                }
                if order(y, x) == Ordering::Less {
                    to.push(y);
                    b = after_y;
                } else {
                    to.push(x);
                    a = after_x;
                }
            }
            to.extend_from_slice(a);
            to.extend_from_slice(b);
        }
        core::mem::swap(&mut from, &mut to);
        to.clear();
        width *= 2;
    }
    (!scope.is_ending()).then_some(from)
}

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
        cmp_exact(self.0, other.0)
    }
}

/// Total order used for map keys, including exact numeric types.
#[inline]
pub fn cmp_exact(a: Eterm, b: Eterm) -> Ordering {
    compare::order(a, b, true)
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
    compare::equal(a, b, true)
}

/// `==`
pub fn eq(a: Eterm, b: Eterm) -> bool {
    compare::equal(a, b, false)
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
        // Of long ones it takes a comparison that can stop.
        TermClass::Number if a.is_boxed() && b.is_boxed() && a.arity().min(b.arity()) > scope::WIDE => None,
        TermClass::Number => Some(cmp_numbers(a, b, true)),
        TermClass::Atom => Some(cmp_atoms(a, b)),
        TermClass::Bitstring if crate::binary::bit_size(a).min(crate::binary::bit_size(b)) > 8 * scope::WIDE_BYTES as u64 => None,
        TermClass::Bitstring => Some(crate::binary::cmp_bitstrings(a, b)),
        _ => None,
    }
}

/// Sorts the entries of a map by key in map order.
pub(crate) fn sort_map_entries(entries: &mut [(Eterm, Eterm)]) {
    sort_pairs_by_key_exact(entries);
}

/// Pending work for an iterative term traversal. Shallow terms never reach the allocator.
pub(crate) struct InlineStack<T: Copy, const N: usize = 16> {
    inline: [MaybeUninit<T>; N],
    len: usize,
    /// All but the first `N`.
    spill: Row<T>,
}

impl<T: Copy, const N: usize> Default for InlineStack<T, N> {
    #[inline]
    fn default() -> Self {
        Self {
            inline: [const { MaybeUninit::uninit() }; N],
            len: 0,
            spill: Row::new(),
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
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn push(&mut self, frame: T) {
        if self.len < N {
            self.inline[self.len].write(frame);
        } else {
            self.spill.push(frame);
        }
        self.len += 1;
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        self.len = self.len.checked_sub(1)?;
        if self.len < N {
            // push initialized every slot below the previous length.
            Some(unsafe { self.inline[self.len].assume_init_read() })
        } else {
            self.spill.pop()
        }
    }

    #[cfg(test)]
    pub(crate) fn pieces(&self) -> usize {
        self.spill.pieces()
    }

    /// With all after the first `len` gone.
    pub(crate) fn truncate(&mut self, len: usize) {
        if len < self.len {
            self.spill.truncate(len.saturating_sub(N));
            self.len = len;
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
        if let Some(s) = crate::binary::printable_charlist(t) {
            if lim.0.is_none() {
                return write!(f, "{s:?}");
            }
            if s.chars().all(|c| u32::from(c) < 256) {
                f.write_char('"')?;
                for character in s.chars() {
                    lim.consume()?;
                    match character {
                        '\n' => f.write_str("\\n")?,
                        '"' => f.write_str("\\\"")?,
                        other => f.write_char(other)?,
                    }
                }
                return f.write_char('"');
            }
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
            let fe = unsafe { &*(t.word(0) as *const FunEntry) };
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
            let mut entries = Vec::new();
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
            if !scope::has_room(bytes.saturating_mul(Self::BYTES_EACH)) || !scope::pass(self.unasked) {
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
    use super::hash::mix;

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
                        compare::in_every_way(a, b, exact) == Ordering::Equal,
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
    fn a_merge_sorts_and_takes_any_answers() {
        let mut state = 7u64;
        let mut next = move || {
            state = state.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(11);
            (state >> 40) as usize
        };
        for n in [0, 1, 2, 3, 17, 64, 1000] {
            let keys: Vec<_> = (0..n).map(|_| next() % 50).collect();
            let mut expected: Vec<_> = (0..n).collect();
            expected.sort_by_key(|&i| keys[i]);
            assert_eq!(merged_order(n, &|a, b| keys[a].cmp(&keys[b])), Some(expected));
            let answers = std::cell::RefCell::new(&mut next);
            let mut any = merged_order(n, &|_, _| (answers.borrow_mut()() % 3).cmp(&1)).unwrap();
            any.sort_unstable();
            assert_eq!(any, (0..n).collect::<Vec<_>>());
        }
    }

    /// What goes in stretches comes to the same as at once, wherever it differs and begins.
    #[test]
    fn long_bitstrings_are_hashed_and_compared_as_a_whole() {
        use crate::{binary, heap};
        let mut arena = heap::HeapFrag::new();
        let stretch = scope::STRETCH_BITS as usize / 8;
        for bytes in [stretch, 2 * stretch + 9] {
            let contents: Vec<_> = (0..bytes + 2).map(|n| (n * 127 + 51 + n / 256) as u8).collect();
            let backing = heap::make_binary(&mut arena, &contents);
            for off in [0, 8, 3] {
                for bits in [8 * bytes as u64, 8 * bytes as u64 + 5] {
                    let view = heap::make_sub_binary(&mut arena, backing, off, bits);
                    let packed = binary::to_bytes(view);
                    let mut expected = mix(mix(17 ^ 0xA076_1D64_78BD_642F, abi::HDR_HEAP_BIN), bits);
                    for chunk in packed.chunks(8) {
                        let mut word = [0; 8];
                        word[..chunk.len()].copy_from_slice(chunk);
                        expected = mix(expected, u64::from_le_bytes(word));
                    }
                    assert_eq!(hash_term(view, 17), finalize_hash(expected), "offset {off}, size {bits}");

                    let whole = heap::make_binary(&mut arena, &packed);
                    let same = heap::make_sub_binary(&mut arena, whole, 0, bits);
                    assert!(compare::in_every_way(view, same, true).is_eq(), "offset {off}, size {bits}");
                    for at in [0, scope::WIDE_BYTES - 1, scope::WIDE_BYTES, stretch, bytes - 1] {
                        if at >= bytes {
                            continue;
                        }
                        let mut other = packed.clone();
                        other[at] ^= 1;
                        let less = other[at] < packed[at];
                        let other = heap::make_binary(&mut arena, &other);
                        let other = heap::make_sub_binary(&mut arena, other, 0, bits);
                                                assert_eq!(compare::in_every_way(other, view, true), if less { Ordering::Less } else { Ordering::Greater }, "offset {off}, size {bits}, byte {at}");
                    }
                    let shorter = heap::make_sub_binary(&mut arena, whole, 0, bits - 1);
                    assert!(compare::in_every_way(shorter, view, true).is_lt(), "offset {off}, size {bits}");
                }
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
            for &term in &terms {
                assert_eq!(
                    hash_term(term, seed),
                    finalize_hash(Hashing::of(term, seed).go_on(&mut scope::Free).unwrap())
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
                assert_eq!(cmp(x, y), compare::in_every_way(x, y, false));
                assert_eq!(cmp_exact(x, y), compare::in_every_way(x, y, true));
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
        let fe_u1 = crate::program::resolve_fun_entry(mod_m, 1, 1, 0, 10, u1);
        let fe_u2 = crate::program::resolve_fun_entry(mod_m, 1, 1, 0, 10, u2);
        let fe_u1_a2 = crate::program::resolve_fun_entry(mod_m, 2, 1, 0, 10, u1);
        let f_u1_e1 = crate::heap::make_fun(&mut heap, fe_u1, &[Eterm::small(1)]);
        let f_u2_e1 = crate::heap::make_fun(&mut heap, fe_u2, &[Eterm::small(1)]);
        let f_u1_e2 = crate::heap::make_fun(&mut heap, fe_u1, &[Eterm::small(2)]);
        let f_a2_e1 = crate::heap::make_fun(&mut heap, fe_u1_a2, &[Eterm::small(1)]);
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
