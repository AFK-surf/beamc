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
//! | `HDR_MAP` | `[0] = meta small` (or a raw key count for beamc literal flatmaps), rest see `map.rs` | all |
//! | `HDR_NATIVE_RECORD` | `[0] = module atom`, `[1] = name atom`, `[2..2+n] = field atoms`, `[2+n..2+2n] = values` (beamc literal layout) | all |
//! | `HDR_EXT_PID/PORT` | `[0] = node atom`, `[1] = id small`, `[2] = creation small` | all |
//! | `HDR_EXT_REF` | `[0] = node atom`, `[1] = creation small`, `[2..] = id words as smalls` | all |
//!
//! Cons cells are two words `[car, cdr]`, `term = ptr | 1`.

use crate::atom;
use beamc_core::abi;
use core::cmp::Ordering;
use core::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Eterm(pub u64);

/// Static descriptor of a compiled closure (`make_fun`), referenced raw from `HDR_FUN` objects.
#[repr(C)]
#[derive(Debug)]
pub struct FunEntry {
    /// Boxed entry: `extern "C" fn(*mut ProcessCtx) -> u64`; arguments in `x_regs[0..arity]`,
    /// free variables in `x_regs[arity..arity + num_free]`.
    pub code: usize,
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

/// Header of every off-heap reference-counted object (refc binaries, NIF resources).
/// Placed first in the object so the GC can release any of them uniformly.
#[repr(C)]
pub struct OffHeapHeader {
    pub refc: core::sync::atomic::AtomicUsize,
    /// Called once when `refc` drops to zero.
    pub destroy: unsafe fn(*mut OffHeapHeader),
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
    pub fn is_pid(self) -> bool {
        self.is_local_pid() || self.has_subtag(abi::HDR_EXT_PID)
    }
    pub fn is_port(self) -> bool {
        self.is_local_port() || self.has_subtag(abi::HDR_EXT_PORT)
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
// Pid / port / ref identity (local + external), used by ordering and dist.
// ------------------------------------------------------------------------------------------

/// The local node name atom (`nonode@nohost` until distribution starts).
pub fn local_node() -> Eterm {
    crate::atom!("nonode@nohost")
}

pub(crate) fn node_of(t: Eterm) -> Eterm {
    if t.is_immed() || t.is_local_ref() || t.resource_ref().is_some() {
        local_node()
    } else {
        t.word_term(0)
    }
}

fn ident_words(t: Eterm) -> (u64, u64) {
    if t.is_local_pid() {
        (t.pid_id(), 0)
    } else if t.is_local_port() {
        (t.port_id(), 0)
    } else if t.is_local_ref() {
        // The owner is routing metadata for aliases. The global reference ID
        // survives copying across process, NIF and external-term heaps.
        (0, t.word(0))
    } else {
        match t.subtag() {
            abi::HDR_EXT_PID | abi::HDR_EXT_PORT => (
                t.word_term(1).small_value() as u64,
                t.word_term(2).small_value() as u64,
            ),
            abi::HDR_EXT_REF => {
                let a = t.arity();
                let hi = if a > 3 {
                    t.word_term(3).small_value() as u64
                } else {
                    0
                };
                (hi, t.word_term(2).small_value() as u64)
            }
            abi::HDR_RESOURCE_BIN => {
                // The term owns a reference to this resource.
                let resource = t.word(0) as *const crate::nif::resource::ResourceHdr;
                (u64::MAX, unsafe { (*resource).ref_id })
            }
            _ => (t.word(0), t.word(1)),
        }
    }
}

// ------------------------------------------------------------------------------------------
// Ordering and equality
// ------------------------------------------------------------------------------------------

fn cmp_atoms(a: Eterm, b: Eterm) -> Ordering {
    if a.0 == b.0 {
        return Ordering::Equal;
    }
    let na = atom::name(a.atom_id()).unwrap_or("");
    let nb = atom::name(b.atom_id()).unwrap_or("");
    na.as_bytes().cmp(nb.as_bytes())
}

/// Compares two numbers (small, bignum, float). `exact` keeps 1 and 1.0 distinct
/// (integers order before floats of equal value), as in map key order.
pub fn cmp_numbers(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    if a.is_small() && b.is_small() {
        return a.small_value().cmp(&b.small_value());
    }
    let af = a.is_float();
    let bf = b.is_float();
    match (af, bf) {
        (true, true) => {
            let (x, y) = (a.float_value(), b.float_value());
            if exact && x == y {
                // -0.0 =/= 0.0 since OTP 27; order by bits sign.
                return (y.is_sign_negative()).cmp(&x.is_sign_negative());
            }
            x.partial_cmp(&y).unwrap_or(Ordering::Equal)
        }
        (false, false) => crate::bignum::cmp_int_terms(a, b),
        (true, false) => {
            let o = crate::bignum::cmp_int_float(b, a.float_value()).reverse();
            if o == Ordering::Equal && exact {
                Ordering::Greater
            } else {
                o
            }
        }
        (false, true) => {
            let o = crate::bignum::cmp_int_float(a, b.float_value());
            if o == Ordering::Equal && exact {
                Ordering::Less
            } else {
                o
            }
        }
    }
}

/// Erlang total term order with `==` semantics for numbers (`1 == 1.0`).
pub fn cmp(a: Eterm, b: Eterm) -> Ordering {
    cmp_impl(a, b, false)
}

/// Total order where numbers compare exactly (map key order: integers before equal floats).
pub fn cmp_exact(a: Eterm, b: Eterm) -> Ordering {
    cmp_impl(a, b, true)
}

/// `=:=`
pub fn eq_exact(a: Eterm, b: Eterm) -> bool {
    a.0 == b.0 || cmp_impl(a, b, true) == Ordering::Equal
}

/// `==`
pub fn eq(a: Eterm, b: Eterm) -> bool {
    a.0 == b.0 || cmp_impl(a, b, false) == Ordering::Equal
}

fn cmp_impl(mut a: Eterm, mut b: Eterm, exact: bool) -> Ordering {
    // Loop on the last element of lists/tuples to bound native recursion on long spines.
    loop {
        if a.0 == b.0 {
            return Ordering::Equal;
        }
        let ca = a.class();
        let cb = b.class();
        if ca != cb {
            return ca.cmp(&cb);
        }
        match ca {
            TermClass::Number => return cmp_numbers(a, b, exact),
            TermClass::Atom => return cmp_atoms(a, b),
            TermClass::Nil => return Ordering::Equal,
            TermClass::Pid | TermClass::Port | TermClass::Ref => {
                let na = node_of(a);
                let nb = node_of(b);
                let o = cmp_atoms(na, nb);
                if o != Ordering::Equal {
                    return o;
                }
                return ident_words(a).cmp(&ident_words(b));
            }
            TermClass::Fun => return cmp_funs(a, b, exact),
            TermClass::Bitstring => return crate::binary::cmp_bitstrings(a, b),
            TermClass::Map => return crate::map::cmp_maps(a, b, exact),
            TermClass::Record => return crate::record::cmp_records(a, b, exact),
            TermClass::Tuple => {
                let ea = a.tuple_elems();
                let eb = b.tuple_elems();
                if ea.len() != eb.len() {
                    return ea.len().cmp(&eb.len());
                }
                if ea.is_empty() {
                    return Ordering::Equal;
                }
                let last = ea.len() - 1;
                for i in 0..last {
                    let o = cmp_impl(ea[i], eb[i], exact);
                    if o != Ordering::Equal {
                        return o;
                    }
                }
                a = ea[last];
                b = eb[last];
            }
            TermClass::List => {
                // Walk both spines iteratively.
                loop {
                    let o = cmp_impl(a.head(), b.head(), exact);
                    if o != Ordering::Equal {
                        return o;
                    }
                    a = a.tail();
                    b = b.tail();
                    if !(a.is_cons() && b.is_cons()) {
                        break;
                    }
                    if a.0 == b.0 {
                        return Ordering::Equal;
                    }
                }
            }
        }
    }
}

fn cmp_funs(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    let ea = a.subtag() == abi::HDR_EXPORT;
    let eb = b.subtag() == abi::HDR_EXPORT;
    match (ea, eb) {
        (true, true) => {
            for i in 0..3 {
                let o = cmp_impl(a.word_term(i), b.word_term(i), exact);
                if o != Ordering::Equal {
                    return o;
                }
            }
            Ordering::Equal
        }
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => {
            let fa = unsafe { &*(a.word(0) as *const FunEntry) };
            let fb = unsafe { &*(b.word(0) as *const FunEntry) };
            let o = cmp_atoms(Eterm(fa.module), Eterm(fb.module))
                .then(fa.index.cmp(&fb.index))
                .then(fa.uniq.cmp(&fb.uniq))
                .then(a.arity().cmp(&b.arity()));
            if o != Ordering::Equal {
                return o;
            }
            for i in 1..a.arity() {
                let o = cmp_impl(a.word_term(i), b.word_term(i), exact);
                if o != Ordering::Equal {
                    return o;
                }
            }
            Ordering::Equal
        }
    }
}

// ------------------------------------------------------------------------------------------
// Structural hashing (copy-invariant; consistent with `=:=`)
// ------------------------------------------------------------------------------------------

#[inline]
fn mix(h: u64, v: u64) -> u64 {
    let x = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^ (x >> 29)
}

/// Structural 64-bit hash: equal (`=:=`) terms hash equally regardless of heap location.
pub fn hash_term(t: Eterm, seed: u64) -> u64 {
    let mut h = seed ^ 0xA076_1D64_78BD_642F;
    let mut cur = t;
    loop {
        if cur.is_immed() {
            if cur.is_atom() {
                // Atom ids are stable within a node; hash the text so values survive restarts.
                let n = atom::name(cur.atom_id()).unwrap_or("");
                h = mix(h, 0xA7);
                for chunk in n.as_bytes().chunks(8) {
                    let mut w = [0u8; 8];
                    w[..chunk.len()].copy_from_slice(chunk);
                    h = mix(h, u64::from_le_bytes(w));
                }
                return mix(h, n.len() as u64);
            }
            return mix(h, cur.0);
        }
        if cur.is_cons() {
            h = mix(h, 0x11);
            h = mix(h, hash_term(cur.head(), seed));
            cur = cur.tail();
            continue;
        }
        let hdr = cur.header();
        let st = header_subtag(hdr);
        h = mix(h, st | ((cur.arity() as u64) << 8));
        match st {
            abi::HDR_TUPLE
            | abi::HDR_EXPORT
            | abi::HDR_EXT_PID
            | abi::HDR_EXT_PORT
            | abi::HDR_EXT_REF => {
                for &w in cur.payload() {
                    h = mix(h, hash_term(Eterm(w), seed));
                }
                return h;
            }
            abi::HDR_NATIVE_RECORD => {
                let d = crate::record::desc_of(cur);
                h = mix(h, hash_term(d.module, seed));
                h = mix(h, hash_term(d.name, seed));
                for i in 0..crate::record::field_count(cur) {
                    h = mix(h, hash_term(crate::record::value(cur, i), seed));
                }
                return h;
            }
            abi::HDR_MAP => return crate::map::hash_map(cur, seed, h),
            abi::HDR_FUN => {
                let fe = unsafe { &*(cur.word(0) as *const FunEntry) };
                h = mix(h, hash_term(Eterm(fe.module), seed));
                h = mix(h, ((fe.index as u64) << 32) | fe.uniq as u64);
                for &w in &cur.payload()[1..] {
                    h = mix(h, hash_term(Eterm(w), seed));
                }
                return h;
            }
            abi::HDR_REFC_BIN | abi::HDR_HEAP_BIN | abi::HDR_SUB_BIN => {
                let bits = crate::binary::bit_size(cur);
                let bytes = crate::binary::to_bytes(cur);
                h = mix(h, bits);
                for chunk in bytes.chunks(8) {
                    let mut w = [0u8; 8];
                    w[..chunk.len()].copy_from_slice(chunk);
                    h = mix(h, u64::from_le_bytes(w));
                }
                return h;
            }
            abi::HDR_REF => return mix(h, cur.word(0)),
            _ => {
                // Bignums, floats and resources: raw payload identity.
                for &w in cur.payload() {
                    h = mix(h, w);
                }
                return h;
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
        return write!(f, "<0.{}.0>", t.pid_id());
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
        abi::HDR_REF => write!(f, "#Ref<0.{}.{}>", t.word(1), t.word(0)),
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
            entries.sort_by(|a, b| cmp_exact(a.0, b.0));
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
            let d = crate::record::desc_of(t);
            write!(
                f,
                "#{}:{}{{",
                format_atom(d.module.atom_id()),
                format_atom(d.name.atom_id())
            )?;
            for (i, fld) in d.fields.iter().enumerate() {
                if i > 0 {
                    f.write_str(",")?;
                }
                write!(f, "{} = ", format_atom(fld.atom_id()))?;
                fmt_term(crate::record::value(t, i), f, depth + 1, lim)?;
            }
            f.write_str("}")
        }
        abi::HDR_EXT_PID => {
            write!(f, "<")?;
            fmt_term(t.word_term(0), f, depth + 1, lim)?;
            write!(
                f,
                ".{}.{}>",
                t.word_term(1).small_value(),
                t.word_term(2).small_value()
            )
        }
        abi::HDR_EXT_PORT => write!(f, "#Port<ext.{}>", t.word_term(1).small_value()),
        abi::HDR_EXT_REF => write!(f, "#Ref<ext.{}>", t.word_term(2).small_value()),
        abi::HDR_RESOURCE_BIN => {
            let resource = t.word(0) as *const crate::nif::resource::ResourceHdr;
            crate::nif::resource::format_ref(f, unsafe { (*resource).ref_id })
        }
        st => write!(f, "#Unknown<{st:#x}>"),
    }
}

pub(crate) fn diagnostic_format(term: Eterm, limit: usize) -> String {
    let mut output = String::new();
    let mut limit = PrintLimit(Some(limit));
    if fmt_term(term, &mut output, 0, &mut limit).is_err() || limit.0 == Some(0) {
        output.push_str("... ");
    }
    output
}

impl fmt::Display for Eterm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_term(*self, f, 0, &mut PrintLimit(None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
