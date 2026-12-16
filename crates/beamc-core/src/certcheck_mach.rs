//! The small checker, SSA → Mach side (`Side::SsaMach`): the target state and the walk of one
//! target path through a `seg::Segment` (engine plan P1; certificate format `certfmt`, interface
//! draft r1+; segment contract `opt_verify::seg`, Front K `6a4868a2`).
//!
//! The target side is data: the producer (E2, `mach_verify`) translated every `MachOp` into
//! `SymStep`s in advance, building values on the read leaves `InReg` / `InFlags` / `InMem`. This
//! module resolves those leaves against the target state of the path being checked:
//!
//! * **Registers** and **flags** hold nodes; a location the path has not written holds what the
//!   start contract binds there, or a fresh node (equal to nothing).
//! * **Memory is versioned by the path**: writes since the last epoch boundary are a list;
//!   `InMem(addr, w)` reads the latest write to an equal address node and width. A write between
//!   that the checker cannot prove disjoint makes the read **reject** (no alias guessing). With
//!   none, the read is `Load(addr, epoch)` (8-byte reads) of the epoch's entry memory.
//!   Disjointness (`disjoint`): same base node and non-overlapping byte ranges, or two different
//!   *region* bases (`SpEntry`: the frame, `Ctx`: the process context), which `DenoteW` places in
//!   disjoint memory (rule `W-REGION`, L2 table).
//! * **Within a step every node is read in the state before the step** (read, then write).
//! * **Flags** (`FlagsW`): a branch `SetCC(c, InFlags, InFlags)` becomes `SetCC(c, a, b)` when
//!   the flags are `Sub(a, b)`; any other flags give the uninterpreted literal
//!   `Opaque(OPQ_FLAGS_COND, c, flags)` (decided, if at all, by a word rule the certificate names).
//! * **Epochs**: every `Barrier` and `Gc` step starts a new epoch: the write list is dropped,
//!   except (`Gc`) the frame slots it keeps as roots / `kept`.
//! * **Gc** (one-sided): a root or `kept` location keeps its node when the node is a value-layer
//!   node (`Node::Val` and the value constants denote "the representation in the current heap",
//!   so they survive relocation); every other location becomes fresh.
//!
//! The walk follows the certificate's branch choices (`PathCert.g_arms`: 0 = `then`, 1 = `else`)
//! and stops at each event the path checker must see (`Ev`): a barrier (its arguments resolved;
//! the caller pairs it and rebinds its writes), a branch literal, a `Gc`, the end.

#![allow(
    clippy::match_like_matches_macro,
    clippy::manual_range_contains,
    clippy::vec_init_then_push,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::new_without_default,
    clippy::ptr_arg,
    clippy::manual_map,
    clippy::needless_bool
)]

use crate::mach::AluOp;
use crate::opt_verify::seg::{Loc, SegEnd, Segment, StepKind, Write};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use alloc::vec::Vec;
use alloc::string::String;

/// `Opaque` code of a branch condition on flags that are not a compare (`Add` flags, clobbered
/// flags): `Opaque(OPQ_FLAGS_COND, Imm(c), flags)`.
pub const OPQ_FLAGS_COND: u32 = 0xF1A6;
/// `Opaque` code of a non-8-byte memory read with no write to resolve it:
/// `Opaque(OPQ_LOAD_NARROW + w, addr, Imm(epoch))`.
pub const OPQ_LOAD_NARROW: u32 = 0x10AD_0000;

/// Read leaves of a segment (`opt_verify::seg`): the content of register `r`, the flags, or `w`
/// bytes of memory at address node `addr`, in the state just before the step whose node it is.
/// Producers build values on these and the walk substitutes the current state for them. They
/// are `Opaque` nodes with reserved codes (not new `Node` variants, so the shared arena type of
/// the extracted slices stays as it is): `Opaque(OPQ_IN_REG + r, NONE, NONE)`,
/// `Opaque(OPQ_IN_FLAGS, NONE, NONE)`, `Opaque(OPQ_IN_MEM + w, addr, NONE)`.
pub const OPQ_IN_REG: u32 = 0x1E60_0000;
pub const OPQ_IN_FLAGS: u32 = 0xF1A7;
pub const OPQ_IN_MEM: u32 = 0x1E30_0000;
/// Registers `in_reg` can name (`OPQ_IN_REG + r` stays below the next code range).
pub const IN_REG_LIMIT: u32 = 0x1_0000;

pub fn in_reg(r: u32) -> Node {
    Node::Opaque(OPQ_IN_REG + (r % IN_REG_LIMIT), NONE, NONE)
}

pub fn in_flags() -> Node {
    Node::Opaque(OPQ_IN_FLAGS, NONE, NONE)
}

pub fn in_mem(addr: u32, w: u8) -> Node {
    Node::Opaque(OPQ_IN_MEM + w as u32, addr, NONE)
}

/// **Term comparison** (`beamrt_bif_cmp`, R-RT-BifCmp: the sign of its result is the term order
/// of its two operands, `exact` the `=:=` order; it neither collects garbage nor writes the heap).
/// A segment writes the result as `Opaque(OPQ_TERM_CMP_SEG + exact, a, b)` (`exact` 0 or 1;
/// `a`, `b` machine trees), only as the direct value of a register write of a `Float` step. The
/// walk resolves it to `Opaque(OPQ_TERM_CMP + 2 * (e * TERM_CMP_WRITES + n) + exact, a', b')`:
/// `TermCmp(exact, a, b, e, n)`, the comparison in the current memory, i.e. the entry memory of
/// epoch `e` with the first `n` writes of the epoch's write list applied
/// (`applyWrites (memAt e) (st.mem.take n)`; the list is in program order and only appended to).
/// No epoch boundary: nothing is collected or written, so every other read keeps its epoch.
/// `e >= TERM_CMP_EPOCHS` or `n >= TERM_CMP_WRITES` fails closed.
pub const OPQ_TERM_CMP_SEG: u32 = 0x7C00_0000;
pub const OPQ_TERM_CMP: u32 = 0x7D00_0000;
pub const TERM_CMP_EPOCHS: u32 = 0x200;
pub const TERM_CMP_WRITES: u32 = 0x1_0000;
// The term-comparison codes are apart from every other `Opaque` code: the read leaves, the
// checker's own, and the producer's float / rotate codes (`0x0E00_0000 ..= 0x0E00_FFFF`).
const _: () = assert!(OPQ_TERM_CMP_SEG + 2 <= OPQ_TERM_CMP);
const _: () = assert!(OPQ_TERM_CMP_SEG > OPQ_IN_REG + IN_REG_LIMIT);
const _: () = assert!(OPQ_TERM_CMP_SEG > OPQ_IN_MEM + 256 && OPQ_TERM_CMP_SEG > OPQ_LOAD_NARROW + 256);
const _: () = assert!(OPQ_TERM_CMP_SEG > OPQ_FLAGS_COND && OPQ_TERM_CMP_SEG > OPQ_IN_FLAGS && OPQ_TERM_CMP_SEG > 0x0E01_0000);
const _: () = assert!((OPQ_TERM_CMP as u64) + 2 * (TERM_CMP_EPOCHS as u64) * (TERM_CMP_WRITES as u64) <= u32::MAX as u64);

pub fn term_cmp_seg(exact: u32, a: u32, b: u32) -> Node {
    Node::Opaque(OPQ_TERM_CMP_SEG + (exact & 1), a, b)
}

/// `exact` of a segment's term comparison `n`, if it is one.
pub fn term_cmp_seg_of(n: Node) -> Option<u32> {
    match n {
        Node::Opaque(k, _, _) => {
            if k == OPQ_TERM_CMP_SEG || k == OPQ_TERM_CMP_SEG + 1 {
                Some(k - OPQ_TERM_CMP_SEG)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub use crate::certcheck_word::term_cmp_of;

/// A read leaf, decoded (`in_reg` / `in_flags` / `in_mem`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Leaf {
    Reg(u32),
    Flags,
    Mem(u32, u8),
}

pub fn leaf(n: Node) -> Option<Leaf> {
    match n {
        Node::Opaque(k, a, b) => {
            if k == OPQ_IN_FLAGS && a == NONE && b == NONE {
                Some(Leaf::Flags)
            } else if k >= OPQ_IN_REG && k - OPQ_IN_REG < IN_REG_LIMIT && a == NONE && b == NONE {
                Some(Leaf::Reg(k - OPQ_IN_REG))
            } else if k >= OPQ_IN_MEM && k - OPQ_IN_MEM < 256 && b == NONE {
                Some(Leaf::Mem(a, (k - OPQ_IN_MEM) as u8))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Reject codes of the walk (continuing `certcheck`'s range).
pub const CM_ALIAS: u8 = 60;
pub const CM_SEGMENT: u8 = 61;
pub const CM_CHOICE: u8 = 62;
pub const CM_DEPTH: u8 = 63;

/// Bound on the nodes one substitution visits (a producer builds small trees per step).
const MAX_SUBST: usize = 4096;

/// Target state of one path.
#[derive(Debug, Clone)]
pub struct MState {
    /// `(register, node)`, sorted by register.
    pub regs: Vec<(u32, u32)>,
    pub flags: u32,
    /// Writes of the current epoch in program order: `(address node, width, value node)`.
    pub mem: Vec<(u32, u8, u32)>,
    pub epoch: u32,
    /// The registers when the current epoch began (`new_epoch`, or the path's start state).
    pub epoch_regs: Vec<(u32, u32)>,
    /// The stack region `[SpEntry - stack_lo, SpEntry + stack_hi)` (`region_of`); `stack_lo ==
    /// stack_hi == 0`: no stack region.
    pub stack_lo: i64,
    pub stack_hi: i64,
    /// Term words (`region_of`): the function's `Term`-lane src values (`Val`) and barrier
    /// results (`finish_barrier`).
    pub terms: Vec<u32>,
    /// `(word, primary tag)`: this path's branches showed `word & 3 == tag` (`branch_facts`).
    pub tags: Vec<(u32, u64)>,
    /// `(word, words)`: this path's branches showed the header at `word - 2` is exactly a
    /// header of arity `words - 1` (`branch_facts`).
    pub sizes: Vec<(u32, i64)>,
    /// The heap-top register (`Abi.heap_reg`; `NONE`: none) and the fresh young-heap region of
    /// the current epoch, `[heap0, heap0 + room)` with `heap0` the register's node when the
    /// epoch began (a `Gc` step's `room`; `room == 0`: none known).
    pub heap_reg: u32,
    pub heap0: u32,
    pub room: i64,
}

impl MState {
    pub fn new() -> MState {
        MState {
            regs: Vec::new(),
            flags: NONE,
            mem: Vec::new(),
            epoch: 0,
            epoch_regs: Vec::new(),
            stack_lo: 0,
            stack_hi: 0,
            terms: Vec::new(),
            tags: Vec::new(),
            sizes: Vec::new(),
            heap_reg: NONE,
            heap0: NONE,
            room: 0,
        }
    }
}

fn find_reg(regs: &[(u32, u32)], r: u32) -> usize {
    let mut lo = 0;
    let mut hi = regs.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if regs[mid].0 < r {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The node register `r` holds; a register the path never bound gets a fresh node (recorded,
/// so two reads agree).
pub fn reg_get(ar: &mut Arena, st: &mut MState, r: u32) -> u32 {
    let i = find_reg(&st.regs, r);
    if i < st.regs.len() && st.regs[i].0 == r {
        st.regs[i].1
    } else {
        let x = ar.fresh();
        crate::certcheck_word::insert_pair(&mut st.regs, i, (r, x));
        x
    }
}

pub fn reg_set(st: &mut MState, r: u32, x: u32) {
    let i = find_reg(&st.regs, r);
    if i < st.regs.len() && st.regs[i].0 == r {
        st.regs[i].1 = x;
    } else {
        crate::certcheck_word::insert_pair(&mut st.regs, i, (r, x));
    }
}

/// `(base, byte offset)` of an address node: `Add(b, Imm k)` / `Sub(b, Imm k)` give `(b, ±k)`,
/// anything else `(addr, 0)`.
pub fn base_off(ar: &Arena, addr: u32) -> (u32, i64) {
    match ar.get(addr) {
        Node::Add(b, k) => match ar.get(k) {
            Node::Imm(c) => (b, c as i64),
            _ => (addr, 0),
        },
        Node::Sub(b, k) => match ar.get(k) {
            Node::Imm(c) => (b, (c as i64).wrapping_neg()),
            _ => (addr, 0),
        },
        _ => (addr, 0),
    }
}

/// Are `[a, a + wa)` and `[b, b + wb)` provably disjoint (same base and disjoint offsets)?
/// Different bases are never assumed apart (no region model clause: removing the `SpEntry` /
/// `Ctx` region branch costs 5 of 28,238 accepted OTP functions, none in the narrow build). Addresses are words mod 2^64, so the offsets are compared mod
/// 2^64: the byte ranges `ka + [0, wa)` and `kb + [0, wb)` are disjoint iff `kb - ka` and
/// `ka - kb` (mod 2^64) are at least `wa` and `wb`.
pub fn disjoint(ar: &Arena, a: u32, wa: u8, b: u32, wb: u8) -> bool {
    let (ba, ka) = base_off(ar, a);
    let (bb, kb) = base_off(ar, b);
    if ba == bb {
        let d_ab = (kb as u64).wrapping_sub(ka as u64);
        let d_ba = (ka as u64).wrapping_sub(kb as u64);
        d_ab >= wa as u64 && d_ba >= wb as u64
    } else {
        false
    }
}

/// Memory regions of `region_of`.
pub const RG_NONE: u8 = 0;
pub const RG_STACK: u8 = 1;
pub const RG_CTX: u8 = 2;
pub const RG_HEAP: u8 = 3;

/// The process-context words `MachEv.Separated` keeps apart from the other regions (`CtxReal`:
/// every named field and the in-ctx x registers `0..CTX_X_REG_COUNT`), by offset.
fn ctx_real_offset(k: i64) -> bool {
    use crate::abi::*;
    let named = [
        CTX_OFF_SAVED_PC,
        CTX_OFF_SAVED_SP,
        CTX_OFF_HEAP_TOP,
        CTX_OFF_HEAP_LIMIT,
        CTX_OFF_STACK_LIMIT,
        CTX_OFF_REDS_LEFT,
        CTX_OFF_EXC_CLASS,
        CTX_OFF_EXC_REASON,
        CTX_OFF_EXC_TRACE,
    ];
    let mut found = false;
    let mut i = 0;
    while i < named.len() && !found {
        found = named[i] as i64 == k;
        i += 1;
    }
    let x0 = CTX_OFF_X_REGS as i64;
    found || (k >= x0 && (k - x0) % 8 == 0 && (k - x0) / 8 < CTX_X_REG_COUNT as i64)
}

/// **Region of `[addr, addr + width)`** (class 8, region separation): `RG_STACK` when the base is
/// `SpEntry` and the bytes lie in `[-lo, stack_hi)`, `lo = min(stack_lo, STACK_GUARD + 16)`
/// (`MachEv.Init`: the guard and two words below the entry stack pointer are in the stack
/// reservation); `RG_CTX` when the base is `Ctx` and the bytes are one aligned 8-byte
/// `CtxReal` word (`ctx_real_offset`); `RG_HEAP` when the base is a term (`st.terms`: a
/// `Term`-lane src value or a barrier result) whose primary tag this path's branches
/// established (`branch_facts`), and the 8-byte word is inside the object it points at: a
/// boxed object's header `term - 2`, or its word `term - 2 + 8k` for `k` below the size a
/// header compare established; a cons cell's `term - 1` / `term + 7`. Such an object lies in
/// the young heap, the off-heap area or the literal area (`FullRepr`), none of which meets the
/// stack or the process context (`MachEv.Separated` / `OffSeparated`). `RG_NONE` otherwise.
pub fn region_of(ar: &Arena, st: &MState, addr: u32, width: u8) -> u8 {
    let (b, k) = base_off(ar, addr);
    let end = k.saturating_add(width as i64);
    match ar.get(b) {
        Node::SpEntry => {
            let guard = crate::mach_verify::cert::STACK_GUARD as i64 + 16;
            let lo = if st.stack_lo < guard { st.stack_lo } else { guard };
            if (st.stack_lo > 0 || st.stack_hi > 0) && k >= -lo && end <= st.stack_hi {
                RG_STACK
            } else {
                RG_NONE
            }
        }
        Node::Ctx => {
            if width == 8 && ctx_real_offset(k) {
                RG_CTX
            } else {
                RG_NONE
            }
        }
        _ if b == st.heap0 && st.room > 0 => {
            // The fresh young-heap region of this epoch (`[heap0, heap0 + room)`): above the
            // heap top when the epoch began and below the heap limit, inside the young
            // generation, which never meets the stack or the process context
            // (`MachEv.Separated`).
            if k >= 0 && end <= st.room {
                RG_HEAP
            } else {
                RG_NONE
            }
        }
        _ => {
            // A term whose primary tag this path established: a boxed object's words up to
            // its established size (the header alone without one), or a cons cell's two.
            let tag = fact_of(&st.tags, b);
            let boxed = tag == crate::abi::TAG_PRIMARY_BOXED && k >= -2 && (k + 2) % 8 == 0 && (k + 2) / 8 < size_of_obj(&st.sizes, b);
            let cons = tag == crate::abi::TAG_PRIMARY_LIST && (k == -1 || k == 7);
            if contains(&st.terms, b) && width == 8 && (boxed || cons) {
                RG_HEAP
            } else {
                RG_NONE
            }
        }
    }
}

fn contains(xs: &[u32], x: u32) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < xs.len() && !found {
        found = xs[i] == x;
        i += 1;
    }
    found
}

/// Facts a taken / not-taken branch establishes on this path for `region_of`: `c` is
/// `SetCC(cc, p, q)` (`p == q` holds iff `cc == Eq` taken or `cc == Ne` not taken), with
/// `p = And(w, Imm(3))`, `q = Imm(tag)`: `w`'s primary tag (`tags`); or `p = Load(w - 2)` (the
/// header word) and `q = Imm(h)` a header (`h & 3 == 0`): the object at `w` has `1 + arity(h)`
/// words (`sizes`).
fn branch_facts(ar: &mut Arena, st: &mut MState, c: u32, taken: bool) {
    let (cc, p, q) = match ar.get(c) {
        Node::SetCC(cc, p, q) => (cc, p, q),
        _ => return,
    };
    use crate::ssa_sym::sym::cond_code;
    let eq = (cc == cond_code(crate::mach::Cond::Eq) && taken) || (cc == cond_code(crate::mach::Cond::Ne) && !taken);
    if !eq {
        return;
    }
    let k = match ar.get(q) {
        Node::Imm(k) => k,
        _ => return,
    };
    match ar.get(p) {
        Node::And(x, y) => {
            // Operands in either order (the arena orders commutative operands by id).
            let (w, m) = if ar.imm_of(y).is_some() { (x, y) } else { (y, x) };
            if ar.imm_of(m) == Some(crate::abi::TAG_PRIMARY_MASK) && (k == crate::abi::TAG_PRIMARY_BOXED || k == crate::abi::TAG_PRIMARY_LIST) {
                st.tags.push((w, k));
            }
        }
        Node::Load(a, _) => {
            let (w, off) = base_off(ar, a);
            if off == -2 && k & crate::abi::TAG_PRIMARY_MASK == 0 {
                st.sizes.push((w, 1 + (k >> crate::abi::HDR_ARITY_SHIFT) as i64));
            }
        }
        _ => {}
    }
}

fn fact_of(xs: &[(u32, u64)], x: u32) -> u64 {
    let mut i = 0;
    let mut out = u64::MAX;
    while i < xs.len() && out == u64::MAX {
        if xs[i].0 == x {
            out = xs[i].1;
        }
        i += 1;
    }
    out
}

fn size_of_obj(xs: &[(u32, i64)], x: u32) -> i64 {
    let mut i = 0;
    let mut out = 1;
    while i < xs.len() {
        if xs[i].0 == x && xs[i].1 > out {
            out = xs[i].1;
        }
        i += 1;
    }
    out
}

/// `disjoint`, or the two ranges lie in two different regions (`region_of`).
pub fn disjoint_in(ar: &Arena, st: &MState, a: u32, wa: u8, b: u32, wb: u8) -> bool {
    if disjoint(ar, a, wa, b, wb) {
        return true;
    }
    let ra = region_of(ar, st, a, wa);
    let rb = region_of(ar, st, b, wb);
    ra != RG_NONE && rb != RG_NONE && ra != rb
}

/// The value of `width` bytes at `addr` (both already resolved) in `st`: the latest equal write,
/// else the epoch's entry memory; `NONE` when a write in between may alias it.
pub fn mem_read(ar: &mut Arena, st: &MState, addr: u32, width: u8) -> u32 {
    let mut i = st.mem.len();
    let mut out = NONE;
    let mut done = false;
    while i > 0 && !done {
        i -= 1;
        let (a, w, v) = st.mem[i];
        if (a == addr || base_off(ar, a) == base_off(ar, addr)) && w == width {
            out = v;
            done = true;
        } else if !disjoint_in(ar, st, a, w, addr, width) {
            done = true;
        }
    }
    if done {
        return out;
    }
    let e = ar.imm(st.epoch as u64);
    if width == 8 {
        ar.intern(Node::Load(addr, st.epoch))
    } else {
        ar.intern(Node::Opaque(OPQ_LOAD_NARROW + width as u32, addr, e))
    }
}

/// Substitute the state for the read leaves of `n` (read-then-write: `st` is the state before
/// the step). Iterative post-order over the node DAG below `n` with a memo; `NONE` when a memory
/// read may alias, or the DAG is larger than `MAX_SUBST`.
pub fn subst(ar: &mut Arena, st: &mut MState, n: u32) -> u32 {
    if n == NONE {
        return NONE;
    }
    // memo: (node, result), sorted by node. Explicit work stack (`stack[..len]`).
    let mut memo: Vec<(u32, u32)> = Vec::new();
    let mut stack: Vec<u32> = Vec::new();
    stack.push(n);
    let mut len = 1usize;
    let mut bad = false;
    let mut visits = 0usize;
    while len > 0 && !bad {
        let top = stack[len - 1];
        visits += 1;
        if visits > MAX_SUBST {
            bad = true;
        } else if memo_get(&memo, top) != NONE {
            len -= 1;
        } else {
            let kids = children(ar.get(top));
            let mut pending = false;
            let mut k = 0;
            while k < 3 {
                let c = kids[k];
                if c != NONE && memo_get(&memo, c) == NONE {
                    if len < stack.len() {
                        stack[len] = c;
                    } else {
                        stack.push(c);
                    }
                    len += 1;
                    pending = true;
                }
                k += 1;
            }
            if !pending {
                let r = rebuild(ar, st, &memo, top);
                if r == NONE {
                    bad = true;
                } else {
                    memo_put(&mut memo, top, r);
                    len -= 1;
                }
            }
        }
    }
    if bad {
        NONE
    } else {
        memo_get(&memo, n)
    }
}

fn memo_find(memo: &[(u32, u32)], x: u32) -> usize {
    let mut lo = 0;
    let mut hi = memo.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if memo[mid].0 < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

fn memo_get(memo: &[(u32, u32)], x: u32) -> u32 {
    let i = memo_find(memo, x);
    if i < memo.len() && memo[i].0 == x {
        memo[i].1
    } else {
        NONE
    }
}

fn memo_put(memo: &mut Vec<(u32, u32)>, x: u32, r: u32) {
    let i = memo_find(memo, x);
    crate::certcheck_word::insert_pair(memo, i, (x, r));
}

/// The arena facts `check_mach_listed` relies on (LV, StartOb's `faEnd`), checked once at the
/// end in one linear pass: (1) every operand of node `i` is `NONE` or `< i` (children below
/// their parent, not just below the arena's length); (2) the keys of the `Fresh` nodes are
/// pairwise distinct (a bitmap over the keys; a key above `MAX_NODES` is refused, the
/// arena's counter never gets there); (3) `len <= MAX_NODES`.
#[allow(clippy::slow_vector_initialization)] // `Vec::resize`: in the Aeneas stdlib, `vec!` is not.
pub fn arena_facts_ok(ar: &Arena) -> bool {
    use crate::ssa_sym::sym::MAX_NODES;
    let len = ar.nodes.len();
    if len > MAX_NODES {
        return false;
    }
    let mut bits: Vec<u64> = Vec::new();
    bits.resize(MAX_NODES / 64 + 1, 0);
    let mut ok = true;
    let mut i = 0usize;
    while i < len && ok {
        let n = ar.nodes[i];
        let k = children(n);
        let mut j = 0;
        while j < 3 {
            if k[j] != NONE && (k[j] as usize) >= i {
                ok = false;
            }
            j += 1;
        }
        if let Node::Fresh(key) = n {
            let kk = key as usize;
            if kk > MAX_NODES {
                ok = false;
            } else {
                let w = kk / 64;
                let m = 1u64 << (kk % 64);
                if bits[w] & m != 0 {
                    ok = false;
                } else {
                    bits[w] |= m;
                }
            }
        }
        i += 1;
    }
    ok
}

/// No node at index `>= n0` is a source-value node (`Val`, the constants, `Op`, `Fails`): a
/// target step interns machine-side nodes only, so the source vocabulary a walk compares
/// against is exactly what existed before the step (LV). Checked after every target step of
/// `check_mach_listed`'s target walk; a step that made one is refused (`REJECT_SIZE`).
pub fn no_value_since(ar: &Arena, n0: usize) -> bool {
    let mut ok = true;
    let mut i = n0;
    while i < ar.nodes.len() && ok {
        match ar.nodes[i] {
            Node::Val(_)
            | Node::Int(_)
            | Node::AtomC(_)
            | Node::NilC
            | Node::FloatC(_)
            | Node::LitC(_)
            | Node::I64C(_)
            | Node::BoolC(_)
            | Node::F64C(_)
            | Node::Op(_, _, _)
            | Node::Fails(_, _, _) => ok = false,
            _ => {}
        }
        i += 1;
    }
    ok
}

/// A target step's verdict `c` after the `no_value_since` check from `n0` (`REJECT_SIZE` when
/// the step made a source-value node).
fn step_code(ar: &Arena, n0: usize, c: u8) -> u8 {
    if c != crate::opt_verify::VALID {
        c
    } else if no_value_since(ar, n0) {
        crate::opt_verify::VALID
    } else {
        crate::opt_verify::REJECT_SIZE
    }
}

/// Operand nodes of a node (`NONE` where absent).
fn children(n: Node) -> [u32; 3] {
    match n {
        Node::Op(_, a, b) => [a, b, NONE],
        Node::Fails(_, a, b) => [a, b, NONE],
        Node::Add(a, b) => [a, b, NONE],
        Node::Sub(a, b) => [a, b, NONE],
        Node::And(a, b) => [a, b, NONE],
        Node::Or(a, b) => [a, b, NONE],
        Node::Xor(a, b) => [a, b, NONE],
        Node::Mul(a, b) => [a, b, NONE],
        Node::Shift(_, a, _) => [a, NONE, NONE],
        Node::Load(a, _) => [a, NONE, NONE],
        Node::SetCC(_, a, b) => [a, b, NONE],
        Node::Opaque(_, a, b) => [a, b, NONE],
        _ => [NONE, NONE, NONE],
    }
}

fn m(memo: &[(u32, u32)], x: u32) -> u32 {
    if x == NONE {
        NONE
    } else {
        memo_get(memo, x)
    }
}

/// Node `x` with its operands replaced by their substitutions (`memo`) and leaves resolved.
fn rebuild(ar: &mut Arena, st: &mut MState, memo: &[(u32, u32)], x: u32) -> u32 {
    let n = ar.get(x);
    match leaf(n) {
        Some(Leaf::Reg(r)) => return reg_get(ar, st, r),
        Some(Leaf::Flags) => {
            if st.flags == NONE {
                st.flags = ar.fresh();
            }
            return st.flags;
        }
        Some(Leaf::Mem(a, w)) => return mem_read(ar, st, m(memo, a), w),
        None => {}
    }
    match n {
        Node::SetCC(c, a, b) => {
            // `SetCC(c, InFlags, InFlags)`: a branch on the flags before the step.
            let fa = ar.get(a) == in_flags() && ar.get(b) == in_flags();
            if fa {
                let fl = m(memo, a);
                match ar.get(fl) {
                    Node::Sub(p, q) => ar.intern(Node::SetCC(c, p, q)),
                    _ => {
                        let ci = ar.imm(c as u64);
                        ar.intern(Node::Opaque(OPQ_FLAGS_COND, ci, fl))
                    }
                }
            } else {
                ar.intern(Node::SetCC(c, m(memo, a), m(memo, b)))
            }
        }
        // Value-side operations are not machine nodes (`MachTree`): never rebuilt.
        Node::Op(..) | Node::Fails(..) => NONE,
        // Word arithmetic is rebuilt through the arena's canonical constructors (affine sums,
        // ordered commutative operands, constant folding), the same normal form the value side's
        // `wexpand` builds in; flags nodes are the exception (`subst_flags`).
        Node::Add(a, b) => ar.add(m(memo, a), m(memo, b), false),
        Node::Sub(a, b) => ar.add(m(memo, a), m(memo, b), true),
        Node::And(a, b) => ar.alu(AluOp::And, m(memo, a), m(memo, b)),
        Node::Or(a, b) => ar.alu(AluOp::Or, m(memo, a), m(memo, b)),
        Node::Xor(a, b) => ar.alu(AluOp::Xor, m(memo, a), m(memo, b)),
        Node::Mul(a, b) => ar.alu(AluOp::Mul, m(memo, a), m(memo, b)),
        Node::Shift(s, a, k) => ar.intern(Node::Shift(s, m(memo, a), k)),
        Node::Load(a, e) => ar.intern(Node::Load(m(memo, a), e)),
        Node::Opaque(o, a, b) => {
            if term_cmp_seg_of(n).is_some() {
                // The current memory: this epoch's entry memory and its writes so far.
                let n = st.mem.len() as u32;
                if st.epoch >= TERM_CMP_EPOCHS || n >= TERM_CMP_WRITES {
                    NONE
                } else {
                    let k = OPQ_TERM_CMP + 2 * (st.epoch * TERM_CMP_WRITES + n) + (o - OPQ_TERM_CMP_SEG);
                    ar.intern(Node::Opaque(k, m(memo, a), m(memo, b)))
                }
            } else {
                ar.intern(Node::Opaque(o, m(memo, a), m(memo, b)))
            }
        }
        _ => x,
    }
}

/// A flags write (`FlagsW`): `Sub(a, b)` / `Add(a, b)` keep their raw shape (the compare's two
/// operands matter, not their difference), operands substituted; `InFlags` is the current flags.
fn subst_flags(ar: &mut Arena, st: &mut MState, n: u32) -> u32 {
    match ar.get(n) {
        Node::Sub(a, b) => {
            let x = subst(ar, st, a);
            let y = subst(ar, st, b);
            if x == NONE || y == NONE {
                NONE
            } else {
                ar.intern(Node::Sub(x, y))
            }
        }
        Node::Add(a, b) => {
            let x = subst(ar, st, a);
            let y = subst(ar, st, b);
            if x == NONE || y == NONE {
                NONE
            } else {
                ar.intern(Node::Add(x, y))
            }
        }
        _ => subst(ar, st, n),
    }
}

/// The value a write stores, resolved before the step (`NONE`-valued writes clobber).
fn write_val(ar: &mut Arena, st: &mut MState, w: &Write) -> u32 {
    if w.val == NONE {
        ar.fresh()
    } else if w.loc == Loc::Flags {
        subst_flags(ar, st, w.val)
    } else {
        subst(ar, st, w.val)
    }
}

/// The address a memory write stores to, resolved before the step (`0` for other locations).
fn write_addr(ar: &mut Arena, st: &mut MState, w: &Write) -> u32 {
    match &w.loc {
        Loc::Mem { addr, .. } => subst(ar, st, *addr),
        _ => 0,
    }
}

/// A memory write narrower than a word. The model's stores are 8 bytes (`MachEv` `Store`); no
/// emitted segment writes fewer (census: 0 of 56,964 OTP `Loc::Mem` writes), so they are
/// refused, fail closed, rather than modelled.
fn narrow_mem(w: &Write) -> bool {
    match w.loc {
        Loc::Mem { width, .. } => width != 8,
        _ => false,
    }
}

/// Apply a step's writes: every value is resolved in the state before the step, then all are
/// written (`NONE`: clobber to a fresh node). `false` when a value cannot be resolved.
pub fn apply_writes(ar: &mut Arena, st: &mut MState, ws: &[Write]) -> bool {
    let mut vals: Vec<u32> = Vec::new();
    let mut addrs: Vec<u32> = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < ws.len() && ok {
        let v = write_val(ar, st, &ws[i]);
        let a = write_addr(ar, st, &ws[i]);
        if v == NONE || a == NONE || narrow_mem(&ws[i]) {
            ok = false;
        }
        vals.push(v);
        addrs.push(a);
        i += 1;
    }
    let mut i = 0;
    while i < ws.len() && ok {
        match &ws[i].loc {
            Loc::Reg(r) => reg_set(st, *r, vals[i]),
            Loc::Flags => st.flags = vals[i],
            Loc::Mem { width, .. } => st.mem.push((addrs[i], *width, vals[i])),
        }
        i += 1;
    }
    ok
}

/// Start a new epoch: drop the write list.
pub fn new_epoch(st: &mut MState) {
    st.mem = Vec::new();
    st.room = 0;
    st.heap0 = NONE;
    st.epoch += 1;
    st.epoch_regs = st.regs.clone();
}

/// Is `x` a value-layer node (it denotes a value's representation in the current heap and so
/// survives a GC's relocation)?
pub fn is_value_node(ar: &Arena, x: u32) -> bool {
    match ar.get(x) {
        Node::Val(_) => true,
        Node::Int(_) => true,
        Node::AtomC(_) => true,
        Node::NilC => true,
        Node::LitC(_) => true,
        Node::I64C(_) => true,
        Node::BoolC(_) => true,
        Node::F64C(_) => true,
        Node::Op(_, _, _) => true,
        _ => false,
    }
}

fn loc_in(ls: &[Loc], l: &Loc) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < ls.len() {
        if ls[i] == *l {
            found = true;
        }
        i += 1;
    }
    found
}

/// A one-sided GC step: roots and `kept` locations keep value-layer nodes, every other
/// register and the flags become fresh; frame slots among roots / `kept` carry over into the new
/// epoch, every other write is dropped. `false` when a root's address cannot be resolved.
pub fn apply_gc(ar: &mut Arena, st: &mut MState, roots: &[Loc], kept: &[Loc], room: u32) -> bool {
    let mut ok = true;
    // Memory roots, resolved before the epoch changes.
    let mut carry: Vec<(u32, u8, u32)> = Vec::new();
    let mut i = 0;
    while i < roots.len() + kept.len() && ok {
        let l = if i < roots.len() { &roots[i] } else { &kept[i - roots.len()] };
        if let Loc::Mem { addr, width } = l {
            let a = subst(ar, st, *addr);
            // The slot does not move with the collection: its address must be GC-stable.
            if a == NONE || !gc_stable(ar, a, st.epoch) {
                ok = false;
            } else {
                let v = mem_read(ar, st, a, *width);
                if v == NONE {
                    ok = false;
                } else if is_value_node(ar, v) || i >= roots.len() {
                    // A kept slot keeps its word: only a GC-stable node may stand for it.
                    if i >= roots.len() && !gc_stable(ar, v, st.epoch) {
                        ok = false;
                    }
                    carry.push((a, *width, v));
                }
            }
        }
        i += 1;
    }
    let mut r = 0;
    while r < st.regs.len() {
        let l = Loc::Reg(st.regs[r].0);
        let as_root = loc_in(roots, &l) && (is_value_node(ar, st.regs[r].1) || is_immediate_word(ar, st.regs[r].1));
        let keep = as_root || loc_in(kept, &l);
        // A kept register keeps its word: only a GC-stable node may stand for it.
        if keep && !as_root && !gc_stable(ar, st.regs[r].1, st.epoch) {
            ok = false;
        }
        if !keep {
            st.regs[r].1 = ar.fresh();
        }
        r += 1;
    }
    st.flags = NONE;
    gc_filter_facts(ar, st, &carry);
    new_epoch(st);
    st.mem = carry;
    if st.heap_reg != NONE && room > 0 {
        st.heap0 = reg_get(ar, st, st.heap_reg);
        st.room = room as i64;
    }
    ok
}

/// Most nodes `gc_stable` visits (more: not stable, fail-closed).
pub const GC_STABLE_MAX: usize = 256;

/// Is node `x` (kept unchanged across a GC in epoch `epoch`) a word the collection cannot change:
/// built only from the leaves `Imm`, `Fresh`, `SpEntry`, `Ctx`, `Csr`, `XRet`, `XEntry`,
/// `PrimDesc`, `Literal` and loads of an earlier epoch, through word arithmetic (`Add`, `Sub`,
/// `And`, `Or`, `Xor`, `Mul`, `Shift`, `SetCC`)? A value node (`Val`, `Op`, `Fails`, a
/// constant) depends on the heap the GC moves (an interior pointer `Add(Val x, 8)`), and so does
/// a load of the current epoch; anything else (`CallRet`, `CallExc`, `Opaque`) is not known
/// stable. Iterative (an explicit work list, children first in arena order), bounded by
/// `GC_STABLE_MAX`.
pub fn gc_stable(ar: &Arena, x: u32, epoch: u32) -> bool {
    let mut work: Vec<u32> = Vec::new();
    work.push(x);
    let mut ok = true;
    let mut i = 0;
    while i < work.len() && ok {
        if work.len() > GC_STABLE_MAX {
            ok = false;
        } else {
            ok = gc_stable_node(ar, work[i], epoch, &mut work);
        }
        i += 1;
    }
    ok
}

/// One node of `gc_stable`: false if it is not allowed; its operands (not yet listed) are
/// appended to `work`.
fn gc_stable_node(ar: &Arena, n: u32, epoch: u32, work: &mut Vec<u32>) -> bool {
    if n == NONE || (n as usize) >= ar.nodes.len() {
        return false;
    }
    match ar.get(n) {
        Node::Imm(_) | Node::Fresh(_) | Node::SpEntry | Node::Ctx | Node::Csr(_) | Node::XRet => true,
        Node::XEntry(_) | Node::PrimDesc(_) | Node::Literal(_) => true,
        // A load of an earlier epoch reads memory the collection did not change, but only at an
        // address that did not move: its address must be stable too.
        Node::Load(a, e) => {
            if e < epoch {
                gc_list(work, a);
                true
            } else {
                false
            }
        }
        Node::Add(a, b) | Node::Sub(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) | Node::Mul(a, b) => {
            gc_list(work, a);
            gc_list(work, b);
            true
        }
        Node::Shift(_, a, _) => {
            gc_list(work, a);
            true
        }
        Node::SetCC(_, a, b) => {
            gc_list(work, a);
            gc_list(work, b);
            true
        }
        _ => false,
    }
}

/// Append `n` to `work` unless it is already there.
fn gc_list(work: &mut Vec<u32>, n: u32) {
    let mut seen = false;
    let mut i = 0;
    while i < work.len() {
        seen |= work[i] == n;
        i += 1;
    }
    if !seen {
        work.push(n);
    }
}

/// Is `x` a constant word with an immediate primary tag (`0b11`: small, atom, pid, port, nil)?
/// A collection never moves such a root: its word is the same after the GC.
pub fn is_immediate_word(ar: &Arena, x: u32) -> bool {
    match ar.get(x) {
        Node::Imm(c) => c & crate::abi::TAG_PRIMARY_MASK == crate::abi::TAG_PRIMARY_IMMED,
        _ => false,
    }
}

/// What the walk stops at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ev {
    /// Step `step` is a barrier: `args` resolved; the caller pairs it, then calls
    /// `finish_barrier` with the shared result nodes.
    Barrier { step: u32, op: u32, imm: Vec<u64>, args: Vec<u32> },
    /// A branch at step `step`: `cond` resolved, `taken` the certificate's choice.
    Branch { step: u32, cond: u32, taken: bool },
    /// A fallible float step's failure predicate (resolved) at `step`; `failed`: the choice
    /// took the failure exit (the path ends there).
    Fails { step: u32, fails: u32, failed: bool },
    /// A `Gc` step was applied.
    Gc { step: u32 },
    /// The segment ended: `end` with its nodes resolved.
    End { step: u32, end: SegEnd },
    /// Rejected with this code.
    Bad(u8),
}

/// Cursor of a walk: the next step and the next certificate choice.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cursor {
    pub step: u32,
    pub choice: u32,
}

fn resolve_all(ar: &mut Arena, st: &mut MState, xs: &[u32]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        out.push(subst(ar, st, xs[i]));
        i += 1;
    }
    out
}

fn any_none(xs: &[u32]) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < xs.len() {
        if xs[i] == NONE {
            found = true;
        }
        i += 1;
    }
    found
}

fn resolve_end(ar: &mut Arena, st: &mut MState, e: &SegEnd) -> Option<SegEnd> {
    match e {
        SegEnd::Edge { block, args } => {
            let a = resolve_all(ar, st, args);
            if any_none(&a) {
                None
            } else {
                Some(SegEnd::Edge { block: *block, args: a })
            }
        }
        SegEnd::Return { vals } => {
            let a = resolve_all(ar, st, vals);
            if any_none(&a) {
                None
            } else {
                Some(SegEnd::Return { vals: a })
            }
        }
        SegEnd::TailCall { callee, imm, args } => {
            let a = resolve_all(ar, st, args);
            let c = match callee {
                crate::opt_verify::seg::Callee::Ind(n) => {
                    let x = subst(ar, st, *n);
                    crate::opt_verify::seg::Callee::Ind(x)
                }
                other => other.clone(),
            };
            let cbad = match &c {
                crate::opt_verify::seg::Callee::Ind(x) => *x == NONE,
                _ => false,
            };
            if any_none(&a) || cbad {
                None
            } else {
                Some(SegEnd::TailCall { callee: c, imm: imm.clone(), args: a })
            }
        }
        SegEnd::Raise { class, reason } => {
            let c = subst(ar, st, *class);
            let r = subst(ar, st, *reason);
            if c == NONE || r == NONE {
                None
            } else {
                Some(SegEnd::Raise { class: c, reason: r })
            }
        }
        SegEnd::Unreachable => Some(SegEnd::Unreachable),
    }
}

fn end_of(s: &Segment, step: u32) -> Option<SegEnd> {
    let mut out = None;
    let mut i = 0;
    while i < s.ends.len() {
        if s.ends[i].0 == step {
            out = Some(s.ends[i].1.clone());
        }
        i += 1;
    }
    out
}

/// Advance the walk of segment `s` from `cur` to the next event, following `choices`
/// (0 = `then` / no failure, 1 = `else` / failure exit). The segment must have passed
/// `seg::check_segment` (indices increase, so the walk terminates).
pub fn next_event(ar: &mut Arena, s: &Segment, st: &mut MState, choices: &[u32], cur: &mut Cursor) -> Ev {
    let mut ev = Ev::Bad(CM_SEGMENT);
    let mut running = true;
    while running {
        let i = cur.step;
        if i == NONE || (i as usize) >= s.steps.len() {
            ev = Ev::Bad(CM_SEGMENT);
            running = false;
        } else {
            let stp = &s.steps[i as usize];
            match &stp.kind {
                StepKind::Stutter | StepKind::Join => {
                    if !apply_writes(ar, st, &stp.writes) {
                        ev = Ev::Bad(CM_ALIAS);
                        running = false;
                    } else {
                        cur.step = stp.next;
                    }
                }
                StepKind::Float => {
                    if stp.fails != NONE {
                        if (cur.choice as usize) >= choices.len() || choices[cur.choice as usize] > 1 {
                            ev = Ev::Bad(CM_CHOICE);
                        } else {
                            let failed = choices[cur.choice as usize] == 1;
                            cur.choice += 1;
                            let p = subst(ar, st, stp.fails);
                            if p == NONE {
                                ev = Ev::Bad(CM_ALIAS);
                            } else {
                                if !failed && !apply_writes(ar, st, &stp.writes) {
                                    ev = Ev::Bad(CM_ALIAS);
                                } else {
                                    ev = Ev::Fails { step: i, fails: p, failed };
                                    if !failed {
                                        cur.step = stp.next;
                                    } else {
                                        cur.step = NONE;
                                    }
                                }
                            }
                        }
                        running = false;
                    } else if !apply_writes(ar, st, &stp.writes) {
                        ev = Ev::Bad(CM_ALIAS);
                        running = false;
                    } else {
                        cur.step = stp.next;
                    }
                }
                StepKind::Barrier { op, imm, args, .. } => {
                    let a = resolve_all(ar, st, args);
                    if any_none(&a) {
                        ev = Ev::Bad(CM_ALIAS);
                    } else {
                        ev = Ev::Barrier { step: i, op: *op, imm: imm.clone(), args: a };
                    }
                    running = false;
                }
                StepKind::Gc { roots, kept, room, .. } => {
                    if !apply_gc(ar, st, roots, kept, *room) {
                        ev = Ev::Bad(CM_ALIAS);
                    } else {
                        ev = Ev::Gc { step: i };
                        cur.step = stp.next;
                    }
                    running = false;
                }
                StepKind::Branch { cond, then_step, else_step } => {
                    if (cur.choice as usize) >= choices.len() || choices[cur.choice as usize] > 1 {
                        ev = Ev::Bad(CM_CHOICE);
                    } else {
                        let taken = choices[cur.choice as usize] == 0;
                        cur.choice += 1;
                        let c = subst(ar, st, *cond);
                        if c == NONE {
                            ev = Ev::Bad(CM_ALIAS);
                        } else {
                            ev = Ev::Branch { step: i, cond: c, taken };
                            branch_facts(ar, st, c, taken);
                            cur.step = if taken { *then_step } else { *else_step };
                        }
                    }
                    running = false;
                }
                StepKind::End => {
                    match end_of(s, i) {
                        Some(e) => match resolve_end(ar, st, &e) {
                            Some(r) => ev = Ev::End { step: i, end: r },
                            None => ev = Ev::Bad(CM_ALIAS),
                        },
                        None => ev = Ev::Bad(CM_SEGMENT),
                    }
                    running = false;
                }
            }
        }
    }
    ev
}

/// May the barrier `op` (Mach side) collect garbage? Every call barrier: a direct call to a
/// compiled function (T7), a BIF reached through the `CallBifDirect` thunk (the thunk itself
/// collects, `collect_wanted_at_call`) or through apply, an indirect call, a send. Without the
/// runtime-entry table (K2's `RT_ENTRIES`) nothing is known not to collect, so every barrier
/// does (fail-closed); a barrier that does not collect must carry no roots.
pub fn barrier_collects(op: u32) -> bool {
    let _ = op;
    true
}

/// `finish_barrier`'s collection rule for barrier step `kind` (P1, rule (R)): if the barrier may
/// collect, every register keeps its node only if that node
/// cannot be moved by the collection: at a root location, a value node (the collector relocates
/// the root and the value's representation moves with it) or a GC-stable word; elsewhere, a
/// GC-stable word (`gc_stable`). Any other register is bound to a fresh node. A frame slot among
/// the roots carries its node into the barrier's new epoch (`carry`, as `apply_gc`'s) when that
/// node is a value node or GC-stable and its address is GC-stable; every other memory word is
/// dropped with the epoch. A barrier that does not collect must have no roots. False: refused
/// (a root's address cannot be resolved, or is not GC-stable).
pub fn barrier_gc_step(
    ar: &mut Arena,
    st: &mut MState,
    kind: &StepKind,
) -> Option<Vec<(u32, u8, u32)>> {
    match kind {
        StepKind::Barrier { op, roots, .. } => {
            if barrier_collects(*op) {
                barrier_gc(ar, st, roots)
            } else if roots.is_empty() {
                Some(Vec::new())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The rule of `barrier_gc_step` for a collecting barrier with safepoint `roots`: the frame-slot
/// roots it carries (`carry`, resolved before the registers change), then the register rule.
/// False: a root's address cannot be resolved or is not GC-stable.
#[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates (no `||` of calls).
pub fn barrier_gc(
    ar: &mut Arena,
    st: &mut MState,
    roots: &[Loc],
) -> Option<Vec<(u32, u8, u32)>> {
    let epoch = st.epoch;
    let mut ok = true;
    let mut carry: Vec<(u32, u8, u32)> = Vec::new();
    let slots = mem_locs(roots);
    let mut i = 0;
    while i < slots.len() && ok {
        let (addr, w) = slots[i];
        let a = subst(ar, st, addr);
        // The slot does not move with the collection: its address must be GC-stable.
        if a == NONE {
            ok = false;
        } else if !gc_stable(ar, a, epoch) {
            ok = false;
        } else {
            let v = mem_read(ar, st, a, w);
            if v == NONE {
                ok = false;
            } else if is_value_node(ar, v) {
                carry.push((a, w, v));
            } else if gc_stable(ar, v, epoch) {
                carry.push((a, w, v));
            }
        }
        i += 1;
    }
    let mut r = 0;
    while r < st.regs.len() {
        // Registers the barrier writes too: their old node must not keep facts (the filter
        // below reads the registers), and the write binds them afterwards anyway.
        let l = Loc::Reg(st.regs[r].0);
        let v = st.regs[r].1;
        let keep = if loc_in(roots, &l) {
            is_value_node(ar, v) || gc_stable(ar, v, epoch)
        } else {
            gc_stable(ar, v, epoch)
        };
        if !keep {
            st.regs[r].1 = ar.fresh();
        }
        r += 1;
    }
    gc_filter_facts(ar, st, &carry);
    if ok {
        Some(carry)
    } else {
        None
    }
}

/// The memory locations among `ls`, as `(address node, width)`.
fn mem_locs(ls: &[Loc]) -> Vec<(u32, u8)> {
    let mut out: Vec<(u32, u8)> = Vec::new();
    let mut i = 0;
    while i < ls.len() {
        match &ls[i] {
            Loc::Mem { addr, width } => out.push((*addr, *width)),
            _ => {}
        }
        i += 1;
    }
    out
}

/// The facts of `st.tags` / `st.terms` / `st.sizes` that survive a collection (after its register
/// rule, before the epoch changes): only those about a GC-stable node or a root value the
/// collection keeps (a node still held by a register, or by a carried memory word `carry`; the
/// collector copies a root's object whole, so its tag and header arity stay). A fact about any
/// other node may be about a value the collection freed, and is dropped.
pub fn gc_filter_facts(ar: &Arena, st: &mut MState, carry: &[(u32, u8, u32)]) {
    let epoch = st.epoch;
    let mut tags: Vec<(u32, u64)> = Vec::new();
    let mut i = 0;
    while i < st.tags.len() {
        if gc_keeps_node(ar, st, carry, st.tags[i].0, epoch) {
            tags.push(st.tags[i]);
        }
        i += 1;
    }
    let mut terms: Vec<u32> = Vec::new();
    let mut j = 0;
    while j < st.terms.len() {
        if gc_keeps_node(ar, st, carry, st.terms[j], epoch) {
            terms.push(st.terms[j]);
        }
        j += 1;
    }
    let mut sizes: Vec<(u32, i64)> = Vec::new();
    let mut k = 0;
    while k < st.sizes.len() {
        if gc_keeps_node(ar, st, carry, st.sizes[k].0, epoch) {
            sizes.push(st.sizes[k]);
        }
        k += 1;
    }
    st.tags = tags;
    st.terms = terms;
    st.sizes = sizes;
}

/// Does node `x` survive the collection: GC-stable, or held by a register or a carried word?
fn gc_keeps_node(ar: &Arena, st: &MState, carry: &[(u32, u8, u32)], x: u32, epoch: u32) -> bool {
    let mut held = false;
    let mut r = 0;
    while r < st.regs.len() {
        if st.regs[r].1 == x {
            held = true;
        }
        r += 1;
    }
    let mut c = 0;
    while c < carry.len() {
        if carry[c].2 == x {
            held = true;
        }
        c += 1;
    }
    held || gc_stable(ar, x, epoch)
}

/// Finish barrier step `step` after pairing: its writes take the shared result nodes `results`
/// (one per non-clobber write, in order; clobbers become fresh on this side only), then a new
/// epoch starts. `false` when the counts differ.
pub fn finish_barrier(ar: &mut Arena, s: &Segment, st: &mut MState, step: u32, results: &[u32], cur: &mut Cursor) -> bool {
    let stp = &s.steps[step as usize];
    let mut ws: Vec<Write> = Vec::new();
    let mut k = 0;
    let mut i = 0;
    let mut ok = true;
    while i < stp.writes.len() && ok {
        let w = &stp.writes[i];
        if w.val == NONE {
            ws.push(Write { loc: w.loc.clone(), val: NONE });
        } else if k < results.len() {
            ws.push(Write { loc: w.loc.clone(), val: results[k] });
            k += 1;
        } else {
            ok = false;
        }
        i += 1;
    }
    if ok && k == results.len() {
        // A barrier that may collect: the registers keep their node only if
        // the collection cannot change their word (`barrier_gc`), before the epoch changes.
        let carry = match barrier_gc_step(ar, st, &stp.kind) {
            Some(c) => c,
            None => return false,
        };
        // Barrier writes go to registers / flags (results are fresh shared nodes, no leaves);
        // memory written by the callee is covered by the new epoch, except the carried roots.
        // The callee may change the flags (both ABIs clobber them): unknown after the call, as
        // after a `Gc` step, whether or not the step lists a flags write.
        new_epoch(st);
        st.mem = carry;
        st.flags = NONE;
        let mut t = 0;
        while t < results.len() {
            st.terms.push(results[t]);
            t += 1;
        }
        let mut j = 0;
        while j < ws.len() && ok {
            let v = if ws[j].val == NONE { ar.fresh() } else { ws[j].val };
            match &ws[j].loc {
                Loc::Reg(r) => reg_set(st, *r, v),
                Loc::Flags => st.flags = NONE,
                Loc::Mem { .. } => ok = false,
            }
            j += 1;
        }
        // The new epoch starts with the registers as the call returns them (its writes bound).
        st.epoch_regs = st.regs.clone();
        cur.step = stp.next;
        ok
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opt_verify::seg::{SymStep, Write};

    fn step(kind: StepKind, writes: Vec<Write>, next: u32) -> SymStep {
        SymStep { kind, writes, fails: NONE, exit: NONE, next }
    }

    /// `arena_facts_ok`: a built arena passes; a kid at or above its node, two `Fresh` nodes
    /// with one key, or a key past `MAX_NODES` fails.
    #[test]
    fn arena_facts_kids_below_self_fresh_distinct() {
        fn built() -> (Arena, u32) {
            let mut ar = Arena::new();
            let a = ar.fresh();
            let b = ar.fresh();
            let s = ar.intern(Node::Add(a, b));
            let _ = ar.intern(Node::Op(3, s, NONE));
            (ar, a)
        }
        let (ar, _) = built();
        assert!(!ar.overflow && arena_facts_ok(&ar));

        let (mut self_kid, a) = built();
        let me = self_kid.nodes.len() as u32;
        self_kid.nodes.push(Node::Add(a, me));
        assert!(!arena_facts_ok(&self_kid));

        let (mut dup, a) = built();
        let k = match dup.nodes[a as usize] {
            Node::Fresh(k) => k,
            _ => panic!("fresh"),
        };
        dup.nodes.push(Node::Fresh(k));
        assert!(!arena_facts_ok(&dup));

        let (mut far, _) = built();
        far.nodes.push(Node::Fresh(u32::MAX));
        assert!(!arena_facts_ok(&far));

        // A value node's operands are kids too: `Op` / `Fails` pointing at themselves.
        let mks: [fn(u32, u32) -> Node; 2] = [|v, me| Node::Op(3, v, me), |v, me| Node::Fails(3, me, v)];
        for mk in mks {
            let (mut vk, a) = built();
            let me = vk.nodes.len() as u32;
            vk.nodes.push(mk(a, me));
            assert!(!arena_facts_ok(&vk));
        }
    }

    /// `no_value_since`: machine-side nodes after `n0` pass; a source-value node after `n0`
    /// fails; one before `n0` does not count.
    #[test]
    fn no_value_since_only_machine_nodes() {
        fn built() -> (Arena, u32, usize) {
            let mut ar = Arena::new();
            let v = ar.val(0);
            let n0 = ar.nodes.len();
            let a = ar.fresh();
            let _ = ar.intern(Node::Add(a, v));
            (ar, v, n0)
        }
        let (ar, v, n0) = built();
        assert!(no_value_since(&ar, n0));
        assert!(!no_value_since(&ar, 0));
        for n in [Node::Val(7), Node::Int(1), Node::NilC, Node::BoolC(true), Node::Op(3, v, NONE), Node::Fails(3, v, NONE)] {
            let (mut b, _, n0) = built();
            let _ = b.intern(n);
            assert!(!no_value_since(&b, n0));
            assert!(no_value_since(&b, b.nodes.len()));
        }
    }

    #[test]
    fn read_then_write_and_flags_compare() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let r1 = ar.intern(in_reg(1));
        let sum = ar.intern(Node::Add(r0, r1));
        let cmp = ar.intern(Node::Sub(r0, r1));
        let fl = ar.intern(in_flags());
        let cond = ar.intern(Node::SetCC(2, fl, fl));
        // swap r0/r1 in one step (read-then-write), then r2 = r0 + r1, flags = cmp r0 r1, branch.
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: r1 }, Write { loc: Loc::Reg(1), val: r0 }], 1),
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(2), val: sum }, Write { loc: Loc::Flags, val: cmp }], 2),
                step(StepKind::Branch { cond, then_step: 3, else_step: 4 }, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(3, SegEnd::Return { vals: alloc::vec![r2(&mut ar)] }), (4, SegEnd::Unreachable)],
        };
        let a = ar.val(10);
        let b = ar.val(11);
        let mut st = MState::new();
        reg_set(&mut st, 0, a);
        reg_set(&mut st, 1, b);
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[0], &mut cur);
        let want = ar.intern(Node::SetCC(2, b, a));
        assert_eq!(ev, Ev::Branch { step: 2, cond: want, taken: true });
        let ev2 = next_event(&mut ar, &s, &mut st, &[0], &mut cur);
        let sum2 = ar.add(b, a, false);
        assert_eq!(ev2, Ev::End { step: 3, end: SegEnd::Return { vals: alloc::vec![sum2] } });
    }

    fn r2(ar: &mut Arena) -> u32 {
        ar.intern(in_reg(2))
    }

    /// A fallible float step takes one choice: 0 applies its writes and goes on, 1 takes the
    /// failure exit with no writes and ends the walk; the event carries the resolved failure
    /// predicate. A missing or out-of-range choice, and a cursor past the steps, are refused.
    #[test]
    fn fallible_float_step_takes_a_choice() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let rr2 = r2(&mut ar);
        let s = Segment {
            steps: alloc::vec![
                SymStep { kind: StepKind::Float, writes: alloc::vec![Write { loc: Loc::Reg(2), val: r0 }], fails: r0, exit: NONE, next: 1 },
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![rr2] })],
        };
        let a = ar.val(10);
        let start = || {
            let mut st = MState::new();
            reg_set(&mut st, 0, a);
            st
        };
        // No failure: writes applied, walk goes on to the end.
        let mut st = start();
        let mut cur = Cursor { step: 0, choice: 0 };
        assert_eq!(next_event(&mut ar, &s, &mut st, &[0], &mut cur), Ev::Fails { step: 0, fails: a, failed: false });
        assert_eq!((cur.step, cur.choice), (1, 1));
        assert_eq!(reg_get(&mut ar, &mut st, 2), a);
        assert_eq!(next_event(&mut ar, &s, &mut st, &[0], &mut cur), Ev::End { step: 1, end: SegEnd::Return { vals: alloc::vec![a] } });
        // Failure: no writes, the walk ends.
        let mut st = start();
        let mut cur = Cursor { step: 0, choice: 0 };
        assert_eq!(next_event(&mut ar, &s, &mut st, &[1], &mut cur), Ev::Fails { step: 0, fails: a, failed: true });
        assert_eq!((cur.step, cur.choice), (NONE, 1));
        assert_ne!(reg_get(&mut ar, &mut st, 2), a);
        assert_eq!(next_event(&mut ar, &s, &mut st, &[1], &mut cur), Ev::Bad(CM_SEGMENT));
        // Bad choices, and a cursor past the steps.
        let mut st = start();
        assert_eq!(next_event(&mut ar, &s, &mut st, &[], &mut Cursor { step: 0, choice: 0 }), Ev::Bad(CM_CHOICE));
        assert_eq!(next_event(&mut ar, &s, &mut st, &[2], &mut Cursor { step: 0, choice: 0 }), Ev::Bad(CM_CHOICE));
        assert_eq!(next_event(&mut ar, &s, &mut st, &[0], &mut Cursor { step: 5, choice: 0 }), Ev::Bad(CM_SEGMENT));
    }
    /// A term comparison reads the current memory: the result is `TermCmp(exact, a, b, e, n)`
    /// with `n` the writes of the epoch so far; no epoch boundary, so reads before and after it
    /// keep their epoch, and the branch takes the sign test of exactly that node.
    #[test]
    fn term_cmp_reads_the_current_memory() {
        use crate::opt_verify::seg::check_segment;
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let r1 = ar.intern(in_reg(1));
        let r2n = ar.intern(in_reg(2));
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm((-8i64) as u64);
        let slot = ar.add(sp, k, false);
        let tc = ar.intern(term_cmp_seg(0, r1, r2n));
        let r0 = ar.intern(in_reg(0));
        let z = ar.imm(0);
        let cmp = ar.intern(Node::Sub(r0, z));
        let fl = ar.intern(in_flags());
        let lt = ar.intern(Node::SetCC(cond_code(crate::mach::Cond::Lt), fl, fl));
        let rd = ar.intern(in_mem(slot, 8));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: slot, width: 8 }, val: r1 }], 1),
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: tc }, Write { loc: Loc::Reg(3), val: NONE }], 2),
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }, Write { loc: Loc::Reg(5), val: rd }], 3),
                step(StepKind::Branch { cond: lt, then_step: 4, else_step: 5 }, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(4, SegEnd::Unreachable), (5, SegEnd::Unreachable)],
        };
        assert!(check_segment(&ar, &s));
        let a = ar.val(10);
        let b = ar.val(11);
        let mut st = MState::new();
        reg_set(&mut st, 1, a);
        reg_set(&mut st, 2, b);
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[0], &mut cur);
        assert_eq!(st.epoch, 0);
        // One write (the slot) before the comparison: `n = 1`.
        let t = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2, a, b));
        assert_eq!(term_cmp_of(ar.get(t)), Some((0, a, b, 0, 1)));
        assert_eq!(reg_get(&mut ar, &mut st, 0), t);
        // The slot written before the comparison keeps its value.
        assert_eq!(reg_get(&mut ar, &mut st, 5), a);
        // A slot never written: the epoch's entry memory, the same node as before the call.
        let k16 = ar.imm((-16i64) as u64);
        let other = ar.add(sp, k16, false);
        let ld = ar.intern(Node::Load(other, 0));
        assert_eq!(mem_read(&mut ar, &st, other, 8), ld);
        // A later write to the slot: the read takes the new value (the list is appended to).
        let slot2 = ar.add(sp, k, false);
        let ws = alloc::vec![Write { loc: Loc::Mem { addr: slot2, width: 8 }, val: r2n }];
        assert!(apply_writes(&mut ar, &mut st, &ws));
        assert_eq!(mem_read(&mut ar, &st, slot2, 8), b);
        let want = ar.intern(Node::SetCC(cond_code(crate::mach::Cond::Lt), t, z));
        assert_eq!(ev, Ev::Branch { step: 3, cond: want, taken: true });
        // The segment form anywhere but a register write's value is not a machine tree.
        let one = ar.imm(1);
        let nested = ar.intern(Node::Add(tc, one));
        let bad = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: nested }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(!check_segment(&ar, &bad));
        let in_flags_w = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: tc }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(!check_segment(&ar, &in_flags_w));
        // The resolved form is the checker's own: never a machine tree.
        let resolved = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: t }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(!check_segment(&ar, &resolved));
    }

    #[test]
    fn term_eq_fast_paths() {
        use crate::ssa_sym::ssa::OP_CMP;
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let v = ar.val(2);
        let l = ar.intern(Node::Literal(7));
        let eq = cond_code(crate::mach::Cond::Eq);
        // Equal words: `=:=` and `==` hold; a literal that they differ decides nothing.
        let same = ar.intern(Node::SetCC(eq, v, l));
        assert!(path_check::term_eq_fast_rule(&mut ar, OP_CMP, v, l, same, true, true));
        assert!(path_check::term_eq_fast_rule(&mut ar, OP_CMP + 2, v, l, same, true, true));
        assert!(path_check::term_eq_fast_rule(&mut ar, OP_CMP + 1, v, l, same, true, false));
        assert!(!path_check::term_eq_fast_rule(&mut ar, OP_CMP, v, l, same, false, false));
        // Different primary tags: `=:=` false, but not `==` (a small and a float can be `==`).
        let three = ar.imm(3);
        let zero = ar.imm(0);
        let x = ar.alu(AluOp::Xor, l, v);
        let t = ar.alu(AluOp::And, three, x);
        let ne = cond_code(crate::mach::Cond::Ne);
        let tags_ne = ar.intern(Node::SetCC(ne, t, zero));
        assert!(path_check::term_eq_fast_rule(&mut ar, OP_CMP, v, l, tags_ne, true, false));
        assert!(path_check::term_eq_fast_rule(&mut ar, OP_CMP + 1, v, l, tags_ne, true, true));
        assert!(!path_check::term_eq_fast_rule(&mut ar, OP_CMP + 2, v, l, tags_ne, true, false));
        // An immediate is not a literal-pool term (for `=:=`); against another value, no.
        let ta = ar.alu(AluOp::And, v, three);
        let imm = ar.intern(Node::SetCC(eq, ta, three));
        assert!(path_check::term_eq_fast_rule(&mut ar, OP_CMP, v, l, imm, true, false));
        let w = ar.val(3);
        assert!(!path_check::term_eq_fast_rule(&mut ar, OP_CMP, v, w, imm, true, false));
    }

    #[test]
    fn term_cmp_rule_takes_the_sign_test() {
        use crate::ssa_sym::ssa::OP_CMP;
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let a = ar.val(1);
        let b = ar.val(2);
        let z = ar.imm(0);
        let t0 = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * 3, a, b));
        let t1 = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * 3 + 1, a, b));
        let lt = cond_code(crate::mach::Cond::Lt);
        let eq = cond_code(crate::mach::Cond::Eq);
        let l_lt = ar.intern(Node::SetCC(lt, t0, z));
        let l_eq0 = ar.intern(Node::SetCC(eq, t0, z));
        let l_eq1 = ar.intern(Node::SetCC(eq, t1, z));
        // `<` holds when the literal holds; `>=` when it does not.
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, true, 0));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 5, a, b, l_lt, true, false, 0));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, false, 0));
        // Operands in order only.
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, b, a, l_lt, true, true, 0));
        // `==` needs the non-exact comparison, `=:=` the exact one.
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 2, a, b, l_eq0, true, true, 0));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 2, a, b, l_eq1, true, true, 0));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP, a, b, l_eq1, true, true, 0));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 1, a, b, l_eq1, true, false, 0));
        // The sign test against 0 only; another kind of node, no.
        let one = ar.imm(1);
        let l_one = ar.intern(Node::SetCC(lt, t0, one));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_one, true, true, 0));
        let l_word = ar.intern(Node::SetCC(lt, a, b));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_word, true, true, 0));
        // A comparison of an earlier epoch than the literal's: refused (NODE-ID 2).
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, true, 1));
        let t_e1 = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * (TERM_CMP_WRITES + 3), a, b));
        let l_e1 = ar.intern(Node::SetCC(lt, t_e1, z));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_e1, true, true, 1));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_e1, true, true, 0));
    }


    #[test]
    fn disjoint_is_modular() {
        // Offsets near the wrap-around: [b + 2^63 - 3, +8) and [b + 2^63 - 1, +8) overlap.
        let mut ar = Arena::new();
        let b = ar.val(1);
        let ka = ar.imm((i64::MAX - 2) as u64);
        let kb = ar.imm(i64::MAX as u64);
        let a1 = ar.intern(Node::Add(b, ka));
        let a2 = ar.intern(Node::Add(b, kb));
        assert!(!disjoint(&ar, a1, 8, a2, 8));
        assert!(!disjoint(&ar, a2, 8, a1, 8));
        // [b - 8, +8) and [b, +8) are disjoint; [b - 4, +8) and [b, +8) are not.
        let k8 = ar.imm(8);
        let k4 = ar.imm(4);
        let m8 = ar.intern(Node::Sub(b, k8));
        let m4 = ar.intern(Node::Sub(b, k4));
        let z = ar.imm(0);
        let b0 = ar.intern(Node::Add(b, z));
        assert!(disjoint(&ar, m8, 8, b0, 8));
        assert!(!disjoint(&ar, m4, 8, b0, 8));
        // Sub of i64::MIN wraps to the same address as Add of it.
        let kmin = ar.imm(i64::MIN as u64);
        let s = ar.intern(Node::Sub(b, kmin));
        let t = ar.intern(Node::Add(b, kmin));
        assert!(!disjoint(&ar, s, 8, t, 8));
    }

    #[test]
    fn gc_keeps_immediate_roots_only() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let atom = ar.imm(139);
        let boxed = ar.imm(0x1002);
        reg_set(&mut st, 1, atom);
        reg_set(&mut st, 2, boxed);
        reg_set(&mut st, 3, atom);
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(1), Loc::Reg(2)], &[], 0));
        // An immediate root keeps its word; a boxed-looking constant root and a non-root do not.
        assert_eq!(reg_get(&mut ar, &mut st, 1), atom);
        assert_ne!(reg_get(&mut ar, &mut st, 2), boxed);
        assert_ne!(reg_get(&mut ar, &mut st, 3), atom);
    }

    #[test]
    fn memory_versioned_and_aliasing_rejects() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let ctx = ar.intern(Node::Ctx);
        let k8 = ar.imm(8);
        let k16 = ar.imm(16);
        let s8 = ar.intern(Node::Add(sp, k8));
        let s16 = ar.intern(Node::Add(sp, k16));
        let c8 = ar.intern(Node::Add(ctx, k8));
        let x = ar.val(1);
        let y = ar.val(2);
        let mut st = MState::new();
        st.mem.push((s8, 8, x));
        st.mem.push((s16, 8, y));
        assert_eq!(mem_read(&mut ar, &st, s8, 8), x);
        // ctx is a different base: no region clause, so the frame writes may alias it.
        assert_eq!(mem_read(&mut ar, &st, c8, 8), NONE);
        // with no write at another base, a ctx read is the entry memory's.
        let mut st3 = MState::new();
        st3.mem.push((c8, 8, x));
        let c16 = ar.intern(Node::Add(ctx, k16));
        let l = mem_read(&mut ar, &st3, c16, 8);
        assert_eq!(ar.get(l), Node::Load(c16, 0));
        // an unknown base may alias the frame: reject.
        let h = ar.val(3);
        let h8 = ar.intern(Node::Add(h, k8));
        st.mem.push((h8, 8, x));
        assert_eq!(mem_read(&mut ar, &st, s8, 8), NONE);
        // overlapping width at the same base: reject.
        let mut st2 = MState::new();
        st2.mem.push((s8, 8, x));
        let k12 = ar.imm(12);
        let s12 = ar.intern(Node::Add(sp, k12));
        assert_eq!(mem_read(&mut ar, &st2, s12, 8), NONE);
    }

    #[test]
    fn segments_carry_machine_trees_only() {
        use crate::opt_verify::seg::{check_segment, SymStep, Write};
        let seg = |val: u32| Segment {
            steps: alloc::vec![
                SymStep { kind: StepKind::Float, writes: alloc::vec![Write { loc: Loc::Reg(0), val }], fails: NONE, exit: NONE, next: 1 },
                SymStep { kind: StepKind::End, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE },
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm(8);
        let a = ar.intern(Node::Add(sp, k));
        let rd = ar.intern(in_mem(a, 8));
        let r1 = ar.intern(in_reg(1));
        let sum = ar.intern(Node::Add(rd, r1));
        assert!(check_segment(&ar, &seg(sum)));
        // A src value constant is not a machine word.
        let atom = ar.intern(Node::AtomC(3));
        assert!(!check_segment(&ar, &seg(atom)));
        let v = ar.val(0);
        assert!(!check_segment(&ar, &seg(v)));
        // A value-side operation, a raw `Load`, a checker-only `Opaque`, a bad shift code.
        let op = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_ADD_TERM, r1, r1));
        assert!(!check_segment(&ar, &seg(op)));
        let ld = ar.intern(Node::Load(a, 0));
        assert!(!check_segment(&ar, &seg(ld)));
        let fc = ar.intern(Node::Opaque(OPQ_FLAGS_COND, r1, r1));
        assert!(!check_segment(&ar, &seg(fc)));
        let sh = ar.intern(Node::Shift(7, r1, 3));
        assert!(!check_segment(&ar, &seg(sh)));
        // Memory reads of width 1, 2, 4, 8 only.
        let rd3 = ar.intern(in_mem(a, 3));
        assert!(!check_segment(&ar, &seg(rd3)));
        let rd4 = ar.intern(in_mem(a, 4));
        assert!(check_segment(&ar, &seg(rd4)));
        // The flags leaf: as both operands of a `SetCC` only.
        let fl = ar.intern(in_flags());
        let br = ar.intern(Node::SetCC(0, fl, fl));
        assert!(check_segment(&ar, &seg(br)));
        let half = ar.intern(Node::SetCC(0, fl, r1));
        assert!(!check_segment(&ar, &seg(half)));
        let addf = ar.intern(Node::Add(fl, r1));
        assert!(!check_segment(&ar, &seg(addf)));
        // Nested under an end too.
        let mut s2 = seg(sum);
        s2.ends = alloc::vec![(1, SegEnd::Return { vals: alloc::vec![op] })];
        assert!(!check_segment(&ar, &s2));
    }

    /// A flags write's value is `NONE` (a fresh unknown, made by `apply_writes`) or a flag shape
    /// (`Sub` / `Add` / the flags leaf), never an existing `Fresh` node: `subst` returns a
    /// `Fresh` as it is, whose meaning is fixed already, so the flags invariant would not hold.
    #[test]
    fn flags_writes_are_none_or_a_flag_shape() {
        use crate::opt_verify::seg::{check_segment, SymStep, Write};
        let seg = |val: u32| Segment {
            steps: alloc::vec![
                SymStep { kind: StepKind::Float, writes: alloc::vec![Write { loc: Loc::Flags, val }], fails: NONE, exit: NONE, next: 1 },
                SymStep { kind: StepKind::End, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE },
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let r1 = ar.intern(in_reg(1));
        assert!(check_segment(&ar, &seg(NONE)));
        let d = ar.intern(Node::Sub(r0, r1));
        assert!(check_segment(&ar, &seg(d)));
        let s = ar.intern(Node::Add(r0, r1));
        assert!(check_segment(&ar, &seg(s)));
        let fresh = ar.fresh();
        assert!(!check_segment(&ar, &seg(fresh)));
        assert!(!check_segment(&ar, &seg(r0)));
        // A `Fresh` as a register value is an environment leaf and stays allowed.
        let fr = Segment {
            steps: alloc::vec![
                SymStep { kind: StepKind::Float, writes: alloc::vec![Write { loc: Loc::Reg(0), val: fresh }], fails: NONE, exit: NONE, next: 1 },
                SymStep { kind: StepKind::End, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE },
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(check_segment(&ar, &fr));
    }

    #[test]
    fn fresh_heap_room_is_apart_from_the_stack() {
        // After a `Gc` step with room 16: `[heap0, heap0 + 16)` is fresh young heap, apart from
        // the stack; one byte past it is not known to be.
        let mut ar = Arena::new();
        let mut st = MState::new();
        st.stack_lo = 32;
        st.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 16));
        let h = reg_get(&mut ar, &mut st, 13);
        assert_eq!(st.heap0, h);
        let sp = ar.intern(Node::SpEntry);
        let km8 = ar.imm((-8i64) as u64);
        let slot = ar.intern(Node::Add(sp, km8));
        let k8 = ar.imm(8);
        let inside = ar.intern(Node::Add(h, k8));
        let k16 = ar.imm(16);
        let past = ar.intern(Node::Add(h, k16));
        assert_eq!(region_of(&ar, &st, inside, 8), RG_HEAP);
        assert!(disjoint_in(&ar, &st, inside, 8, slot, 8));
        // Base `heap0` but `k + width > room`: not in the region, the read is an alias.
        assert_eq!(region_of(&ar, &st, past, 8), RG_NONE);
        assert!(!disjoint_in(&ar, &st, past, 8, slot, 8));
        let x = ar.val(1);
        st.mem.push((past, 8, x));
        assert_eq!(mem_read(&mut ar, &st, slot, 8), NONE);
        // No room: the heap top is not a region.
        let mut st2 = MState::new();
        st2.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st2, &[], &[], 0));
        let h2 = reg_get(&mut ar, &mut st2, 13);
        assert_eq!(region_of(&ar, &st2, h2, 8), RG_NONE);
    }

    #[test]
    fn tag_facts_take_and_operands_in_either_order() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let m3 = ar.imm(3);
        let t = ar.val(2);
        let two = ar.imm(crate::abi::TAG_PRIMARY_BOXED);
        for and in [Node::And(t, m3), Node::And(m3, t)] {
            let a = ar.intern(and);
            let eq = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Eq), a, two));
            st.tags = Vec::new();
            branch_facts(&mut ar, &mut st, eq, true);
            assert_eq!(st.tags, alloc::vec![(t, crate::abi::TAG_PRIMARY_BOXED)]);
        }
    }

    /// `region_of` at its boundaries: the stack reaches `min(stack_lo, STACK_GUARD + 16)` below
    /// the entry stack pointer and `stack_hi` above it; the fresh heap is `[heap0, heap0 +
    /// room)` only when `room > 0` (else `heap0` is just a term); a boxed object's words run
    /// from its header `t - 2` up to its established size, a cons cell's are `t - 1` and
    /// `t + 7`.
    #[test]
    fn region_of_boundaries() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let at = |ar: &mut Arena, b: u32, k: i64| {
            let kk = ar.imm(k as u64);
            ar.add(b, kk, false)
        };
        let guard = crate::mach_verify::cert::STACK_GUARD as i64 + 16;
        // Stack: a deep `stack_lo` is capped at the guard.
        let mut st = MState::new();
        st.stack_lo = (guard + 100) as _;
        st.stack_hi = 0;
        let a = at(&mut ar, sp, -guard);
        assert_eq!(region_of(&ar, &st, a, 8), RG_STACK);
        let a = at(&mut ar, sp, -guard - 50);
        assert_eq!(region_of(&ar, &st, a, 8), RG_NONE);
        // Only `stack_hi` declared.
        let mut st = MState::new();
        st.stack_hi = 16;
        let a = at(&mut ar, sp, 0);
        assert_eq!(region_of(&ar, &st, a, 8), RG_STACK);
        // Terms: `t` boxed with 3 words, `c` a cons cell, `h` the epoch's heap top.
        let t = ar.val(1);
        let c = ar.val(2);
        let h = ar.val(3);
        let mut st = MState::new();
        st.terms = alloc::vec![t, c, h];
        st.tags = alloc::vec![(t, crate::abi::TAG_PRIMARY_BOXED), (c, crate::abi::TAG_PRIMARY_LIST), (h, crate::abi::TAG_PRIMARY_BOXED)];
        st.sizes = alloc::vec![(t, 3), (h, 1)];
        let cases: [(u32, i64, u8); 6] = [
            (t, -2, RG_HEAP), // header
            (t, 14, RG_HEAP), // last word below the size
            (t, 22, RG_NONE), // at the size
            (t, 7, RG_NONE),  // misaligned for a boxed object
            (c, 7, RG_HEAP),  // a cons cell's tail
            (c, -1, RG_HEAP), // its head
        ];
        let mut i = 0;
        while i < cases.len() {
            let (b, k, want) = cases[i];
            let a = at(&mut ar, b, k);
            assert_eq!(region_of(&ar, &st, a, 8), want, "base {} off {}", b, k);
            i += 1;
        }
        // `heap0` with no room is an ordinary term; with room, the fresh range only, and
        // other terms keep their object words.
        st.heap0 = h;
        st.room = 0;
        let a = at(&mut ar, h, -2);
        assert_eq!(region_of(&ar, &st, a, 8), RG_HEAP);
        st.room = 16;
        assert_eq!(region_of(&ar, &st, a, 8), RG_NONE);
        let a = at(&mut ar, h, 8);
        assert_eq!(region_of(&ar, &st, a, 8), RG_HEAP);
        let a = at(&mut ar, t, -2);
        assert_eq!(region_of(&ar, &st, a, 8), RG_HEAP);
    }

    /// `CtxReal` offsets: every named field, and the in-ctx x registers `0..CTX_X_REG_COUNT`
    /// at 8-byte steps; nothing past the last x register, between two, or unnamed.
    #[test]
    fn ctx_real_offsets_are_named_fields_and_x_regs() {
        use crate::abi::*;
        let named = [
            CTX_OFF_SAVED_PC,
            CTX_OFF_SAVED_SP,
            CTX_OFF_HEAP_TOP,
            CTX_OFF_HEAP_LIMIT,
            CTX_OFF_STACK_LIMIT,
            CTX_OFF_REDS_LEFT,
            CTX_OFF_EXC_CLASS,
            CTX_OFF_EXC_REASON,
            CTX_OFF_EXC_TRACE,
        ];
        let mut i = 0;
        while i < named.len() {
            assert!(ctx_real_offset(named[i] as i64), "named {}", named[i]);
            i += 1;
        }
        let x0 = CTX_OFF_X_REGS as i64;
        let n = CTX_X_REG_COUNT as i64;
        assert!(ctx_real_offset(x0));
        assert!(ctx_real_offset(x0 + 8));
        assert!(ctx_real_offset(x0 + 8 * (n - 1)));
        assert!(!ctx_real_offset(x0 + 8 * n));
        assert!(!ctx_real_offset(x0 + 4));
        assert!(!ctx_real_offset(CTX_OFF_PID as i64));
    }

    /// Value-layer nodes: values, constants of every kind and value ops; machine words are not.
    #[test]
    fn value_nodes_are_values_constants_and_ops() {
        let mut ar = Arena::new();
        let v = ar.val(1);
        let w = ar.val(2);
        let yes = [
            Node::Val(1),
            Node::Int(3),
            Node::AtomC(4),
            Node::NilC,
            Node::LitC(0),
            Node::I64C(-1),
            Node::BoolC(true),
            Node::F64C(0x3ff0_0000_0000_0000),
            Node::Op(0, v, w),
        ];
        let mut i = 0;
        while i < yes.len() {
            let x = ar.intern(yes[i]);
            assert!(is_value_node(&ar, x), "{:?}", yes[i]);
            i += 1;
        }
        let r0 = ar.intern(in_reg(0));
        let sum = ar.intern(Node::Add(r0, r0));
        assert!(!is_value_node(&ar, r0));
        assert!(!is_value_node(&ar, sum));
    }

    /// `subst` rebuilds each word operation over the substituted operands through the arena's
    /// canonical constructors; value-side nodes are never rebuilt; a flags branch on a compare
    /// becomes the compare's condition only when both operands are the flags; a term compare
    /// is numbered by the current epoch and write count, within their bounds.
    #[test]
    fn subst_rebuilds_word_ops_and_numbers_term_compares() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let r1 = ar.intern(in_reg(1));
        let a = ar.val(10);
        let b = ar.val(11);
        let mut st = MState::new();
        reg_set(&mut st, 0, a);
        reg_set(&mut st, 1, b);
        let ops = [
            (Node::Add(r0, r1), 0u8),
            (Node::Sub(r0, r1), 1),
            (Node::And(r0, r1), 2),
            (Node::Or(r0, r1), 3),
            (Node::Xor(r0, r1), 4),
            (Node::Mul(r0, r1), 5),
        ];
        let mut i = 0;
        while i < ops.len() {
            let x = ar.intern(ops[i].0);
            let want = match ops[i].1 {
                0 => ar.add(a, b, false),
                1 => ar.add(a, b, true),
                2 => ar.alu(AluOp::And, a, b),
                3 => ar.alu(AluOp::Or, a, b),
                4 => ar.alu(AluOp::Xor, a, b),
                _ => ar.alu(AluOp::Mul, a, b),
            };
            assert_eq!(subst(&mut ar, &mut st, x), want, "{:?}", ops[i].0);
            i += 1;
        }
        let ld = ar.intern(Node::Load(r0, 3));
        let want = ar.intern(Node::Load(a, 3));
        assert_eq!(subst(&mut ar, &mut st, ld), want);
        // Value-side nodes.
        let op = ar.intern(Node::Op(0, r0, r1));
        assert_eq!(subst(&mut ar, &mut st, op), NONE);
        // A flags branch: on a compare only when both operands are the flags.
        let fl = ar.intern(in_flags());
        let cmp = ar.intern(Node::Sub(a, b));
        st.flags = cmp;
        let both = ar.intern(Node::SetCC(2, fl, fl));
        let want = ar.intern(Node::SetCC(2, a, b));
        assert_eq!(subst(&mut ar, &mut st, both), want);
        let one = ar.intern(Node::SetCC(2, fl, r1));
        let want = ar.intern(Node::SetCC(2, cmp, b));
        assert_eq!(subst(&mut ar, &mut st, one), want);
        // Term compares: `OPQ_TERM_CMP + 2 * (epoch * TERM_CMP_WRITES + writes) + exact`.
        let tc = |ar: &mut Arena, e: u32| ar.intern(Node::Opaque(OPQ_TERM_CMP_SEG + e, r0, r1));
        let cases: [(u32, usize, u32); 4] = [(0, 0, 0), (0, 2, 1), (1, 0, 0), (3, 1, 1)];
        let mut i = 0;
        while i < cases.len() {
            let (ep, nw, e) = cases[i];
            let mut s2 = st.clone();
            s2.epoch = ep;
            s2.mem = alloc::vec![(a, 8, b); nw];
            let x = tc(&mut ar, e);
            let want = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * (ep * TERM_CMP_WRITES + nw as u32) + e, a, b));
            assert_eq!(subst(&mut ar, &mut s2, x), want, "epoch {} writes {} exact {}", ep, nw, e);
            i += 1;
        }
        let x = tc(&mut ar, 0);
        let mut s2 = st.clone();
        s2.epoch = TERM_CMP_EPOCHS;
        assert_eq!(subst(&mut ar, &mut s2, x), NONE);
    }

    /// `apply_gc` on frame slots: a root slot carries a value word and drops any other; a kept
    /// slot carries its word if it is GC-stable and fails otherwise; a slot whose address is
    /// not GC-stable fails. The epoch's fresh heap starts at the heap register's new word only
    /// for a positive `room`.
    #[test]
    fn gc_carries_root_and_kept_slots() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let at = |ar: &mut Arena, k: i64| {
            let kk = ar.imm(k as u64);
            ar.add(sp, kk, false)
        };
        let root = at(&mut ar, -8);
        let drop = at(&mut ar, -16);
        let kept = at(&mut ar, -24);
        let v = ar.val(5);
        let w = ar.intern(Node::Load(v, 0));
        let imm = ar.imm(42);
        let base = || {
            let mut st = MState::new();
            st.stack_lo = 64;
            st.mem = alloc::vec![(root, 8, v), (drop, 8, w), (kept, 8, imm)];
            st
        };
        let m = |addr: u32| Loc::Mem { addr, width: 8 };
        let mut st = base();
        assert!(apply_gc(&mut ar, &mut st, &[m(root), m(drop)], &[m(kept)], 0));
        assert_eq!(st.mem, alloc::vec![(root, 8, v), (kept, 8, imm)]);
        assert_eq!((st.epoch, st.heap0, st.room), (1, NONE, 0));
        // A kept slot holding a word that moves with the collection.
        let mut st = base();
        assert!(!apply_gc(&mut ar, &mut st, &[], &[m(root)], 0));
        // A root slot at an address that is not GC-stable (a value plus an offset).
        let k8 = ar.imm(8);
        let moving = ar.add(v, k8, false);
        let mut st = base();
        assert!(!apply_gc(&mut ar, &mut st, &[m(moving)], &[], 0));
        // The fresh heap: only for a positive room, from the heap register's new word.
        let mut st = base();
        st.heap_reg = 3;
        reg_set(&mut st, 3, v);
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 0));
        assert_eq!((st.heap0, st.room), (NONE, 0));
        let mut st = base();
        st.heap_reg = 3;
        reg_set(&mut st, 3, v);
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 32));
        let h = reg_get(&mut ar, &mut st, 3);
        assert_ne!(h, v);
        assert_eq!((st.heap0, st.room), (h, 32));
    }

    /// Read leaves decode only in their exact shapes: `in_flags` with no operands, `in_reg(r)`
    /// for `r < IN_REG_LIMIT` with no operands, `in_mem(a, w)` for `w < 256` with no second
    /// operand; the term-compare segment ops are exactly two (`exact` 0 / 1).
    #[test]
    fn leaves_and_term_cmp_segments_decode_exactly() {
        let x = 7u32;
        let o = |k: u32, a: u32, b: u32| Node::Opaque(k, a, b);
        assert_eq!(leaf(in_flags()), Some(Leaf::Flags));
        assert_eq!(leaf(o(OPQ_IN_FLAGS, x, NONE)), None);
        assert_eq!(leaf(in_reg(0)), Some(Leaf::Reg(0)));
        assert_eq!(leaf(in_reg(IN_REG_LIMIT - 1)), Some(Leaf::Reg(IN_REG_LIMIT - 1)));
        assert_eq!(leaf(o(OPQ_IN_REG + IN_REG_LIMIT, NONE, NONE)), None);
        assert_eq!(leaf(o(OPQ_IN_REG + 3, x, NONE)), None);
        assert_eq!(leaf(o(OPQ_IN_REG + 3, NONE, x)), None);
        assert_eq!(leaf(in_mem(x, 8)), Some(Leaf::Mem(x, 8)));
        assert_eq!(leaf(o(OPQ_IN_MEM + 255, x, NONE)), Some(Leaf::Mem(x, 255)));
        assert_eq!(leaf(o(OPQ_IN_MEM + 256, x, NONE)), None);
        assert_eq!(leaf(o(OPQ_IN_MEM + 300, x, NONE)), None);
        assert_eq!(leaf(o(OPQ_IN_MEM + 8, x, x)), None);
        assert_eq!(leaf(Node::Val(1)), None);
        assert_eq!(term_cmp_seg_of(o(OPQ_TERM_CMP_SEG, x, x)), Some(0));
        assert_eq!(term_cmp_seg_of(o(OPQ_TERM_CMP_SEG + 1, x, x)), Some(1));
        assert_eq!(term_cmp_seg_of(o(OPQ_TERM_CMP_SEG + 2, x, x)), None);
        assert_eq!(term_cmp_seg_of(o(OPQ_TERM_CMP_SEG - 1, x, x)), None);
        assert_eq!(term_cmp_seg_of(Node::Val(1)), None);
    }

    /// `branch_facts`: an equality that holds on the taken side (`==` taken, `!=` not taken)
    /// against a constant records a primary tag (boxed or list, masked by the primary mask) or
    /// an object size (a header word `Load(w - 2)` equal to a header); nothing otherwise.
    #[test]
    fn branch_facts_record_tags_and_sizes_on_the_equal_side() {
        use crate::abi::*;
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let w = ar.val(1);
        let mask = ar.imm(TAG_PRIMARY_MASK);
        let tagged = ar.alu(AluOp::And, w, mask);
        let boxed = ar.imm(TAG_PRIMARY_BOXED);
        let other_tag = ar.imm(3);
        let eq = cond_code(crate::mach::Cond::Eq);
        let ne = cond_code(crate::mach::Cond::Ne);
        let run = |ar: &mut Arena, c: u8, p: u32, q: u32, taken: bool| {
            let n = ar.intern(Node::SetCC(c, p, q));
            let mut st = MState::new();
            branch_facts(ar, &mut st, n, taken);
            (st.tags, st.sizes)
        };
        let tag = alloc::vec![(w, TAG_PRIMARY_BOXED)];
        assert_eq!(run(&mut ar, eq, tagged, boxed, true), (tag.clone(), Vec::new()));
        assert_eq!(run(&mut ar, ne, tagged, boxed, false), (tag, Vec::new()));
        assert_eq!(run(&mut ar, eq, tagged, boxed, false), (Vec::new(), Vec::new()));
        assert_eq!(run(&mut ar, ne, tagged, boxed, true), (Vec::new(), Vec::new()));
        assert_eq!(run(&mut ar, eq, tagged, other_tag, true), (Vec::new(), Vec::new()));
        // Header words: `w - 2`, a header (`h & 3 == 0`) of arity 2.
        let km2 = ar.imm((-2i64) as u64);
        let hdr_addr = ar.add(w, km2, false);
        let hdr = ar.intern(Node::Load(hdr_addr, 0));
        let h = ar.imm(2 << HDR_ARITY_SHIFT);
        assert_eq!(run(&mut ar, eq, hdr, h, true), (Vec::new(), alloc::vec![(w, 3)]));
        let not_hdr = ar.imm((2 << HDR_ARITY_SHIFT) | 2);
        assert_eq!(run(&mut ar, eq, hdr, not_hdr, true), (Vec::new(), Vec::new()));
        let k6 = ar.imm(6);
        let field_addr = ar.add(w, k6, false);
        let field = ar.intern(Node::Load(field_addr, 0));
        assert_eq!(run(&mut ar, eq, field, h, true), (Vec::new(), Vec::new()));
    }

    /// A flags write keeps the raw `Sub` / `Add` shape over substituted operands, and fails if
    /// either operand does not resolve; a segment end resolves every node it names (edge and
    /// return arguments, an indirect tail call's target and arguments, a raise's class and
    /// reason) and fails if any does not.
    #[test]
    fn flags_writes_and_segment_ends_resolve_every_operand() {
        use crate::opt_verify::seg::Callee;
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let r1 = ar.intern(in_reg(1));
        let bad = ar.intern(Node::Op(0, r0, r1));
        let a = ar.val(10);
        let b = ar.val(11);
        let mut st = MState::new();
        reg_set(&mut st, 0, a);
        reg_set(&mut st, 1, b);
        let sub = ar.intern(Node::Sub(r0, r1));
        let add = ar.intern(Node::Add(r0, r1));
        let want_sub = ar.intern(Node::Sub(a, b));
        let want_add = ar.intern(Node::Add(a, b));
        assert_eq!(subst_flags(&mut ar, &mut st, sub), want_sub);
        assert_eq!(subst_flags(&mut ar, &mut st, add), want_add);
        let mut i = 0;
        while i < 2 {
            let (p, q) = if i == 0 { (bad, r1) } else { (r0, bad) };
            let s = ar.intern(Node::Sub(p, q));
            let d = ar.intern(Node::Add(p, q));
            assert_eq!(subst_flags(&mut ar, &mut st, s), NONE);
            assert_eq!(subst_flags(&mut ar, &mut st, d), NONE);
            i += 1;
        }
        // Segment ends.
        let tc = |callee: Callee, args: Vec<u32>| SegEnd::TailCall { callee, imm: alloc::vec![1], args };
        assert_eq!(resolve_end(&mut ar, &mut st, &tc(Callee::Ind(r0), alloc::vec![r1])), Some(tc(Callee::Ind(a), alloc::vec![b])));
        assert_eq!(resolve_end(&mut ar, &mut st, &tc(Callee::Direct(3), alloc::vec![r1])), Some(tc(Callee::Direct(3), alloc::vec![b])));
        assert_eq!(resolve_end(&mut ar, &mut st, &tc(Callee::Ind(bad), alloc::vec![r1])), None);
        assert_eq!(resolve_end(&mut ar, &mut st, &tc(Callee::Ind(r0), alloc::vec![bad])), None);
        assert_eq!(resolve_end(&mut ar, &mut st, &tc(Callee::Import(2), alloc::vec![bad])), None);
        let raise = |class: u32, reason: u32| SegEnd::Raise { class, reason };
        assert_eq!(resolve_end(&mut ar, &mut st, &raise(r0, r1)), Some(raise(a, b)));
        assert_eq!(resolve_end(&mut ar, &mut st, &raise(bad, r1)), None);
        assert_eq!(resolve_end(&mut ar, &mut st, &raise(r0, bad)), None);
        let edge = |args: Vec<u32>| SegEnd::Edge { block: 2, args };
        assert_eq!(resolve_end(&mut ar, &mut st, &edge(alloc::vec![r0, r1])), Some(edge(alloc::vec![a, b])));
        assert_eq!(resolve_end(&mut ar, &mut st, &edge(alloc::vec![r0, bad])), None);
        let ret = |vals: Vec<u32>| SegEnd::Return { vals };
        assert_eq!(resolve_end(&mut ar, &mut st, &ret(alloc::vec![bad])), None);
    }

    /// A node survives a collection when a register or a carried word holds it, or it is
    /// GC-stable; a value no register or carried word holds does not.
    #[test]
    fn gc_keeps_held_and_stable_nodes() {
        let mut ar = Arena::new();
        let v = ar.val(1);
        let w = ar.val(2);
        let u = ar.val(3);
        let k = ar.imm(5);
        let mut st = MState::new();
        reg_set(&mut st, 0, u);
        reg_set(&mut st, 4, v);
        let carry = alloc::vec![(k, 8u8, w)];
        assert!(gc_keeps_node(&ar, &st, &carry, v, 0));
        assert!(gc_keeps_node(&ar, &st, &carry, u, 0));
        assert!(gc_keeps_node(&ar, &st, &carry, w, 0));
        assert!(gc_keeps_node(&ar, &st, &carry, k, 0));
        let x = ar.val(9);
        assert!(!gc_keeps_node(&ar, &st, &carry, x, 0));
        assert!(!gc_keeps_node(&ar, &st, &[], w, 0));
    }

    #[test]
    fn regions_separate_stack_ctx_and_term_objects() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let km16 = ar.imm((-16i64) as u64);
        let s_16 = ar.intern(Node::Add(sp, km16));
        let x = ar.val(1);
        let t = ar.val(2);
        let k6 = ar.imm(6);
        let field0 = ar.intern(Node::Add(t, k6));
        let k8 = ar.imm(8);
        let off8 = ar.intern(Node::Add(t, k8));
        let mut st = MState::new();
        st.stack_lo = 64;
        st.stack_hi = 16;
        // `t` is a term this path showed boxed, with a 2-word object.
        st.terms.push(t);
        st.tags.push((t, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((t, 2));
        // A stack write does not alias a field of a term's object (`t - 2 + 8`): entry memory.
        st.mem.push((s_16, 8, x));
        let l = mem_read(&mut ar, &st, field0, 8);
        assert_eq!(ar.get(l), Node::Load(field0, 0));
        // Not an object word (`t + 8`), or no stack region declared: may alias.
        assert_eq!(mem_read(&mut ar, &st, off8, 8), NONE);
        let mut st0 = st.clone();
        st0.stack_lo = 0;
        st0.stack_hi = 0;
        assert_eq!(mem_read(&mut ar, &st0, field0, 8), NONE);
        // Outside the declared stack bounds: may alias.
        let km128 = ar.imm((-128i64) as u64);
        let s_128 = ar.intern(Node::Add(sp, km128));
        let mut st2 = st.clone();
        st2.mem = Vec::new();
        st2.mem.push((s_128, 8, x));
        assert_eq!(mem_read(&mut ar, &st2, field0, 8), NONE);
        // A process-context word: a `CtxReal` field is apart from a term's object; `pid` is not
        // one of them.
        let ctx = ar.intern(Node::Ctx);
        let kx = ar.imm(crate::abi::CTX_OFF_X_REGS as u64);
        let x0 = ar.intern(Node::Add(ctx, kx));
        let kp = ar.imm(crate::abi::CTX_OFF_PID as u64);
        let pid = ar.intern(Node::Add(ctx, kp));
        let mut st3 = st.clone();
        st3.mem = alloc::vec![(x0, 8, x)];
        let l3 = mem_read(&mut ar, &st3, field0, 8);
        assert_eq!(ar.get(l3), Node::Load(field0, 0));
        let mut st4 = st.clone();
        st4.mem = alloc::vec![(pid, 8, x)];
        assert_eq!(mem_read(&mut ar, &st4, field0, 8), NONE);
        // Past the established object size, or a term whose tag the path did not show: may
        // alias.
        let k14 = ar.imm(14);
        let field1 = ar.intern(Node::Add(t, k14));
        assert_eq!(mem_read(&mut ar, &st, field1, 8), NONE);
        let mut st5 = st.clone();
        st5.tags = Vec::new();
        assert_eq!(mem_read(&mut ar, &st5, field0, 8), NONE);
        // A fresh node: a term only as a barrier result, a cons cell only with its list tag.
        let r = ar.fresh();
        let km1 = ar.imm(u64::MAX);
        let head = ar.intern(Node::Add(r, km1));
        st.tags.push((r, crate::abi::TAG_PRIMARY_LIST));
        assert_eq!(mem_read(&mut ar, &st, head, 8), NONE);
        st.terms.push(r);
        let l2 = mem_read(&mut ar, &st, head, 8);
        assert_eq!(ar.get(l2), Node::Load(head, 0));
        // Branch facts: `t & 3 == 2` from a not-taken `jne`, a 3-word header from a taken `je`.
        let mut st6 = MState::new();
        let k3 = ar.imm(3);
        let tg = ar.alu(crate::mach::AluOp::And, t, k3);
        let two = ar.imm(2);
        let ne = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Ne), tg, two));
        branch_facts(&mut ar, &mut st6, ne, false);
        assert_eq!(st6.tags, alloc::vec![(t, crate::abi::TAG_PRIMARY_BOXED)]);
        let km2 = ar.imm((-2i64) as u64);
        let ha = ar.intern(Node::Add(t, km2));
        let hl = ar.intern(Node::Load(ha, 0));
        let hdr = ar.imm(crate::abi::make_header(crate::abi::HDR_TUPLE, 2));
        let eq = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Eq), hl, hdr));
        branch_facts(&mut ar, &mut st6, eq, true);
        assert_eq!(st6.sizes, alloc::vec![(t, 3)]);
    }

    /// A collection keeps the tag / term / size facts of root values and GC-stable words only: a fact
    /// about a value no register or carried word holds any more is dropped (`apply_gc`).
    #[test]
    fn gc_drops_facts_of_dead_nodes() {
        let mut ar = Arena::new();
        let live = ar.val(1);
        let dead = ar.val(2);
        let mut st = MState::new();
        reg_set(&mut st, 3, live);
        st.tags.push((live, crate::abi::TAG_PRIMARY_BOXED));
        st.tags.push((dead, crate::abi::TAG_PRIMARY_LIST));
        st.terms.push(live);
        st.terms.push(dead);
        st.sizes.push((live, 3));
        st.sizes.push((dead, 2));
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(3)], &[], 0));
        assert_eq!(st.tags, alloc::vec![(live, crate::abi::TAG_PRIMARY_BOXED)]);
        assert_eq!(st.terms, alloc::vec![live]);
        assert_eq!(st.sizes, alloc::vec![(live, 3)]);
    }

    /// The same at a collecting barrier (`barrier_gc`): the root value keeps its tag, a value
    /// only a clobbered register held loses it.
    #[test]
    fn barrier_gc_drops_facts_of_dead_nodes() {
        let mut ar = Arena::new();
        let live = ar.val(1);
        let dead = ar.val(2);
        let mut st = MState::new();
        reg_set(&mut st, 3, live);
        reg_set(&mut st, 4, dead);
        st.tags.push((live, crate::abi::TAG_PRIMARY_BOXED));
        st.tags.push((dead, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((live, 3));
        st.sizes.push((dead, 3));
        let carry = barrier_gc(&mut ar, &mut st, &[Loc::Reg(3)]).expect("barrier_gc");
        assert!(carry.is_empty());
        assert_eq!(st.tags, alloc::vec![(live, crate::abi::TAG_PRIMARY_BOXED)]);
        assert_eq!(st.sizes, alloc::vec![(live, 3)]);
    }

    /// A collecting barrier carries a frame-slot root that holds a value node or a GC-stable word
    /// into its new epoch (BARRIER-ROOT-CARRY); a slot that is not a root, or a root holding a
    /// current-epoch load, is dropped with the epoch.
    #[test]
    fn barrier_carries_frame_slot_roots() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let k8 = ar.imm((-8i64) as u64);
        let k16 = ar.imm((-16i64) as u64);
        let k24 = ar.imm((-24i64) as u64);
        let root = ar.add(sp, k8, false);
        let other = ar.add(sp, k16, false);
        let loaded = ar.add(sp, k24, false);
        let v = ar.val(5);
        let w = ar.val(6);
        let r0 = ar.intern(in_reg(0));
        let s = Segment {
            steps: alloc::vec![
                step(
                    StepKind::Barrier {
                        op: 7,
                        imm: alloc::vec![1],
                        args: alloc::vec![r0],
                        roots: alloc::vec![
                            Loc::Mem { addr: root, width: 8 },
                            Loc::Mem { addr: loaded, width: 8 },
                        ],
                    },
                    alloc::vec![Write { loc: Loc::Reg(0), val: 0 }],
                    1,
                ),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let mut st = MState::new();
        reg_set(&mut st, 0, v);
        st.mem.push((root, 8, v));
        st.mem.push((other, 8, w));
        // `loaded` holds nothing written this epoch: its node is the epoch's `Load`.
        let mut cur = Cursor { step: 0, choice: 0 };
        let _ = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &mut cur));
        assert_eq!(st.epoch, 1);
        assert_eq!(st.mem, alloc::vec![(root, 8, v)]);
        assert_eq!(mem_read(&mut ar, &st, root, 8), v);
        let fresh_other = ar.intern(Node::Load(other, 1));
        assert_eq!(mem_read(&mut ar, &st, other, 8), fresh_other);
        // A root whose address cannot be resolved is refused.
        let bad = Segment {
            steps: alloc::vec![
                step(
                    StepKind::Barrier {
                        op: 7,
                        imm: alloc::vec![1],
                        args: alloc::vec![r0],
                        roots: alloc::vec![Loc::Mem { addr: NONE, width: 8 }],
                    },
                    alloc::vec![Write { loc: Loc::Reg(0), val: 0 }],
                    1,
                ),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let mut st2 = MState::new();
        reg_set(&mut st2, 0, v);
        let mut cur2 = Cursor { step: 0, choice: 0 };
        let _ = next_event(&mut ar, &bad, &mut st2, &[], &mut cur2);
        assert!(!finish_barrier(&mut ar, &bad, &mut st2, 0, &[res], &mut cur2));
    }

    /// A kept location's node must not depend on the heap the GC moves: an interior pointer
    /// into a value or a current-epoch load is refused, frame / context arithmetic and an
    /// earlier-epoch load are not.
    #[test]
    fn gc_stable_refuses_heap_dependent_words() {
        let mut ar = Arena::new();
        let v = ar.val(5);
        let k8 = ar.imm(8);
        let interior = ar.intern(Node::Add(v, k8));
        let sp = ar.intern(Node::SpEntry);
        let slot = ar.intern(Node::Add(sp, k8));
        let old = ar.intern(Node::Load(slot, 0));
        let cur = ar.intern(Node::Load(slot, 1));
        let opq = ar.intern(Node::Opaque(1, sp, NONE));
        assert!(!gc_stable(&ar, v, 1));
        assert!(!gc_stable(&ar, interior, 1));
        assert!(gc_stable(&ar, slot, 1));
        assert!(gc_stable(&ar, old, 1));
        assert!(!gc_stable(&ar, cur, 1));
        assert!(!gc_stable(&ar, opq, 1));
        // An earlier-epoch load through an address that depends on a value is not stable.
        let field = ar.intern(Node::Load(interior, 0));
        assert!(!gc_stable(&ar, field, 1));
        let km2 = ar.imm((-2i64) as u64);
        let hdr_addr = ar.intern(Node::Add(v, km2));
        let hdr = ar.intern(Node::Load(hdr_addr, 0));
        assert!(!gc_stable(&ar, hdr, 1));
        let frame_word = ar.intern(Node::Load(slot, 0));
        assert!(gc_stable(&ar, frame_word, 1));
        // A kept register holding an interior pointer fails the GC step.
        let mut st = MState::new();
        reg_set(&mut st, 3, interior);
        assert!(!apply_gc(&mut ar, &mut st, &[], &[Loc::Reg(3)], 0));
        let mut st2 = MState::new();
        reg_set(&mut st2, 3, slot);
        assert!(apply_gc(&mut ar, &mut st2, &[], &[Loc::Reg(3)], 0));
        // A carried memory slot whose address depends on a value is refused.
        let mut st3 = MState::new();
        assert!(!apply_gc(&mut ar, &mut st3, &[Loc::Mem { addr: interior, width: 8 }], &[], 0));
    }

    #[test]
    fn gc_keeps_value_roots_only() {
        let mut ar = Arena::new();
        let v = ar.val(5);
        let w = ar.intern(Node::Load(v, 0));
        let mut st = MState::new();
        reg_set(&mut st, 0, v);
        reg_set(&mut st, 1, w);
        reg_set(&mut st, 2, v);
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(0), Loc::Reg(1)], &[], 0));
        assert_eq!(reg_get(&mut ar, &mut st, 0), v);
        assert_ne!(reg_get(&mut ar, &mut st, 1), w);
        assert_ne!(reg_get(&mut ar, &mut st, 2), v);
        assert_eq!(st.epoch, 1);
    }

    /// A collecting barrier (a direct call): a callee-saved register holding an interior pointer
    /// into a value is not kept (the collection may move the value); a root holding the value
    /// itself is kept, and so is a frame address (GC-stable).
    #[test]
    fn interior_pointer_in_csr_across_direct_call_is_refreshed() {
        let mut ar = Arena::new();
        let v = ar.val(1);
        let k8 = ar.imm(8);
        let interior = ar.intern(Node::Add(v, k8));
        let sp = ar.intern(Node::SpEntry);
        let slot = ar.intern(Node::Add(sp, k8));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Barrier { op: 1, imm: alloc::vec![0], args: Vec::new(), roots: alloc::vec![Loc::Reg(13)] }, alloc::vec![Write { loc: Loc::Reg(0), val: 0 }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![],
        };
        let mut st = MState::new();
        reg_set(&mut st, 12, interior);
        reg_set(&mut st, 13, v);
        reg_set(&mut st, 14, slot);
        reg_set(&mut st, 15, v);
        let mut cur = Cursor { step: 0, choice: 0 };
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &mut cur));
        assert_ne!(reg_get(&mut ar, &mut st, 12), interior);
        assert_eq!(reg_get(&mut ar, &mut st, 13), v);
        assert_eq!(reg_get(&mut ar, &mut st, 14), slot);
        // A value in a register that is not a root is not kept either.
        assert_ne!(reg_get(&mut ar, &mut st, 15), v);
    }

    #[test]
    fn barrier_rebinds_results_and_opens_epoch() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Barrier { op: 7, imm: alloc::vec![1], args: alloc::vec![r0], roots: Vec::new() }, alloc::vec![Write { loc: Loc::Reg(0), val: 0 }, Write { loc: Loc::Reg(3), val: NONE }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let a = ar.val(1);
        let mut st = MState::new();
        reg_set(&mut st, 0, a);
        st.mem.push((a, 8, a));
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        assert_eq!(ev, Ev::Barrier { step: 0, op: 7, imm: alloc::vec![1], args: alloc::vec![a] });
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &mut cur));
        assert!(st.mem.is_empty());
        let ev2 = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        assert_eq!(ev2, Ev::End { step: 1, end: SegEnd::Return { vals: alloc::vec![res] } });
        assert!(!finish_barrier(&mut ar, &s, &mut st, 0, &[], &mut Cursor { step: 0, choice: 0 }));
    }

    /// A collecting barrier that writes a register drops the facts of the node that register
    /// held before the call (not a root, so the collection may move it), and the new epoch starts
    /// from the registers as the call returns them.
    #[test]
    fn barrier_drops_facts_of_written_registers() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Barrier { op: 7, imm: alloc::vec![1], args: alloc::vec![r0], roots: Vec::new() }, alloc::vec![Write { loc: Loc::Reg(0), val: 0 }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let a = ar.val(1);
        let mut st = MState::new();
        reg_set(&mut st, 0, a);
        st.tags.push((a, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((a, 3));
        st.terms.push(a);
        let mut cur = Cursor { step: 0, choice: 0 };
        let _ = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &mut cur));
        assert!(st.tags.is_empty());
        assert!(st.sizes.is_empty());
        assert_eq!(st.terms, alloc::vec![res]);
        assert_eq!(st.flags, NONE);
        assert_eq!(st.epoch_regs, st.regs);
        assert_eq!(st.regs, alloc::vec![(0, res)]);
    }
}

// =============================================================================================
// The path checker (SSA → Mach).
// =============================================================================================

pub use path_check::{barrier_key, bif_first, check_mach, check_mach_listed, instr_sym as instr_sym_mach, Abi};

mod path_check {
    use super::*;
    use crate::certcheck::{CC_DECIDE, CC_END, CC_ENTRY, CC_FORMAT, CC_RANK, CC_STRUCTURE, CC_SYNC, CC_UNDEF, CC_COVER, CC_UNLISTED, CC_WORK};
    use crate::certcheck_word::{is_small, no_ovf, says_eq, type_shape, value_leaves_kept, wexpand, Lits, W_EXACT_EQ_IMM, W_HDR_ARITY, W_I64_CMP, W_TERM_CMP, W_TERM_ORDER, W_TYPE_SET};
    use crate::certfmt::{Cert, ContractExt, Decision, LocMeaning, MachLoc, WordPremise, MAX_WORK_FACTOR};
    use crate::mach::Cond;
    use crate::opt_verify::cut::{failure_row, find_cut, CutCert, PathEnd, ValExpr};
    use crate::opt_verify::seg::SymStep;
    use crate::opt_verify::seg::{check_segment, Callee};
    use crate::opt_verify::{REJECT_SIZE, VALID};
    use crate::ssa::verify::{instr_edge, instr_uses, term_uses};
    use crate::ssa::{SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId};
    use crate::ssa_sym::ssa::{instr_sym_ext, term_sym, InstrSym, Kind, TermSym, OP_ADD_I64, OP_ADD_TERM, OP_CMP, OP_EQ_I64, OP_IS_TAGGED_TUPLE, OP_LT_I64, OP_SUB_I64, OP_SUB_TERM, OP_TEST_ARITY, OP_TYPE_TEST, OP_UNBOX_I64};
    use crate::ssa_sym::sym::{cond_code, shift_code};

    /// `instr_sym_ext` for this checker, plus two effects with one result, like `CallDirect`:
    /// `CallBif` with no exception edge (paired with the target's `B_CALL_BIF` barrier by
    /// `barrier_key`, its result the barrier's; `src_row` takes only `bif_first` names) and
    /// `Send` (the `B_SEND` barrier; its result is the message's own value, `src_row`). Kept here, not in the shared `instr_sym_ext`, so that the
    /// SSA validators (`certcheck`, `opt_verify`) keep their own handling of both. `CallBif`
    /// with an exception edge stays `Unsupported`: exception edges are not related yet.
    pub fn instr_sym(ar: &mut Arena, f: &SsaFunction, ins: &SsaInstr, args: &[u32]) -> InstrSym {
        let dst = match ins {
            SsaInstr::CallBif { dst, exc: None, .. } => Some(*dst),
            SsaInstr::Send { dst, .. } => Some(*dst),
            _ => None,
        };
        if let Some(d) = dst {
            let mut defs = Vec::new();
            defs.push((d, NONE));
            return InstrSym { kind: Kind::Effect, defs, fails: NONE, exit: None };
        }
        instr_sym_ext(ar, f, ins, args)
    }

    /// Barrier op codes of `barrier_key` (the E2 producer must emit exactly these).
    pub const B_CALL_DIRECT: u32 = 1;
    pub const B_CALL_BIF: u32 = 2;
    pub const B_CALL_APPLY: u32 = 3;
    pub const B_SEND: u32 = 4;
    pub const B_CALL_FUN: u32 = 5;
    pub const B_MAKE_FUN: u32 = 6;

    /// The entry convention (trusted ABI data, `mach::reg_info`): parameter `i` arrives in
    /// `arg_locs[i]`.
    pub struct Abi {
        pub arg_locs: Vec<MachLoc>,
        /// The program's atom table (trusted, the image's): a `TailCallBif` is related only when
        /// its name resolves BIF first (`ssa::bifs::resolves_to_bif`, the lift's own test).
        pub names: Vec<String>,
        /// The heap-top register (trusted ABI data, `mach::reg_info`), for `W_ALLOC`
        /// (`alloc_word`); `NONE`: no allocation is related.
        pub heap_reg: u32,
        /// The function's stack region `[SpEntry - stack_lo, SpEntry + stack_hi)` (its frame
        /// and save area below the entry stack pointer, its return address and stack arguments
        /// above; trusted frame data), for `region_of`; both `0`: no stack region.
        pub stack_lo: i64,
        pub stack_hi: i64,
    }

    /// `m:f/a` is a BIF-first name of the atom table `names` that this checker relates as a BIF
    /// barrier: both atoms in range, `ssa::bifs::resolves_to_bif` (the lift's own test), and not
    /// `erlang:apply/2,3` (the resolver expands apply itself; the headline's builtin table
    /// excludes it). Any other `CallBif` / `TailCallBif` is a call into a module, unrelated here.
    pub fn bif_first(names: &[String], m: u32, f: u32, a: usize) -> bool {
        let (mi, fi) = (m as usize, f as usize);
        if mi >= names.len() || fi >= names.len() || a > u32::MAX as usize {
            return false;
        }
        let apply = names[mi] == "erlang" && names[fi] == "apply" && (a == 2 || a == 3);
        !apply && crate::ssa::bifs::resolves_to_bif(&names[mi], &names[fi], a as u32)
    }

    /// The `(module, function, arity)` of every `CallBif` / `TailCallBif` of `f` whose name is
    /// `bif_first`, deduplicated (computed once per function).
    fn bif_keys(f: &SsaFunction, abi: &Abi) -> Vec<(u32, u32, usize)> {
        let mut out: Vec<(u32, u32, usize)> = Vec::new();
        let mut b = 0;
        while b < f.blocks.len() {
            out = block_bif_keys(&f.blocks[b], abi, out);
            b += 1;
        }
        out
    }

    /// `bif_keys` over one block: `out` with the block's new keys appended.
    fn block_bif_keys(blk: &SsaBlock, abi: &Abi, out: Vec<(u32, u32, usize)>) -> Vec<(u32, u32, usize)> {
        let mut out = out;
        let mut k = 0;
        while k <= blk.instrs.len() {
            let key = bif_key_at(blk, k);
            if new_bif_key(abi, &out, key) {
                out.push(key.unwrap_or((0, 0, 0)));
            }
            k += 1;
        }
        out
    }

    /// Is `key` a `bif_first` key not in `out` yet? (Loop-free, apart from `has_key`.)
    fn new_bif_key(abi: &Abi, out: &[(u32, u32, usize)], key: Option<(u32, u32, usize)>) -> bool {
        match key {
            Some((m, n, a)) => bif_first(&abi.names, m, n, a) && !has_key(out, (m, n, a)),
            None => false,
        }
    }

    /// The BIF key of instruction `k` of `blk` (`k == instrs.len()`: its terminator), if it is a
    /// `CallBif` / `TailCallBif`. Loop-free, apart from `bif_keys`'s loop (for the extraction).
    fn bif_key_at(blk: &SsaBlock, k: usize) -> Option<(u32, u32, usize)> {
        if k < blk.instrs.len() {
            match &blk.instrs[k] {
                SsaInstr::CallBif { mod_atom, fun_atom, args, .. } => Some((*mod_atom, *fun_atom, args.len())),
                _ => None,
            }
        } else {
            match &blk.term {
                SsaTerm::TailCallBif { mod_atom, fun_atom, args } => Some((*mod_atom, *fun_atom, args.len())),
                _ => None,
            }
        }
    }

    fn has_key(keys: &[(u32, u32, usize)], x: (u32, u32, usize)) -> bool {
        let mut i = 0;
        let mut found = false;
        while i < keys.len() && !found {
            found = keys[i] == x;
            i += 1;
        }
        found
    }

    /// The pairing key of an SSA effect row: `(op, imm, operands)`; `None` for rows that are not
    /// barriers on this side (the checker then rejects them as uncovered).
    pub fn barrier_key(ins: &SsaInstr) -> Option<(u32, Vec<u64>, Vec<ValId>)> {
        match ins {
            SsaInstr::CallDirect { callee, args, .. } => {
                let mut imm = Vec::new();
                imm.push(callee.0 as u64);
                Some((B_CALL_DIRECT, imm, args.clone()))
            }
            SsaInstr::CallBif { mod_atom, fun_atom, args, .. } => {
                let mut imm = Vec::new();
                imm.push(*mod_atom as u64);
                imm.push(*fun_atom as u64);
                Some((B_CALL_BIF, imm, args.clone()))
            }
            SsaInstr::CallApply { mod_val, fun_val, args, .. } => {
                let mut a = Vec::new();
                a.push(*mod_val);
                a.push(*fun_val);
                let mut i = 0;
                while i < args.len() {
                    a.push(args[i]);
                    i += 1;
                }
                Some((B_CALL_APPLY, Vec::new(), a))
            }
            SsaInstr::Send { .. } => {
                let mut a = Vec::new();
                instr_uses(ins, &mut a);
                Some((B_SEND, Vec::new(), a))
            }
            SsaInstr::CallFun { fun_val, args, .. } => {
                let mut a = Vec::new();
                a.push(*fun_val);
                let mut i = 0;
                while i < args.len() {
                    a.push(args[i]);
                    i += 1;
                }
                Some((B_CALL_FUN, Vec::new(), a))
            }
            SsaInstr::MakeFun { callee, free, .. } => {
                let mut imm = Vec::new();
                imm.push(callee.0 as u64);
                Some((B_MAKE_FUN, imm, free.clone()))
            }
            _ => None,
        }
    }

    /// A tgt barrier recorded by the walk: (step, op, imm, args, shared results), and the epoch
    /// it ran in (its argument words are words of that epoch's memory).
    struct Bar {
        step: u32,
        op: u32,
        imm: Vec<u64>,
        args: Vec<u32>,
        results: Vec<u32>,
        epoch: u32,
    }

    /// Per path: the src environment (value → node), which values the start contract makes
    /// readable, the tgt literals by step, the tgt barriers.
    struct P {
        env: Vec<u32>,
        readable: Vec<bool>,
        lits: Lits,
        lit_at: Vec<(u32, u32, bool, u32)>,
        bars: Vec<Bar>,
        next_bar: usize,
        next_pair: usize,
        next_dec: usize,
        step: u32,
        epoch: u32,
        /// `bif_keys`: the BIF-first names of `f`'s BIF calls.
        bifs: Vec<(u32, u32, usize)>,
        /// The target's writes of the last epoch, in program order (`W_ALLOC`).
        mem: Vec<(u32, u8, u32)>,
        /// The heap-top register's word at the end of the target walk (`NONE`: unknown).
        heap: u32,
        /// The heap-top register's word when the last epoch began (`NONE`: unknown).
        heap0: u32,
        /// Result nodes of the paired tgt barriers, by tgt step (`paired_results`).
        bar_res: Vec<(u32, Vec<u32>)>,
        /// DERIVE source 3: `(cond, value)` of every src decision accepted on this path so far
        /// (a fork's arm adds its assumption; cut back at `merge`).
        decided: Vec<(u32, bool)>,
        /// DERIVE source 4: `(type test node of Val(u), true)` for the start values `u` whose
        /// verified fact (`vals[u]`, `facts::check`) says the test holds.
        facts: Vec<(u32, bool)>,
    }

    fn loc_node(ar: &mut Arena, l: &MachLoc) -> Option<(u32, u8)> {
        match l {
            MachLoc::Reg(_) => None,
            MachLoc::Slot(off) => {
                let sp = ar.intern(Node::SpEntry);
                let k = ar.imm(*off as i64 as u64);
                Some((ar.add(sp, k, false), 8))
            }
            MachLoc::CtxWord(off) => {
                let c = ar.intern(Node::Ctx);
                let k = ar.imm(*off as u64);
                Some((ar.add(c, k, false), 8))
            }
        }
    }

    /// The value node of a contract expression over the src start values (`NONE`: kinds this
    /// side does not support yet, fail-closed).
    fn val_expr(ar: &mut Arena, f: &SsaFunction, e: &ValExpr) -> u32 {
        match e {
            ValExpr::Val(u) => ar.val(*u),
            ValExpr::Const(u) => const_node(ar, f, *u),
            _ => NONE,
        }
    }

    /// The node of the constant instruction defining `u` (`NONE` if `u` is not one).
    /// `ins` is a constant instruction defining `u`. Its own function: a `match` yielding a
    /// `bool` inside `const_node`'s loop extracts as a `Prop` with no `Decidable` instance.
    fn defines_const(ins: &SsaInstr, u: u32) -> bool {
        match ins {
            SsaInstr::ConstSmall { dst, .. } => dst.0 == u,
            SsaInstr::ConstAtom { dst, .. } => dst.0 == u,
            SsaInstr::ConstNil { dst } => dst.0 == u,
            SsaInstr::ConstFloatBits { dst, .. } => dst.0 == u,
            SsaInstr::ConstLiteral { dst, .. } => dst.0 == u,
            _ => false,
        }
    }

    fn const_node(ar: &mut Arena, f: &SsaFunction, u: u32) -> u32 {
        let mut out = NONE;
        let mut b = 0;
        while b < f.blocks.len() && out == NONE {
            let mut k = 0;
            while k < f.blocks[b].instrs.len() && out == NONE {
                let ins = &f.blocks[b].instrs[k];
                if defines_const(ins, u) {
                    let s = instr_sym(ar, f, ins, &[]);
                    if s.defs.len() == 1 {
                        out = s.defs[0].1;
                    }
                }
                k += 1;
            }
            b += 1;
        }
        out
    }

    fn meaning_node(ar: &mut Arena, f: &SsaFunction, mng: &LocMeaning) -> u32 {
        match mng {
            LocMeaning::Val { e, .. } => val_expr(ar, f, e),
            LocMeaning::EntryWord { reg } => ar.intern(Node::Csr(*reg as u8)),
        }
    }

    fn mark_readable(f: &SsaFunction, k: &ContractExt, readable: &mut Vec<bool>) {
        let mut i = 0;
        while i < k.mach_locs.len() {
            if let LocMeaning::Val { e, .. } = &k.mach_locs[i].1 {
                let u = match e {
                    ValExpr::Val(u) => *u,
                    ValExpr::Const(u) => *u,
                    _ => NONE,
                };
                if u != NONE && (u as usize) < f.val_types.len() {
                    readable[u as usize] = true;
                }
            }
            i += 1;
        }
    }

    fn locs_sorted(k: &ContractExt) -> bool {
        let mut ok = true;
        let mut i = 1;
        while i < k.mach_locs.len() {
            if k.mach_locs[i - 1].0 >= k.mach_locs[i].0 {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    /// Entry cut: parameter `i` sits in `abi.arg_locs[i]` as `Val(param i)`; every other entry
    /// location is the `EntryWord` of its own register (only `Reg(r)` holds `r`'s entry word at
    /// entry; a slot or another register does not), `r < 256` (its node is `Csr(r as u8)`).
    fn entry_ok(f: &SsaFunction, k: &ContractExt, abi: &Abi) -> bool {
        let ps = &f.blocks[0].params;
        let mut ok = ps.len() <= abi.arg_locs.len();
        let mut i = 0;
        while i < k.mach_locs.len() && ok {
            let (l, mng) = &k.mach_locs[i];
            ok = match mng {
                LocMeaning::EntryWord { reg } => {
                    // Both conjuncts evaluated (`&`, no short-circuit branch: Aeneas contexts).
                    let small = *reg < 256;
                    let at = *l == MachLoc::Reg(*reg);
                    small & at
                }
                LocMeaning::Val { e: ValExpr::Val(u), .. } => {
                    let mut found = false;
                    let mut j = 0;
                    while j < ps.len() {
                        if ps[j].0 == *u && abi.arg_locs[j] == *l {
                            found = true;
                        }
                        j += 1;
                    }
                    found
                }
                _ => false,
            };
            i += 1;
        }
        ok
    }

    fn seg_work(s: &Segment) -> u64 {
        s.steps.len() as u64
    }

    fn walk_work(f: &SsaFunction, blocks: &[u32]) -> u64 {
        let mut n: u64 = 0;
        let mut i = 0;
        while i < blocks.len() {
            if (blocks[i] as usize) < f.blocks.len() {
                n += f.blocks[blocks[i] as usize].instrs.len() as u64 + 1;
            }
            i += 1;
        }
        n
    }

    /// Check the SSA → Mach certificate `cert` for src `f` and tgt segments `segs` (parallel to
    /// `cert.cut.cuts`, whose first component is the segment's tgt label). `VALID` or a reject
    /// code; every reject is fail-closed (the function is not validated).
    /// **The verdict**: the certificate's format and entry, every target path of every segment
    /// listed (fail-closed coverage, `tgt_cover`: the path walks check only listed paths), and
    /// every listed path checked.
    ///
    /// **`segs` must be produced by E2 (`mach_verify::segprod::produce`) from the Mach function
    /// in this process**, never taken from the certificate or any other input: the checker reads
    /// no `MachOp`, so a segment's steps (roots, exits, barrier arguments, write values, a `Gc`
    /// step's `room`) are trusted as the code's denotation, which E2's translation lemmas prove.
    ///
    /// **`vals` must be `facts::check(prog, w).vals[fi]` with `f == &prog.functions[fi]`, computed
    /// in this process** (the same convention as `segs`), never taken from the certificate: they
    /// are DERIVE source 4 (RULES.md "DERIVE" §2), read as true type facts of the start values.
    pub fn check_mach(ar: &mut Arena, f: &SsaFunction, vals: &[crate::witness::ValFact], segs: &[Segment], cert: &Cert, abi: &Abi) -> u8 {
        let code = check_mach_listed(ar, f, vals, segs, cert, abi);
        if code != VALID {
            code
        } else if arena_facts_ok(ar) {
            // The arena facts the verdict relies on (LV, StartOb `faEnd`): kids below their
            // node, distinct `Fresh` keys, `len <= MAX_NODES`, on the final arena, once (not in
            // `check_mach_listed`, which a producer calls per candidate on one growing arena).
            tgt_cover(segs, cert)
        } else {
            REJECT_SIZE
        }
    }

    /// The listed paths only (format, entry and each listed path's walk), **not a verdict**: a
    /// producer probing one candidate path at a time uses it; acceptance is `check_mach`.
    /// `vals`: as `check_mach`'s (verified `facts::check` values of `f`, in-process).
    pub fn check_mach_listed(ar: &mut Arena, f: &SsaFunction, vals: &[crate::witness::ValFact], segs: &[Segment], cert: &Cert, abi: &Abi) -> u8 {
        let c = &cert.cut;
        let n = c.cuts.len();
        if vals.len() != f.val_types.len() {
            return CC_FORMAT;
        }
        if segs.len() != n
            || cert.contracts.len() != n
            || cert.cut_rank.len() != n
            || cert.paths.len() != c.paths.len()
            || f.blocks.is_empty()
        {
            return CC_FORMAT;
        }
        if c.inv.len() != n {
            return CC_FORMAT;
        }
        let mut i = 0;
        let mut code = VALID;
        while i < n && code == VALID {
            if (c.cuts[i].1 as usize) >= f.blocks.len() || (i > 0 && c.cuts[i - 1].0 >= c.cuts[i].0) {
                code = CC_FORMAT;
            } else if !c.inv[i].facts.is_empty() {
                // A cut's value facts come from the (untrusted) certificate and nothing here
                // checks them against the verified `facts::check` result (Route A's `facts_ok`),
                // nor at the paths that end at the cut; `start_facts` would read them as path
                // literals. Refused until they are checked (fail-closed; no producer emits them).
                code = CC_FORMAT;
            } else if !check_segment(ar, &segs[i]) {
                code = CC_STRUCTURE;
            } else if !locs_sorted(&cert.contracts[i]) {
                code = CC_FORMAT;
            }
            i += 1;
        }
        if code != VALID {
            return code;
        }
        let entry = find_cut(&c.cuts, 0);
        if entry == NONE || c.cuts[entry as usize].1 != 0 || !entry_ok(f, &cert.contracts[entry as usize], abi) {
            return CC_ENTRY;
        }

        let mut size: u64 = 0;
        let mut s = 0;
        while s < n {
            size += seg_work(&segs[s]);
            s += 1;
        }
        let mut b = 0;
        while b < f.blocks.len() {
            size += f.blocks[b].instrs.len() as u64 + 1;
            b += 1;
        }
        let budget = MAX_WORK_FACTOR.saturating_mul(size);
        let bifs = bif_keys(f, abi);
        let mut work: u64 = 0;
        let mut p = 0;
        while p < c.paths.len() && code == VALID {
            code = path_code(ar, f, vals, segs, cert, p, budget, &bifs, abi, &mut work);
            p += 1;
        }
        // An overflowed arena interns every new node as node 0, so node equality (and every
        // walk above, accept or reject) means nothing: fail closed, as `certcheck::check` does.
        if ar.overflow {
            code = REJECT_SIZE;
        }
        code
    }

    /// Whether the arm sequence `arms` drives segment `s` from step 0 exactly to an end: an
    /// `End` step, or the failure exit of a fallible `Float` step (arm 1), consuming every arm
    /// (one per `Branch` and per fallible `Float`, as `next_event` does). `s` passed
    /// `check_segment` (step indices increase), so the walk terminates.
    fn arms_reach_end(s: &Segment, arms: &[u32]) -> bool {
        let mut step = 0usize;
        let mut k = 0usize;
        let mut ok = true;
        let mut done = false;
        while ok && !done {
            if step >= s.steps.len() {
                ok = false;
            } else {
                let stp = &s.steps[step];
                match &stp.kind {
                    StepKind::Branch { then_step, else_step, .. } => {
                        if k >= arms.len() || arms[k] > 1 {
                            ok = false;
                        } else {
                            step = if arms[k] == 0 { *then_step as usize } else { *else_step as usize };
                            k += 1;
                        }
                    }
                    StepKind::Float => {
                        if stp.fails != NONE {
                            if k >= arms.len() || arms[k] > 1 {
                                ok = false;
                            } else {
                                if arms[k] == 1 {
                                    done = true;
                                } else {
                                    step = stp.next as usize;
                                }
                                k += 1;
                            }
                        } else {
                            step = stp.next as usize;
                        }
                    }
                    StepKind::End => {
                        done = true;
                    }
                    _ => {
                        step = stp.next as usize;
                    }
                }
            }
        }
        ok && k == arms.len()
    }

    fn is_barrier(k: &StepKind) -> bool {
        match k {
            StepKind::Barrier { .. } => true,
            _ => false,
        }
    }

    /// Whether `pre` is a prefix of `xs`.
    fn is_prefix(pre: &[u32], xs: &[u32]) -> bool {
        let mut ok = pre.len() <= xs.len();
        let mut i = 0;
        while ok && i < pre.len() {
            ok = pre[i] == xs[i];
            i += 1;
        }
        ok
    }

    /// Does segment `s` have a call with an exception handler (`Barrier` with `exit`)?
    fn has_handler(s: &Segment) -> bool {
        let mut found = false;
        let mut k = 0;
        while k < s.steps.len() && !found {
            found = handler_step(&s.steps[k]);
            k += 1;
        }
        found
    }

    /// Is `stp` a call with an exception handler? (Loop-free so Aeneas can join the `&&`.)
    fn handler_step(stp: &SymStep) -> bool {
        is_barrier(&stp.kind) && stp.exit != NONE
    }

    /// Is path `p` of `c` a one-block path starting at cut `ci`? (Loop-free, as above.)
    fn path_of_cut(c: &CutCert, p: usize, ci: usize) -> bool {
        let pc = &c.paths[p];
        pc.g_blocks.len() == 1 && find_cut(&c.cuts, pc.g_blocks[0]) == ci as u32
    }

    /// **Target coverage, fail-closed**: for every segment (cut) the paths starting there take
    /// arm sequences that each drive the segment to an end, no two the same, and at every choice
    /// a path makes (a `Branch` or a fallible `Float`), the other arm is the prefix of some
    /// listed path of the same segment. So the listed paths are exactly the segment's arm tree:
    /// every target path is checked (an infeasible one too, refuted by its own decisions). A call
    /// step with an exception handler (`Barrier` whose `exit` is set) is refused: its handler
    /// edge is no arm the walk follows.
    fn tgt_cover(segs: &[Segment], cert: &Cert) -> u8 {
        let c = &cert.cut;
        let mut code = VALID;
        // A call with an exception handler (`Barrier` with `exit`): the walk does not follow the
        // handler edge, so that target path would be unchecked. Refused until exception
        // propagation is related (fail-closed).
        let mut si = 0;
        while si < segs.len() && code == VALID {
            if has_handler(&segs[si]) {
                code = CC_COVER;
            }
            si += 1;
        }
        let mut ci = 0;
        while ci < segs.len() && code == VALID {
            // The paths of cut `ci`.
            let mut mine: Vec<usize> = Vec::new();
            let mut p = 0;
            while p < c.paths.len() {
                if path_of_cut(c, p, ci) {
                    mine.push(p);
                }
                p += 1;
            }
            if mine.is_empty() {
                code = CC_COVER;
            }
            let mut i = 0;
            while i < mine.len() && code == VALID {
                let arms = &c.paths[mine[i]].g_arms;
                if !arms_reach_end(&segs[ci], arms) {
                    code = CC_COVER;
                }
                // No duplicate.
                let mut j = i + 1;
                while j < mine.len() && code == VALID {
                    if c.paths[mine[j]].g_arms == *arms {
                        code = CC_COVER;
                    }
                    j += 1;
                }
                // Every sibling arm is listed.
                let mut d = 0;
                while d < arms.len() && code == VALID {
                    let mut sib: Vec<u32> = Vec::new();
                    let mut t = 0;
                    while t < d {
                        sib.push(arms[t]);
                        t += 1;
                    }
                    sib.push(1 - arms[d]);
                    let mut found = false;
                    let mut q = 0;
                    while q < mine.len() && !found {
                        found = is_prefix(&sib, &c.paths[mine[q]].g_arms);
                        q += 1;
                    }
                    if !found {
                        code = CC_COVER;
                    }
                    d += 1;
                }
                i += 1;
            }
            ci += 1;
        }
        code
    }

    /// Path `p`: its start cut, its work charged before the walk, then the walk.
    fn path_code(ar: &mut Arena, f: &SsaFunction, vals: &[crate::witness::ValFact], segs: &[Segment], cert: &Cert, p: usize, budget: u64, bifs: &[(u32, u32, usize)], abi: &Abi, work: &mut u64) -> u8 {
        let pc = &cert.cut.paths[p];
        if pc.g_blocks.len() != 1 {
            return CC_FORMAT;
        }
        let ci = find_cut(&cert.cut.cuts, pc.g_blocks[0]);
        if ci == NONE {
            return CC_FORMAT;
        }
        *work += seg_work(&segs[ci as usize]) + walk_work(f, &pc.f_blocks);
        if *work > budget {
            return CC_WORK;
        }
        let code = path(ar, f, vals, segs, cert, p, ci as usize, bifs, abi, work);
        if code == VALID && *work > budget {
            CC_WORK
        } else {
            code
        }
    }

    fn path(ar: &mut Arena, f: &SsaFunction, vals: &[crate::witness::ValFact], segs: &[Segment], cert: &Cert, pi: usize, ci: usize, bifs: &[(u32, u32, usize)], abi: &Abi, work: &mut u64) -> u8 {
        let heap_reg = abi.heap_reg;
        let c = &cert.cut;
        let pc = &c.paths[pi];
        let px = &cert.paths[pi];
        let k = &cert.contracts[ci];
        let seg = &segs[ci];
        // Target start state from the contract.
        let mut st = MState::new();
        st.stack_lo = abi.stack_lo;
        st.heap_reg = abi.heap_reg;
        st.stack_hi = abi.stack_hi;
        // `st.terms` starts with the term values `start_loc` binds (LV): a term value no
        // location carries has no word here, so no fact about one is made up.
        let mut code = VALID;
        let mut i = 0;
        while i < k.mach_locs.len() && code == VALID {
            code = start_loc(ar, f, &k.mach_locs[i], &mut st, work);
            i += 1;
        }
        if code != VALID {
            return code;
        }
        // Bind the heap-top register before the walk, so every epoch's start snapshot holds it.
        if heap_reg != NONE {
            let _ = reg_get(ar, &mut st, heap_reg);
        }
        st.epoch_regs = st.regs.clone();
        let mut ps = P {
            env: Vec::new(),
            readable: Vec::new(),
            lits: Lits::new(),
            lit_at: Vec::new(),
            bars: Vec::new(),
            next_bar: 0,
            next_pair: 0,
            next_dec: 0,
            step: 0,
            epoch: 0,
            bifs: bifs.to_vec(),
            mem: Vec::new(),
            heap: NONE,
            heap0: NONE,
            bar_res: Vec::new(),
            decided: Vec::new(),
            facts: Vec::new(),
        };
        ps.env.resize(f.val_types.len(), NONE);
        ps.readable.resize(f.val_types.len(), false);
        mark_readable(f, k, &mut ps.readable);
        source4_facts(ar, f, vals, &mut ps);
        // Start facts: a fixnum fact on a value is the tag-test literal on its word.
        start_facts(ar, &c.inv[ci].facts, &mut ps.lits);
        // Barrier results: `Val(dst)` of the src row each tgt barrier is paired with.
        match paired_results(ar, f, pc, px) {
            Some(r) => ps.bar_res = r,
            None => return CC_SYNC,
        }
        // 1. The whole tgt walk: barriers get shared results, literals are recorded.
        let mut cur = Cursor { step: 0, choice: 0 };
        let mut end: Option<SegEnd> = None;
        let mut running = true;
        while running && code == VALID {
            let n0 = ar.nodes.len();
            let ev = next_event(ar, seg, &mut st, &pc.g_arms, &mut cur);
            *work += 1;
            let (c2, e2) = tgt_event(ar, seg, &mut st, &mut ps, &mut cur, ev);
            // A target step makes no source-value node (LV): fail-closed.
            code = step_code(ar, n0, c2);
            match e2 {
                Some(e) => {
                    end = Some(e);
                    running = false;
                }
                None => {}
            }
        }
        if code != VALID {
            return code;
        }
        if (cur.choice as usize) != pc.g_arms.len() {
            return CC_SYNC;
        }
        ps.epoch = st.epoch;
        ps.mem = st.mem.clone();
        ps.heap = if heap_reg == NONE { NONE } else { reg_get(ar, &mut st, heap_reg) };
        ps.heap0 = if heap_reg == NONE {
            NONE
        } else {
            let mut at0 = MState::new();
            at0.regs = st.epoch_regs.clone();
            reg_get(ar, &mut at0, heap_reg)
        };
        // 2. The src walk.
        let fo = src_walk(ar, f, cert, ci, px, pc, &mut ps, work);
        let (tb, targs) = match fo {
            SrcOut::Bad(x) => return x,
            SrcOut::Edge(t, a) => (t, a),
            SrcOut::Exit(t) => {
                if ps.next_bar != ps.bars.len() || ps.next_dec != px.decisions.len() || ps.next_pair != px.pairs.len() {
                    return CC_SYNC;
                }
                return match end {
                    Some(e) => exit_ok(ar, &ps, &t, &e, work),
                    None => CC_END,
                };
            }
            SrcOut::Raise(class, reason) => {
                if ps.next_bar != ps.bars.len() || ps.next_dec != px.decisions.len() || ps.next_pair != px.pairs.len() {
                    return CC_SYNC;
                }
                return match end {
                    Some(e) => raise_ok(ar, &ps, class, reason, &e, work),
                    None => CC_END,
                };
            }
        };
        if ps.next_bar != ps.bars.len() || ps.next_dec != px.decisions.len() || ps.next_pair != px.pairs.len() {
            return CC_SYNC;
        }
        // 3. End at a cut.
        let tl = match &end {
            Some(SegEnd::Edge { block, .. }) => *block,
            _ => return CC_END,
        };
        let ec = find_cut(&c.cuts, tl);
        if ec == NONE {
            return CC_END;
        }
        let fb = match pc.end {
            PathEnd::Block(b) => b,
            _ => return CC_END,
        };
        if c.cuts[ec as usize].1 != fb || tb != fb {
            return CC_END;
        }
        if pc.f_blocks.is_empty() && cert.cut_rank[ec as usize] >= cert.cut_rank[ci] {
            return CC_RANK;
        }
        // Bind the end block's parameters.
        let prm = &f.blocks[fb as usize].params;
        if prm.len() != targs.len() {
            return CC_END;
        }
        let mut q = 0;
        while q < prm.len() {
            ps.env[prm[q].0 as usize] = targs[q];
            q += 1;
        }
        let ek = &cert.contracts[ec as usize];
        let mut code = VALID;
        let mut i = 0;
        while i < ek.mach_locs.len() && code == VALID {
            code = end_loc(ar, f, &ps, &mut st, &ek.mach_locs[i], work);
            i += 1;
        }
        code
    }

    /// The start state's word at contract location `e.0` (meaning `e.1`).
    fn start_loc(ar: &mut Arena, f: &SsaFunction, e: &(MachLoc, LocMeaning), st: &mut MState, work: &mut u64) -> u8 {
        let (l, mng) = e;
        let v = meaning_node(ar, f, mng);
        if v == NONE {
            return CC_UNDEF;
        }
        let lits0 = Lits::new();
        let w = match mng {
            LocMeaning::Val { .. } => wexpand(ar, &lits0, v, 0, work),
            LocMeaning::EntryWord { .. } => v,
        };
        if w == NONE {
            return CC_UNDEF;
        }
        start_term(ar, f, mng, st);
        match l {
            MachLoc::Reg(r) => {
                reg_set(st, *r, w);
                VALID
            }
            _ => match loc_node(ar, l) {
                Some((a, wd)) => {
                    st.mem.push((a, wd, w));
                    VALID
                }
                None => CC_FORMAT,
            },
        }
    }

    /// A location bound to a term value `Val(u)` makes `Val(u)` a term of the start state (once).
    fn start_term(ar: &mut Arena, f: &SsaFunction, mng: &LocMeaning, st: &mut MState) {
        if let LocMeaning::Val { e: ValExpr::Val(u), .. } = mng {
            let ui = *u as usize;
            if ui < f.val_types.len() && f.val_types[ui] == crate::ssa::ValType::Term {
                let x = ar.val(*u);
                if !contains(&st.terms, x) {
                    st.terms.push(x);
                }
            }
        }
    }

    /// Start facts: a fixnum fact on a value is the tag-test literal on its word.
    fn start_facts(ar: &mut Arena, facts: &[(u32, crate::witness::ValFact)], lits: &mut Lits) {
        let mut j = 0;
        while j < facts.len() {
            if fixnum_fact(facts[j].1) {
                fix_lit(ar, facts[j].0, lits);
            }
            j += 1;
        }
    }

    fn fixnum_fact(x: crate::witness::ValFact) -> bool {
        match x {
            crate::witness::ValFact::SmallInt { lo, hi } => lo >= -(1i64 << 59) && hi < (1i64 << 59),
            _ => false,
        }
    }

    fn fix_lit(ar: &mut Arena, u: u32, lits: &mut Lits) {
        let x = ar.val(u);
        let fif = ar.imm(15);
        let t = ar.alu(crate::mach::AluOp::And, x, fif);
        let l = ar.intern(Node::SetCC(cond_code(Cond::Eq), t, fif));
        lits.push(l, true);
    }

    /// The result nodes of each paired tgt barrier: for pair `(ts, ss)` whose src row (step `ss`
    /// of the certificate's src path) is a barrier row with results (not `Send`, whose value is
    /// its message), the row's defs as `Val(dst)`: a barrier result denotes the returned value's
    /// representation in the current heap, like any `Val`, so it survives a GC as a root (the
    /// `Val` rule) instead of a fresh word that the GC would refresh. Others (a tail call's
    /// result, an unpaired barrier) keep fresh results. Relies on each `dst` being defined once
    /// on the path (SSA, a cut path never re-enters a block): a `dst` named twice is refused
    /// (`None`, fail closed).
    fn paired_results(ar: &mut Arena, f: &SsaFunction, pc: &crate::certfmt::PathCert, px: &crate::certfmt::PathExt) -> Option<Vec<(u32, Vec<u32>)>> {
        let mut out: Vec<(u32, Vec<u32>)> = Vec::new();
        let mut seen: Vec<u32> = Vec::new();
        let mut ok = true;
        let mut i = 0;
        while i < px.pairs.len() && ok {
            let (ts, ss) = px.pairs[i];
            match pair_results(ar, f, pc, ss, &mut seen) {
                Ok(Some(vs)) => out.push((ts, vs)),
                Ok(None) => {}
                Err(()) => ok = false,
            }
            i += 1;
        }
        if ok {
            Some(out)
        } else {
            None
        }
    }

    /// The `Val(dst)` results of the barrier row at src step `ss` (`None`: not a barrier row, or
    /// `Send`, whose result is the message); `Err` when a `dst` is already in `seen`.
    fn pair_results(ar: &mut Arena, f: &SsaFunction, pc: &crate::certfmt::PathCert, ss: u32, seen: &mut Vec<u32>) -> Result<Option<Vec<u32>>, ()> {
        let (b, k) = match src_row_at(f, pc, ss) {
            Some(x) => x,
            None => return Ok(None),
        };
        let row = &f.blocks[b].instrs[k];
        let send = matches!(row, SsaInstr::Send { .. });
        if send || barrier_key(row).is_none() {
            return Ok(None);
        }
        let mut defs: Vec<ValId> = Vec::new();
        crate::ssa::verify::instr_defs(row, &mut defs);
        let mut vs: Vec<u32> = Vec::new();
        let mut dup = false;
        let mut d = 0;
        while d < defs.len() && !dup {
            if contains_u32(seen, defs[d].0) {
                dup = true;
            } else {
                seen.push(defs[d].0);
                vs.push(ar.val(defs[d].0));
            }
            d += 1;
        }
        if dup {
            Err(())
        } else {
            Ok(Some(vs))
        }
    }

    fn contains_u32(xs: &[u32], x: u32) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < xs.len() && !found {
            found = xs[i] == x;
            i += 1;
        }
        found
    }

    /// The instruction at src step `ss` of the certificate's src path (`src_walk`'s numbering:
    /// one step per row, then one for the terminator); `None` for a terminator or past the path.
    fn src_row_at(f: &SsaFunction, pc: &crate::certfmt::PathCert, ss: u32) -> Option<(usize, usize)> {
        let mut step: u32 = 0;
        let mut out = None;
        let mut bad = false;
        let mut bi = 0;
        while bi < pc.f_blocks.len() && out.is_none() && !bad {
            let b = pc.f_blocks[bi] as usize;
            if b >= f.blocks.len() {
                bad = true;
            } else {
                let n = f.blocks[b].instrs.len();
                if ss >= step && ((ss - step) as usize) < n {
                    out = Some((b, (ss - step) as usize));
                }
                step = step.saturating_add(n as u32).saturating_add(1);
            }
            bi += 1;
        }
        if bad {
            None
        } else {
            out
        }
    }

    /// One tgt event: literals recorded, barriers given shared fresh results. Returns the code
    /// and the segment end when the walk ended.
    fn tgt_event(ar: &mut Arena, seg: &Segment, st: &mut MState, ps: &mut P, cur: &mut Cursor, ev: Ev) -> (u8, Option<SegEnd>) {
        match ev {
            Ev::Bad(x) => (x, None),
            Ev::Branch { step, cond, taken } => {
                ps.lits.push(cond, taken);
                ps.lit_at.push((step, cond, taken, st.epoch));
                (VALID, None)
            }
            Ev::Fails { step, fails, failed } => {
                ps.lits.push(fails, failed);
                ps.lit_at.push((step, fails, failed, st.epoch));
                // A failure exit of a tgt float step leaves the segment: v0 does not relate it
                // (uncovered).
                if failed {
                    (CC_END, None)
                } else {
                    (VALID, None)
                }
            }
            Ev::Barrier { step, op, imm, args } => {
                let nres = result_count(&seg.steps[step as usize].writes);
                let mut res: Vec<u32> = Vec::new();
                let mut vals: Vec<u32> = Vec::new();
                let mut j = 0;
                while j < ps.bar_res.len() {
                    if ps.bar_res[j].0 == step {
                        vals = ps.bar_res[j].1.clone();
                    }
                    j += 1;
                }
                let mut r = 0;
                while r < nres {
                    if vals.len() == nres {
                        res.push(vals[r]);
                    } else {
                        res.push(ar.fresh());
                    }
                    r += 1;
                }
                let epoch = st.epoch;
                if finish_barrier(ar, seg, st, step, &res, cur) {
                    if barrier_collects(op) {
                        filter_lits(ar, &mut ps.lits, st.epoch);
                    }
                    ps.bars.push(Bar { step, op, imm, args, results: res, epoch });
                    (VALID, None)
                } else {
                    (CC_SYNC, None)
                }
            }
            Ev::Gc { .. } => {
                filter_lits(ar, &mut ps.lits, st.epoch);
                (VALID, None)
            }
            Ev::End { end: e, .. } => (VALID, Some(e)),
        }
    }

    /// At an epoch boundary (a `Gc` step, a barrier that may collect; `epoch` the new one): the
    /// literals recorded so far are kept only if the collection cannot change what they say
    /// (NODE-ID 4): the literal's node is GC-stable (`gc_stable`: words built from stable
    /// leaves, a load of an earlier epoch included), or it compares a masked word with an
    /// immediate where both the mask and the constant keep the primary tag's two low bits set
    /// (`relocation_invariant_tag_test`). Every other literal is dropped (fail-closed).
    fn filter_lits(ar: &Arena, lits: &mut Lits, epoch: u32) {
        let mut kept: Vec<(u32, bool)> = Vec::new();
        let mut i = 0;
        while i < lits.v.len() {
            let n = lits.v[i].0;
            if gc_stable(ar, n, epoch) || relocation_invariant_tag_test(ar, n, lits.v[i].1) {
                kept.push(lits.v[i]);
            }
            i += 1;
        }
        lits.v = kept;
    }

    /// `SetCC(c, And(w, Imm mask), Imm k)` asserting equality (`Eq` true or `Ne` false, `asserts_equal`) (either operand order of the
    /// comparison and of the `And`) with `mask & 3 == 3` and `k & 3 == 3`: a test of an immediate primary tag (and
    /// bits above it), which a collection never changes (it moves boxed objects, not immediates).
    fn relocation_invariant_tag_test(ar: &Arena, n: u32, polarity: bool) -> bool {
        if n == NONE || (n as usize) >= ar.nodes.len() {
            return false;
        }
        match ar.get(n) {
            Node::SetCC(c, a, b) => asserts_equal(c, polarity) && (masked_vs_imm(ar, a, b) || masked_vs_imm(ar, b, a)),
            _ => false,
        }
    }

    /// Does the literal `SetCC(c, ..)` with `polarity` assert that the masked word *equals* the
    /// constant (`Eq` true, `Ne` false)? Only that direction survives a collection: "not equal"
    /// may hold of a non-root pointer that the collection kills (V2), so it is dropped unless
    /// the whole literal is GC-stable.
    fn asserts_equal(c: u8, polarity: bool) -> bool {
        (c == cond_code(Cond::Eq) && polarity) || (c == cond_code(Cond::Ne) && !polarity)
    }

    /// `m` is `And(w, Imm mask)` (or `And(Imm mask, w)`) and `k` is `Imm c`, with both low tag
    /// bits set in `mask` and `c`, and `w` the word of values only (`value_and_tree`): then the
    /// test holds only if every value operand of `w` is an immediate term, which no collection
    /// moves. Pointer arithmetic (`Add(Val x, 1)`) is not such a word.
    fn masked_vs_imm(ar: &Arena, m: u32, k: u32) -> bool {
        if m == NONE || k == NONE || (m as usize) >= ar.nodes.len() || (k as usize) >= ar.nodes.len() {
            return false;
        }
        let c = match ar.get(k) {
            Node::Imm(c) => c,
            _ => return false,
        };
        match ar.get(m) {
            Node::And(x, y) => masked_operand_ok(ar, x, y, c) || masked_operand_ok(ar, y, x, c),
            _ => false,
        }
    }

    /// `mask_node` is `Imm mask` with `mask & 3 == 3`, `c & 3 == 3`, and `w` a value-word tree.
    fn masked_operand_ok(ar: &Arena, mask_node: u32, w: u32, c: u64) -> bool {
        if mask_node == NONE || (mask_node as usize) >= ar.nodes.len() {
            return false;
        }
        match ar.get(mask_node) {
            Node::Imm(mask) => (mask & 3 == 3) && (c & 3 == 3) && value_and_tree(ar, w),
            _ => false,
        }
    }

    /// Is `w` a value node, or an `And` tree whose leaves are value nodes (iterative, at most
    /// `GC_STABLE_MAX` nodes)? Its low two bits are `11` only if every value leaf's are, i.e.
    /// every leaf is an immediate term (or an unboxed raw word, which is never relocated).
    fn value_and_tree(ar: &Arena, w: u32) -> bool {
        let mut work: Vec<u32> = Vec::new();
        work.push(w);
        let mut ok = true;
        let mut i = 0;
        while i < work.len() && ok {
            if work.len() > GC_STABLE_MAX {
                ok = false;
            } else {
                ok = value_and_node(ar, work[i], &mut work);
            }
            i += 1;
        }
        ok
    }

    /// One node of `value_and_tree`: a value node, or an `And` whose operands are appended.
    fn value_and_node(ar: &Arena, n: u32, work: &mut Vec<u32>) -> bool {
        if n == NONE || (n as usize) >= ar.nodes.len() {
            return false;
        }
        if is_value_node(ar, n) {
            return true;
        }
        match ar.get(n) {
            Node::And(a, b) => {
                work.push(a);
                work.push(b);
                true
            }
            _ => false,
        }
    }

    fn result_count(ws: &[Write]) -> usize {
        let mut n = 0;
        let mut w = 0;
        while w < ws.len() {
            if ws[w].val != NONE {
                n += 1;
            }
            w += 1;
        }
        n
    }

    /// The end contract's location `e.0` holds the word of meaning `e.1` in the end state.
    fn end_loc(ar: &mut Arena, f: &SsaFunction, ps: &P, st: &mut MState, e: &(MachLoc, LocMeaning), work: &mut u64) -> u8 {
        let (l, mng) = e;
        let want = want_word(ar, f, ps, mng, st.epoch, work);
        if want == NONE {
            return CC_UNDEF;
        }
        let got = match l {
            MachLoc::Reg(r) => reg_get(ar, st, *r),
            _ => match loc_node(ar, l) {
                Some((a, wd)) => mem_read(ar, st, a, wd),
                None => NONE,
            },
        };
        if got != want {
            CC_END
        } else {
            VALID
        }
    }

    fn want_word(ar: &mut Arena, f: &SsaFunction, ps: &P, mng: &LocMeaning, epoch: u32, work: &mut u64) -> u32 {
        match mng {
            LocMeaning::Val { e, .. } => {
                let v = match e {
                    ValExpr::Val(u) => src_val(ar, f, ps, *u),
                    ValExpr::Const(u) => const_node(ar, f, *u),
                    _ => NONE,
                };
                if v == NONE {
                    NONE
                } else if epoch == ps.epoch {
                    vword(ar, ps, v, work)
                } else {
                    wexpand(ar, &ps.lits, v, epoch, work)
                }
            }
            LocMeaning::EntryWord { reg } => ar.intern(Node::Csr(*reg as u8)),
        }
    }

    /// A src value's node on this path: defined on the path, or readable from the start
    /// contract (`Val(u)`), or a constant.
    fn src_val(ar: &mut Arena, f: &SsaFunction, ps: &P, u: u32) -> u32 {
        if (u as usize) >= ps.env.len() {
            NONE
        } else if ps.env[u as usize] != NONE {
            ps.env[u as usize]
        } else if ps.readable[u as usize] {
            ar.val(u)
        } else {
            const_node(ar, f, u)
        }
    }

    enum SrcOut {
        Edge(u32, Vec<u32>),
        Exit(TermSym),
        /// `Raise { class, reason }`: the constant class and the reason's symbol.
        Raise(u64, u32),
        Bad(u8),
    }

    fn syms(ar: &mut Arena, f: &SsaFunction, ps: &P, vs: &[ValId]) -> Vec<u32> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < vs.len() {
            out.push(src_val(ar, f, ps, vs[i].0));
            i += 1;
        }
        out
    }

    fn has_none(xs: &[u32]) -> bool {
        let mut i = 0;
        let mut b = false;
        while i < xs.len() {
            if xs[i] == NONE {
                b = true;
            }
            i += 1;
        }
        b
    }

    fn next_dec(ps: &mut P, px: &crate::certfmt::PathExt) -> Option<Decision> {
        if ps.next_dec < px.decisions.len() {
            let d = px.decisions[ps.next_dec];
            ps.next_dec += 1;
            Some(d)
        } else {
            None
        }
    }

    /// The tgt literal recorded at segment step `step`, with the epoch it was taken in.
    fn lit_ep_of(ps: &P, step: u32) -> Option<(u32, bool, u32)> {
        let mut out = None;
        let mut i = 0;
        while i < ps.lit_at.len() {
            if ps.lit_at[i].0 == step {
                out = Some((ps.lit_at[i].1, ps.lit_at[i].2, ps.lit_at[i].3));
            }
            i += 1;
        }
        out
    }

    /// The premises a `FromTgtWord` names, as a literal set (each must exist on the path, taken
    /// in the decision's epoch `ep`: a literal of an earlier epoch may be about words a
    /// collection has since moved, NODE-ID 4).
    fn premises(ps: &P, px: &crate::certfmt::PathExt, first: u32, count: u32, ep: u32) -> Option<Lits> {
        let mut l = Lits::new();
        let mut ok = (first as usize).saturating_add(count as usize) <= px.word_premises.len();
        let mut i = 0;
        while ok && i < count {
            match px.word_premises[(first + i) as usize] {
                WordPremise::TgtLit { step, polarity } => match lit_ep_of(ps, step) {
                    Some((n, pol, lep)) => {
                        if pol == polarity && lep == ep {
                            l.push(n, pol);
                        } else {
                            ok = false;
                        }
                    }
                    None => ok = false,
                },
                // Start facts are already tag-test literals of `ps.lits`; `Decided` is reserved.
                _ => ok = false,
            }
            i += 1;
        }
        if ok {
            Some(l)
        } else {
            None
        }
    }

    /// Does decision `d` justify that src condition `cond` (a value node: a `Bool`-lane
    /// compare, or a `Fails` predicate) `holds`?
    fn justifies(ar: &mut Arena, ps: &P, px: &crate::certfmt::PathExt, d: Decision, cond: u32, holds: bool, work: &mut u64) -> bool {
        match d {
            Decision::Const => match ar.get(cond) {
                Node::BoolC(b) => b == holds,
                _ => false,
            },
            Decision::FromTgtWord { step, rule, first, count } => {
                let (lit, pol, ep) = match lit_ep_of(ps, step) {
                    Some(x) => x,
                    None => return false,
                };
                let pre = match premises(ps, px, first, count, ep) {
                    Some(l) => l,
                    None => return false,
                };
                word_rule(ar, ps, &pre, rule, cond, holds, lit, pol, ep, work)
            }
            Decision::Derive { step, first, count } => derive_decision(ar, ps, px, step, first, count, cond, holds, work),
            _ => false,
        }
    }

    /// `Decision::Derive` (RULES.md "DERIVE"): the derivation `px.derive_steps[first ..
    /// first + count]` replayed over Γ of the epoch `ep` of the target literal at `step`
    /// (`lit_ep_of`, as rule 9's premises): word layer = the path's literals of `ep`; value
    /// layer = source 3 (`ps.decided`; source 4 not wired); `unborn` = the result nodes of the
    /// paired barriers that ran in `ep` or later (born after `ep`).
    #[allow(clippy::too_many_arguments)]
    fn derive_decision(ar: &mut Arena, ps: &P, px: &crate::certfmt::PathExt, step: u32, first: u32, count: u32, cond: u32, holds: bool, work: &mut u64) -> bool {
        match derive_run(ar, ps, px, step, first, count, cond, work) {
            Some(st) => crate::certcheck_derive::concludes(&st, cond, holds),
            None => false,
        }
    }

    /// The replayed state of a DERIVE derivation for `cond` (`None`: no epoch at `step`, steps
    /// out of range, or an overflowed arena). Γ: the path's literals of the epoch (source 1),
    /// the decided src conditions of the path (source 3, `ps.decided`).
    #[allow(clippy::too_many_arguments, clippy::question_mark)] // the early return stays a `match` (no `?` in this file)
    fn derive_run(ar: &mut Arena, ps: &P, px: &crate::certfmt::PathExt, step: u32, first: u32, count: u32, cond: u32, work: &mut u64) -> Option<crate::certcheck_derive::St> {
        use crate::certcheck_derive::{derive_replay_range, Gamma};
        let ep = match lit_ep_of(ps, step) {
            Some(x) => x.2,
            None => return None,
        };
        let end = (first as usize).saturating_add(count as usize);
        if end > px.derive_steps.len() {
            return None;
        }
        let mut g = Gamma { epoch: ep, lits: Lits::new(), vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal: cond };
        let mut i = 0;
        while i < ps.lit_at.len() {
            if ps.lit_at[i].3 == ep {
                g.lits.push(ps.lit_at[i].1, ps.lit_at[i].2);
            }
            i += 1;
        }
        let mut j = 0;
        while j < ps.decided.len() {
            g.vals.push(ps.decided[j]);
            j += 1;
        }
        let mut q = 0;
        while q < ps.facts.len() {
            g.vals.push(ps.facts[q]);
            q += 1;
        }
        let mut b = 0;
        while b < ps.bars.len() {
            if ps.bars[b].epoch >= ep {
                unborn_results(ps, ps.bars[b].step, &mut g.unborn);
            }
            b += 1;
        }
        let st = derive_replay_range(ar, &g, &px.derive_steps, first as usize, end, work);
        if ar.overflow {
            None
        } else {
            Some(st)
        }
    }

    /// The result nodes of the paired barrier at target step `step` (`ps.bar_res`).
    fn unborn_results(ps: &P, step: u32, out: &mut Vec<u32>) {
        let mut i = 0;
        while i < ps.bar_res.len() {
            if ps.bar_res[i].0 == step {
                let mut k = 0;
                while k < ps.bar_res[i].1.len() {
                    out.push(ps.bar_res[i].1[k]);
                    k += 1;
                }
            }
            i += 1;
        }
    }

    fn negate(c: u8) -> u8 {
        let pairs = [
            (Cond::Eq, Cond::Ne),
            (Cond::Lt, Cond::Ge),
            (Cond::Le, Cond::Gt),
            (Cond::Ult, Cond::Uge),
            (Cond::Ule, Cond::Ugt),
            (Cond::Ovf, Cond::NoOvf),
        ];
        let mut out = 255u8;
        let mut i = 0;
        while i < pairs.len() {
            if cond_code(pairs[i].0) == c {
                out = cond_code(pairs[i].1);
            } else if cond_code(pairs[i].1) == c {
                out = cond_code(pairs[i].0);
            }
            i += 1;
        }
        out
    }

    /// `W_TERM_ORDER`: term `<` of two smalls is the signed word order (`<` code 4, `>=` code 5).
    fn term_order_rule(ar: &mut Arena, pre: &Lits, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool) -> bool {
        let lt = op == OP_CMP + 4;
        let ge = op == OP_CMP + 5;
        (lt || ge)
            && wb != NONE
            && is_small(ar, pre, wa)
            && is_small(ar, pre, wb)
            && lit_says(ar, lit, pol, cond_code(Cond::Lt), wa, wb, if lt { holds } else { !holds })
    }

    /// `W_EXACT_EQ_IMM`: `=:=` / `=/=` against an immediate constant word is word equality. The
    /// constant must carry an immediate primary tag (`c & 3 == 3`): "different words ⇒ not `=:=`"
    /// fails for a pointer-tagged constant (two boxed terms can be equal at different addresses).
    fn exact_eq_imm_rule(ar: &mut Arena, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool) -> bool {
        let eq = op == OP_CMP;
        let ne = op == OP_CMP + 1;
        let imm = immediate_imm(ar, wa) || (wb != NONE && immediate_imm(ar, wb));
        (eq || ne) && imm && lit_says(ar, lit, pol, cond_code(Cond::Eq), wa, wb, if eq { holds } else { !holds })
    }

    /// Is `w` a constant word with an immediate primary tag (`Imm(c)`, `c & 3 == 3`)?
    fn immediate_imm(ar: &Arena, w: u32) -> bool {
        match ar.imm_of(w) {
            Some(c) => c & 3 == 3,
            None => false,
        }
    }

    /// The inline equality fast paths of a term comparison (`mach::equality_tests`):
    /// * equal words are equal terms (`==` / `=:=` hold), from a literal that the words are equal;
    /// * for `=:=`, different primary tags (`(wa ^ wb) & 3 != 0`) are different terms;
    /// * for `=:=`, an immediate word (`w & 3 == 3`) is not a literal-pool term (`Literal(n)`, a
    ///   tagged pointer, never an immediate).
    pub(super) fn term_eq_fast_rule(ar: &mut Arena, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool) -> bool {
        if op < OP_CMP || op > OP_CMP + 3 || wb == NONE {
            return false;
        }
        let c = op - OP_CMP;
        // Literal `true` / `false` (not `c == 0 || c == 2`): the extraction keeps them `Bool`.
        let eq_op = if c == 0 || c == 2 { true } else { false };
        let exact = if c <= 1 { true } else { false };
        // The decision says the terms are equal iff `equal`.
        let equal = if eq_op == holds { true } else { false };
        let eq = cond_code(Cond::Eq);
        if equal {
            lit_says(ar, lit, pol, eq, wa, wb, true) || lit_says(ar, lit, pol, eq, wb, wa, true)
        } else if exact {
            let three = ar.imm(3);
            let zero = ar.imm(0);
            let x = ar.alu(AluOp::Xor, wa, wb);
            let tags = ar.alu(AluOp::And, x, three);
            let ta = ar.alu(AluOp::And, wa, three);
            let tb = ar.alu(AluOp::And, wb, three);
            let lit_a = matches!(ar.get(wa), Node::Literal(_));
            let lit_b = matches!(ar.get(wb), Node::Literal(_));
            lit_says(ar, lit, pol, eq, tags, zero, false)
                || (lit_b && lit_says(ar, lit, pol, eq, ta, three, true))
                || (lit_a && lit_says(ar, lit, pol, eq, tb, three, true))
        } else {
            false
        }
    }

    /// `W_TERM_CMP`: src decision `Cmp(OP_CMP + c)(a, b)` (words `wa`, `wb`) by literal `lit`,
    /// the sign test of a resolved term comparison `TermCmp(exact, wa, wb, e)` against 0.
    /// The comparison node must be of the literal's epoch `ep` (`TermCmp(.., y, n)` with
    /// `y == ep`): after a collection the operands' words are new addresses while `memAt y` is the
    /// old memory (NODE-ID 2).
    pub(super) fn term_cmp_rule(ar: &mut Arena, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool, ep: u32) -> bool {
        if op < OP_CMP || op > OP_CMP + 5 || wb == NONE {
            return false;
        }
        let c = op - OP_CMP;
        let exact: u32 = if c <= 1 { 1 } else { 0 };
        let (t, z) = match ar.get(lit) {
            Node::SetCC(_, p, q) => (p, q),
            _ => return false,
        };
        let shape = match term_cmp_of(ar.get(t)) {
            Some((x, a, b, y, _)) => x == exact && a == wa && b == wb && y == ep,
            None => false,
        };
        if !shape || ar.imm_of(z) != Some(0) {
            return false;
        }
        if c == 4 {
            lit_says(ar, lit, pol, cond_code(Cond::Lt), t, z, holds)
        } else if c == 5 {
            lit_says(ar, lit, pol, cond_code(Cond::Lt), t, z, !holds)
        } else if c == 0 || c == 2 {
            lit_says(ar, lit, pol, cond_code(Cond::Eq), t, z, holds)
        } else {
            lit_says(ar, lit, pol, cond_code(Cond::Eq), t, z, !holds)
        }
    }

    /// `lit` with polarity `pol` says `SetCC(c, a, b)` is `holds`: equal node and polarity, or
    /// the negated condition with the opposite polarity.
    fn lit_says(ar: &mut Arena, lit: u32, pol: bool, c: u8, a: u32, b: u32, holds: bool) -> bool {
        // A compare with a missing operand is no literal's (and `SetCC` with a `NONE` operand
        // is not interned: ARENA-CHILDREN-BELOW).
        if a == NONE || b == NONE {
            return false;
        }
        let x = ar.intern(Node::SetCC(c, a, b));
        let nc = negate(c);
        if lit == x && pol == holds {
            true
        } else if nc != 255 {
            let y = ar.intern(Node::SetCC(nc, a, b));
            lit == y && pol != holds
        } else {
            false
        }
    }

    /// The header-subtag operand of literal `lit` about word `w`: `lit` is `SetCC(c, p, q)` with
    /// `p = And(Load(w - 2, e), HDR_SUBTAG_MASK)` (the header word of `w`'s object, read in
    /// some epoch `e`: a header never changes); `p`, or `None`.
    ///
    /// Reading the header in any epoch relies on: a header word is immutable, and a pointer
    /// word that survives an epoch boundary still points at the same object (a GC that moves
    /// an object replaces every root holding it with a fresh node at the barrier, so the old
    /// pointer node never again matches a src value's current word).
    fn header_subtag_of(ar: &mut Arena, lit: u32, w: u32, ep: u32) -> Option<u32> {
        let p = match ar.get(lit) {
            Node::SetCC(_, p, _) => p,
            _ => return None,
        };
        // `And` operands in either order (the arena orders commutative operands).
        let (x, m) = match ar.get(p) {
            Node::And(a, b) => {
                if ar.imm_of(b) == Some(crate::abi::HDR_SUBTAG_MASK) {
                    (a, b)
                } else {
                    (b, a)
                }
            }
            _ => return None,
        };
        if ar.imm_of(m) != Some(crate::abi::HDR_SUBTAG_MASK) {
            return None;
        }
        match ar.get(x) {
            // The header read of the literal's own epoch only (like `word_at`): a header read
            // before a collection is about the old copy.
            Node::Load(a, e) => {
                if e == ep && base_off(ar, a) == (w, -2) {
                    Some(p)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Is `x` the word `[w + off]` read in some epoch (`Load(w + off, e)`)? Headers and tuple
    /// fields never change, and a pointer word that survives an epoch boundary still points at
    /// the same object (see `header_subtag_of`).
    fn word_at(ar: &Arena, x: u32, w: u32, off: i64, ep: u32) -> bool {
        match ar.get(x) {
            // Read in the current epoch only: a word read before a collection is not the
            // current object's.
            Node::Load(a, e) => e == ep && base_off(ar, a) == (w, off),
            _ => false,
        }
    }

    /// The operands `(x, k)` of literal `lit` (`SetCC(c, x, k)`) when `k` is an immediate.
    fn lit_vs_imm(ar: &Arena, lit: u32) -> Option<(u32, u64)> {
        match ar.get(lit) {
            Node::SetCC(_, x, k) => ar.imm_of(k).map(|c| (x, c)),
            _ => None,
        }
    }

    /// Some literal of `pre` says the header word of `w` (read in any epoch) equals `hdr`.
    fn pre_header_is(ar: &mut Arena, pre: &Lits, w: u32, hdr: u64, ep: u32) -> bool {
        let k = ar.imm(hdr);
        let mut found = false;
        let mut i = 0;
        while i < pre.v.len() && !found {
            if let Node::SetCC(_, x, q) = ar.get(pre.v[i].0) {
                found = q == k && word_at(ar, x, w, -2, ep) && says_eq(ar, pre, x, k);
            }
            i += 1;
        }
        found
    }

    /// `W_HDR_ARITY`: tuple arity tests from the exact header word (`make_header(HDR_TUPLE, n)`
    /// is the header of exactly the tuples of arity `n`).
    /// - `TestArity(w, n)`: the literal compares the header with `make_header(HDR_TUPLE, n)`
    ///   (or the header `>> 6` with `n`). No tag premise: on a non-tuple `TestArity` is
    ///   malformed in the src semantics (`FullSsaSpec` `.tupleArity`, `beam_validator`), so
    ///   only tuples reach it, whose header is `n << 6` exactly. This relies on the src being
    ///   safe on the path (`CheckMachSound` is used under `SafeFrom`): a path where `w` is not a
    ///   tuple (and the target reads an arbitrary `[w - 2]`) is one where the src already went
    ///   wrong.
    /// - `is_tuple(w)` true: a premise says boxed, the literal says the header is some
    ///   `make_header(HDR_TUPLE, m)`.
    /// - `IsTaggedTuple(w, arity, tag)` (`arity >= 1`): true when premises say boxed and the
    ///   header is `make_header(HDR_TUPLE, arity)` and the literal says field 0 (`[w + 6]`)
    ///   is `encode_atom(tag)`; false when the literal says not boxed, or (boxed) the header
    ///   differs, or (boxed, that header) field 0 differs. Non-tuples are `false` in the src.
    #[allow(clippy::too_many_arguments)]
    fn hdr_arity_rule(ar: &mut Arena, pre: &Lits, op: u16, w: u32, b: u32, holds: bool, lit: u32, pol: bool, ep: u32) -> bool {
        use crate::abi::{encode_atom, make_header, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
        let (x, k) = match lit_vs_imm(ar, lit) {
            Some(p) => p,
            None => return false,
        };
        let kn = ar.imm(k);
        let eq = cond_code(Cond::Eq);
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w, k3);
        let boxed = ar.imm(TAG_PRIMARY_BOXED);
        let boxed_pre = says_eq(ar, pre, tag, boxed);
        if op == OP_TEST_ARITY {
            let n = match ar.get(b) {
                Node::Int(n) => n,
                _ => return false,
            };
            // `n` in `0..2^30` (literal bounds: a constant shift extracts as a panicking shift).
            if n < 0 || n >= 0x4000_0000 {
                return false;
            }
            let whole = word_at(ar, x, w, -2, ep) && k == make_header(HDR_TUPLE, n as u64);
            let shifted = match ar.get(x) {
                Node::Shift(c, h, 6) => c == shift_code(crate::mach::ShiftOp::Shr) && word_at(ar, h, w, -2, ep) && k == n as u64,
                _ => false,
            };
            (whole || shifted) && lit_says(ar, lit, pol, eq, x, kn, holds)
        } else if op == OP_TYPE_TEST + 12 {
            holds && boxed_pre && word_at(ar, x, w, -2, ep) && k & 0x3F == 0 && lit_says(ar, lit, pol, eq, x, kn, true)
        } else if op == OP_IS_TAGGED_TUPLE {
            let p = match ar.get(b) {
                Node::Int(p) => p as u64,
                _ => return false,
            };
            let (arity, atom) = (p >> 32, p & 0xFFFF_FFFF);
            if arity == 0 || arity >= 0x100_0000 || atom >= 0x100_0000 {
                return false;
            }
            let hdr = make_header(HDR_TUPLE, arity);
            let field = word_at(ar, x, w, 6, ep) && k == encode_atom(atom as u32);
            let header = word_at(ar, x, w, -2, ep) && k == hdr;
            if holds {
                boxed_pre && pre_header_is(ar, pre, w, hdr, ep) && field && lit_says(ar, lit, pol, eq, x, kn, true)
            } else {
                lit_says(ar, lit, pol, eq, tag, boxed, false)
                    || (boxed_pre && header && lit_says(ar, lit, pol, eq, x, kn, false))
                    || (boxed_pre && pre_header_is(ar, pre, w, hdr, ep) && field && lit_says(ar, lit, pol, eq, x, kn, false))
            }
        } else {
            false
        }
    }

    /// Some literal of `l` says `p != q` (`SetCC(Ne, p, q)` true or `SetCC(Eq, p, q)` false,
    /// either operand order).
    fn says_ne(ar: &Arena, l: &Lits, p: u32, q: u32) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < l.v.len() && !found {
            let (n, pol) = l.v[i];
            if let Node::SetCC(c, a, b) = ar.get(n) {
                let ne = (c == cond_code(Cond::Ne) && pol) || (c == cond_code(Cond::Eq) && !pol);
                found = ne && ((a == p && b == q) || (a == q && b == p));
            }
            i += 1;
        }
        found
    }

    /// `W_TYPE_SET`: type test `code` on word `w` from the literals `l` (the path's premises and
    /// the decision's own literal) and the type's row of `type_shape`. True: one immediate test
    /// holds, or `w` is boxed and its header subtag is one of `S`. False: every immediate test
    /// fails, and (`S` empty, or `w` is not boxed, or its header subtag is none of `S`).
    fn type_set_rule(ar: &mut Arena, l: &Lits, code: u16, w: u32, holds: bool, ep: u32) -> bool {
        use crate::abi::{TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
        if code == 8 || code == 9 {
            return binary_rule(ar, l, code == 8, w, holds, ep);
        }
        let (imms, subs) = match type_shape(code) {
            Some(x) => x,
            None => return false,
        };
        let hdrs = header_operands(ar, l, w, ep);
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w, k3);
        let boxed = ar.imm(TAG_PRIMARY_BOXED);
        let mut imm_true = false;
        let mut imm_all_false = true;
        let mut j = 0;
        while j < imms.len() {
            let (mask, imm) = imms[j];
            let lhs = if mask == u64::MAX {
                w
            } else {
                let k = ar.imm(mask);
                ar.alu(crate::mach::AluOp::And, w, k)
            };
            let iv = ar.imm(imm);
            if says_eq(ar, l, lhs, iv) {
                imm_true = true;
            }
            if !says_ne(ar, l, lhs, iv) {
                imm_all_false = false;
            }
            j += 1;
        }
        // Some header operand equal to one of `S` / different from all of `S`.
        let mut sub_true = false;
        let mut sub_all_false = false;
        let mut h = 0;
        while h < hdrs.len() {
            let mut all_ne = true;
            let mut t = 0;
            while t < subs.len() {
                let sv = ar.imm(subs[t]);
                if says_eq(ar, l, hdrs[h], sv) {
                    sub_true = true;
                }
                if !says_ne(ar, l, hdrs[h], sv) {
                    all_ne = false;
                }
                t += 1;
            }
            if all_ne {
                sub_all_false = true;
            }
            h += 1;
        }
        let is_boxed = says_eq(ar, l, tag, boxed);
        let not_boxed = says_ne(ar, l, tag, boxed);
        if holds {
            imm_true || (is_boxed && sub_true)
        } else {
            imm_all_false && (subs.is_empty() || not_boxed || (is_boxed && sub_all_false))
        }
    }

    /// The header subtag operands `And([w - 2], HDR_SUBTAG_MASK)` (epoch `ep`) the literals of
    /// `l` compare.
    fn header_operands(ar: &mut Arena, l: &Lits, w: u32, ep: u32) -> Vec<u32> {
        let mut hdrs: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < l.v.len() {
            if let Some(p) = header_subtag_of(ar, l.v[i].0, w, ep) {
                if !hdrs.contains(&p) {
                    hdrs.push(p);
                }
            }
            i += 1;
        }
        hdrs
    }

    /// Some literal of `l` says one of the header operands `hdrs` equals (`eq`) / differs from
    /// (`!eq`) the subtag `sub`.
    fn hdr_says(ar: &mut Arena, l: &Lits, hdrs: &[u32], sub: u64, eq: bool) -> bool {
        let sv = ar.imm(sub);
        let mut found = false;
        let mut h = 0;
        while h < hdrs.len() && !found {
            found = if eq { says_eq(ar, l, hdrs[h], sv) } else { says_ne(ar, l, hdrs[h], sv) };
            h += 1;
        }
        found
    }

    /// Some header operand of `hdrs` is said different from every subtag of `subs`.
    fn hdr_none_of(ar: &mut Arena, l: &Lits, hdrs: &[u32], subs: &[u64]) -> bool {
        let mut found = false;
        let mut h = 0;
        while h < hdrs.len() && !found {
            let mut all_ne = true;
            let mut t = 0;
            while t < subs.len() {
                let sv = ar.imm(subs[t]);
                if !says_ne(ar, l, hdrs[h], sv) {
                    all_ne = false;
                }
                t += 1;
            }
            found = all_ne;
            h += 1;
        }
        found
    }

    /// Is `p` the masked payload word `And(x, mask)` (operands in either order) with `x` the
    /// word `[w + off]` of epoch `ep`, shifted right by `shr` first when `shr != 0`
    /// (`Shift(Shr, [w + off], shr)`)?
    fn masked_word(ar: &Arena, p: u32, w: u32, off: i64, shr: u8, mask: u64, ep: u32) -> bool {
        let (a, b) = match ar.get(p) {
            Node::And(a, b) => (a, b),
            _ => return false,
        };
        let x = if ar.imm_of(b) == Some(mask) {
            a
        } else if ar.imm_of(a) == Some(mask) {
            b
        } else {
            return false;
        };
        if shr == 0 {
            word_at(ar, x, w, off, ep)
        } else {
            match ar.get(x) {
                Node::Shift(c, y, k) => c == shift_code(crate::mach::ShiftOp::Shr) && k == shr && word_at(ar, y, w, off, ep),
                _ => false,
            }
        }
    }

    /// Some literal of `l` compares a masked payload word of `w` (`masked_word`) with 0 and says
    /// it is 0 (`zero`) / not 0 (`!zero`).
    #[allow(clippy::too_many_arguments)]
    fn masked_word_says(ar: &mut Arena, l: &Lits, w: u32, off: i64, shr: u8, mask: u64, ep: u32, zero: bool) -> bool {
        let z = ar.imm(0);
        let mut found = false;
        let mut i = 0;
        while i < l.v.len() && !found {
            if let Node::SetCC(_, p, q) = ar.get(l.v[i].0) {
                let x = if q == z { p } else { q };
                if (p == z || q == z) && masked_word(ar, x, w, off, shr, mask, ep) {
                    found = if zero { says_eq(ar, l, x, z) } else { says_ne(ar, l, x, z) };
                }
            }
            i += 1;
        }
        found
    }

    /// `W_TYPE_SET` for `is_binary` (`bytes`, code 8) / `is_bitstring` (code 9), the target's
    /// `mach::type_guard::binary`: boxed, then the header subtag `h`: `REFC_BIN` is a binary;
    /// `HEAP_BIN` is a bitstring whose bit size is the word `[w + 6]`; `SUB_BIN` is a match
    /// context when bit `MATCH_CTX_FLAG_BIT` of `[w + 14]` is set (no bitstring), else a
    /// bitstring of bit size `[w + 6]`; any other subtag is no bitstring. A binary is a
    /// bitstring whose bit size is a multiple of 8 (`[w + 6] & 7 == 0`). RULES.md, R3 D5.
    fn binary_rule(ar: &mut Arena, l: &Lits, bytes: bool, w: u32, holds: bool, ep: u32) -> bool {
        use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUB_BIN, TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
        use crate::abi_names::term_layout::{MATCH_CTX_FLAG_BIT, SUB_BIN_OFFSET, SUB_BIN_SIZE};
        // `[w + 8k - 2]` is payload word `k` (literal offsets: pinned by the asserts).
        const SIZE_OFF: i64 = 6;
        const FLAG_OFF: i64 = 14;
        const _: () = assert!(SUB_BIN_SIZE as i64 * 8 - TAG_PRIMARY_BOXED as i64 == SIZE_OFF);
        const _: () = assert!(SUB_BIN_OFFSET as i64 * 8 - TAG_PRIMARY_BOXED as i64 == FLAG_OFF);
        const _: () = assert!(MATCH_CTX_FLAG_BIT == 62);
        const _: () = assert!(crate::abi_names::term_layout::HEAP_BIN_DATA - 1 == SUB_BIN_SIZE);
        let hdrs = header_operands(ar, l, w, ep);
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w, k3);
        let bx = ar.imm(TAG_PRIMARY_BOXED);
        let is_boxed = says_eq(ar, l, tag, bx);
        let not_boxed = says_ne(ar, l, tag, bx);
        let refc = hdr_says(ar, l, &hdrs, HDR_REFC_BIN, true);
        let heap = hdr_says(ar, l, &hdrs, HDR_HEAP_BIN, true);
        let sub = hdr_says(ar, l, &hdrs, HDR_SUB_BIN, true);
        let other = hdr_none_of(ar, l, &hdrs, &[HDR_REFC_BIN, HDR_HEAP_BIN, HDR_SUB_BIN]);
        let flag_clear = masked_word_says(ar, l, w, FLAG_OFF, 62, 1, ep, true);
        let flag_set = masked_word_says(ar, l, w, FLAG_OFF, 62, 1, ep, false);
        let whole = masked_word_says(ar, l, w, SIZE_OFF, 0, 7, ep, true);
        let odd = masked_word_says(ar, l, w, SIZE_OFF, 0, 7, ep, false);
        let not_bits = not_boxed || (is_boxed && (other || (sub && flag_set)));
        if holds {
            if bytes {
                is_boxed && (refc || (heap && whole) || (sub && flag_clear && whole))
            } else {
                is_boxed && (refc || heap || (sub && flag_clear))
            }
        } else if bytes {
            not_bits || (is_boxed && (heap || sub) && odd)
        } else {
            not_bits
        }
    }

    /// Word rules for decisions (`W_*`): build the rule's tgt shape from `cond`'s operands.
    /// The operands' words are expanded in the literal's epoch `ep` (the target memory the literal
    /// was taken in: the decision is about the words of that moment).
    fn word_rule(ar: &mut Arena, ps: &P, pre: &Lits, rule: u16, cond: u32, holds: bool, lit: u32, pol: bool, ep: u32, work: &mut u64) -> bool {
        let (op, a, b) = match ar.get(cond) {
            Node::Op(op, a, b) => (op, a, b),
            Node::Fails(op, a, b) => (op | 0x8000, a, b),
            _ => return false,
        };
        let wa = wexpand(ar, &ps.lits, a, ep, work);
        let wb = if b == NONE { NONE } else { wexpand(ar, &ps.lits, b, ep, work) };
        if wa == NONE || (b != NONE && wb == NONE) {
            return false;
        }
        // Every SSA value the operands read must still be read by their words: `wexpand`
        // flattens and cancels (`x - x`), and a cancelled value may be dead after a collection.
        if !value_leaves_kept(ar, a, b, wa, wb) {
            return false;
        }
        if rule == W_I64_CMP {
            // EQ_I64 / LT_I64: the compare of the two words.
            if op == OP_EQ_I64 {
                lit_says(ar, lit, pol, cond_code(Cond::Eq), wa, wb, holds)
            } else if op == OP_LT_I64 {
                lit_says(ar, lit, pol, cond_code(Cond::Lt), wa, wb, holds)
            } else {
                false
            }
        } else if rule == W_TERM_ORDER {
            term_order_rule(ar, pre, op, wa, wb, lit, pol, holds)
        } else if rule == W_TERM_CMP {
            // The comparison's runtime path, or one of its inline fast paths (two smalls: the
            // word order; an immediate operand of `=:=`: word equality): one decision, whichever
            // path the target took.
            term_cmp_rule(ar, op, wa, wb, lit, pol, holds, ep)
                || term_order_rule(ar, pre, op, wa, wb, lit, pol, holds)
                || exact_eq_imm_rule(ar, op, wa, wb, lit, pol, holds)
                || term_eq_fast_rule(ar, op, wa, wb, lit, pol, holds)
        } else if rule == W_EXACT_EQ_IMM {
            exact_eq_imm_rule(ar, op, wa, wb, lit, pol, holds)
        } else if rule == crate::certcheck_word::W_TERM_ADD && !holds {
            // `Fails(ADD_TERM / SUB_TERM, a, b)` is false: both small, no overflow.
            let is_add = op == (OP_ADD_TERM | 0x8000);
            let is_sub = op == (OP_SUB_TERM | 0x8000);
            if !(is_add || is_sub) || !is_small(ar, pre, wa) || !is_small(ar, pre, wb) {
                return false;
            }
            let fif = ar.imm(15);
            let b15 = ar.add(wb, fif, true);
            let _ = lit;
            no_ovf(ar, pre, wa, b15, is_sub)
        } else if rule == W_HDR_ARITY {
            hdr_arity_rule(ar, pre, op, wa, b, holds, lit, pol, ep)
        } else if rule == W_TYPE_SET && op >= OP_TYPE_TEST && op < OP_TYPE_TEST + 100 {
            // The premises and the decision's own literal.
            let mut all = Lits::new();
            let mut i = 0;
            while i < pre.v.len() {
                all.push(pre.v[i].0, pre.v[i].1);
                i += 1;
            }
            all.push(lit, pol);
            type_set_rule(ar, &all, op - OP_TYPE_TEST, wa, holds, ep)
        } else if rule == crate::certcheck_word::W_UNBOX && !holds {
            op == (OP_UNBOX_I64 | 0x8000) && is_small(ar, pre, wa)
        } else if rule == crate::certcheck_word::W_I64_ARITH && !holds {
            let is_add = op == (OP_ADD_I64 | 0x8000);
            let is_sub = op == (OP_SUB_I64 | 0x8000);
            (is_add || is_sub) && no_ovf(ar, pre, wa, wb, is_sub)
        } else {
            false
        }
    }

    /// Walk the src blocks of the path; returns the edge out of the last block, or its exit.
    fn src_walk(ar: &mut Arena, f: &SsaFunction, cert: &Cert, ci: usize, px: &crate::certfmt::PathExt, pc: &crate::certfmt::PathCert, ps: &mut P, work: &mut u64) -> SrcOut {
        if pc.f_blocks.len() != pc.f_arms.len() || ci >= cert.cut.cuts.len() {
            return SrcOut::Bad(CC_FORMAT);
        }
        // The src walk starts at the start cut's src block (Route A's `path_ok` checks the same;
        // the target side starts at `cuts[ci].0` by construction: `path_code` finds `ci` from
        // `g_blocks[0]`).
        let start = cert.cut.cuts[ci].1;
        if !pc.f_blocks.is_empty() && pc.f_blocks[0] != start {
            return SrcOut::Bad(CC_FORMAT);
        }
        if pc.f_blocks.is_empty() {
            // Stutter: the src stays at the start of its block, the start cut's src block.
            return match pc.end {
                PathEnd::Block(b) if b != start => SrcOut::Bad(CC_FORMAT),
                PathEnd::Block(b) => {
                    let params = block_params(ar, f, ps, b);
                    if ar.overflow {
                        SrcOut::Bad(REJECT_SIZE)
                    } else {
                        SrcOut::Edge(b, params)
                    }
                }
                _ => SrcOut::Bad(CC_END),
            };
        }
        let mut out = SrcOut::Bad(CC_END);
        let mut bi = 0;
        let mut going = true;
        while going && bi < pc.f_blocks.len() {
            let (o, more) = src_block(ar, f, px, pc, ps, bi, work);
            out = o;
            going = more;
            bi += 1;
        }
        out
    }

    /// Block `bi` of the src walk: its rows and its terminator. `true` when the walk goes on
    /// into the next block (the edge's arguments are bound to that block's parameters).
    fn src_block(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, pc: &crate::certfmt::PathCert, ps: &mut P, bi: usize, work: &mut u64) -> (SrcOut, bool) {
        let b = pc.f_blocks[bi] as usize;
        if b >= f.blocks.len() {
            return (SrcOut::Bad(CC_FORMAT), false);
        }
        let arm = pc.f_arms[bi];
        let fr = failure_row(&f.blocks[b], arm);
        let nfail = fail_rows(&f.blocks[b].instrs);
        let n = f.blocks[b].instrs.len();
        let mut k = 0;
        let mut left: Option<SrcOut> = None;
        while k < n && left.is_none() {
            let takes = fr != NONE && fr as usize == k;
            let r = src_row(ar, f, px, ps, b, k, takes, work);
            left = row_left(r);
            ps.step += 1;
            k += 1;
        }
        let res = match left {
            Some(x) => x,
            None => {
                if arm < nfail {
                    SrcOut::Bad(CC_FORMAT)
                } else {
                    let r = if fork_at(f, px, ps, b) {
                        if arm == nfail {
                            src_fork(ar, f, px, ps, b, work)
                        } else {
                            SrcOut::Bad(CC_FORMAT)
                        }
                    } else {
                        src_term(ar, f, px, ps, b, arm - nfail, work)
                    };
                    ps.step += 1;
                    r
                }
            }
        };
        match res {
            SrcOut::Edge(t, a) => {
                if bi + 1 < pc.f_blocks.len() {
                    if pc.f_blocks[bi + 1] != t || !bind_params(f, ps, t, &a) {
                        (SrcOut::Bad(CC_FORMAT), false)
                    } else {
                        (SrcOut::Edge(t, a), true)
                    }
                } else {
                    (SrcOut::Edge(t, a), false)
                }
            }
            other => (other, false),
        }
    }

    /// DERIVE source 4 (RULES.md "DERIVE" §2; P2 `FactsSound.gamma`): for each start value `u`
    /// (readable, not bound on the path) whose verified fact `vals[u]` implies a type test, that
    /// test's src node on `Val(u)` (as `instr_sym` builds it) as a true value fact:
    /// `SmallInt` → is_integer, `Atom` → is_atom, `Nil` → is_nil, `Float` → is_float,
    /// `Boolean` → is_boolean, `Tuple { n }` → is_tuple and `TestArity(n)`; `Any` gives none.
    /// Term-lane values only.
    /// Premise CHECKMACH-VALS-FROM-FACTS (RULES.md DERIVE §3): `vals` is `facts::check` of the
    /// walked program, computed in-process by the caller; not checked here.
    fn source4_facts(ar: &mut Arena, f: &SsaFunction, vals: &[crate::witness::ValFact], ps: &mut P) {
        let mut u = 0;
        while u < vals.len() && u < ps.readable.len() && u < ps.env.len() && u < f.val_types.len() {
            // Term lane only (P2): `facts` also holds for I64 / Bool / F64 values, whose type
            // tests mean something else (`is_float` of an `.f64` is false).
            if ps.readable[u] && ps.env[u] == NONE && f.val_types[u] == crate::ssa::ValType::Term {
                let v = ar.val(u as u32);
                let code = fact_test_code(vals[u]);
                if code != NO_TEST {
                    let c = ar.intern(Node::Op(OP_TYPE_TEST + code, v, NONE));
                    ps.facts.push((c, true));
                }
                let n = fact_arity(vals[u]);
                if n != NONE {
                    let i = ar.intern(Node::Int(n as i64));
                    let c = ar.intern(Node::Op(OP_TEST_ARITY, v, i));
                    ps.facts.push((c, true));
                }
            }
            u += 1;
        }
    }

    /// No type test (`fact_test_code`).
    const NO_TEST: u16 = 0xFFFF;

    /// The `type_test_code` a verified fact implies (`NO_TEST`: none).
    fn fact_test_code(x: crate::witness::ValFact) -> u16 {
        use crate::ssa::TypeTest as T;
        use crate::ssa_sym::ssa::type_test_code;
        match x {
            crate::witness::ValFact::Any => NO_TEST,
            crate::witness::ValFact::SmallInt { .. } => type_test_code(T::Integer),
            crate::witness::ValFact::Atom { .. } => type_test_code(T::Atom),
            crate::witness::ValFact::Boolean => type_test_code(T::Boolean),
            crate::witness::ValFact::Nil => type_test_code(T::Nil),
            crate::witness::ValFact::Tuple { .. } => type_test_code(T::Tuple),
            crate::witness::ValFact::Float => type_test_code(T::Float),
        }
    }

    /// The tuple arity a verified fact implies (`NONE`: none).
    fn fact_arity(x: crate::witness::ValFact) -> u32 {
        match x {
            crate::witness::ValFact::Tuple { arity } => arity,
            _ => NONE,
        }
    }

    /// Is the next decision a `Fork` at block `b`'s `Branch` (RULES.md "DERIVE" §6)?
    /// A fork arm's def or argument: at most this many nodes walked by `structural`.
    const FORK_DEF_NODES: usize = 4096;

    fn fork_at(f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &P, b: usize) -> bool {
        let branch = matches!(f.blocks[b].term, SsaTerm::Branch { .. });
        let fork = ps.next_dec < px.decisions.len() && matches!(px.decisions[ps.next_dec], Decision::Fork { .. });
        branch && fork
    }

    /// Where one arm of a fork ended.
    enum ArmOut {
        /// Entered `merge` with these block arguments.
        Merge(Vec<u32>),
        /// Derived `⊥`: no run takes this arm.
        Closed,
        Bad(u8),
    }

    /// One block's step inside an arm.
    enum ArmStep {
        Next(u32, Vec<u32>),
        Closed,
        Bad(u8),
    }

    /// The src fork (RULES.md "DERIVE" §6) at block `b`'s `Branch`: both arms are walked through
    /// pure rows to `merge` (the `c` arm's decisions first, then the `¬c` arm's), each with its
    /// assumption in source 3; at `merge` the environment is the one before the fork and source
    /// 3 is cut back to it. The arms move only `next_dec` (and `work`, the arena): `next_bar`,
    /// `next_pair`, `epoch`, `step` (arm rows are not counted) and the literals stay the fork's.
    /// An edge into `merge` with the open arm's arguments (both open: equal node by node), bound
    /// by the caller on the restored environment.
    fn src_fork(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, work: &mut u64) -> SrcOut {
        let t = &f.blocks[b].term;
        let mut uses: Vec<ValId> = Vec::new();
        term_uses(t, &mut uses);
        let ops = syms(ar, f, ps, &uses);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if has_none(&ops) {
            return SrcOut::Bad(CC_UNLISTED);
        }
        let merge = match next_dec(ps, px) {
            Some(Decision::Fork { merge }) => merge,
            _ => return SrcOut::Bad(CC_DECIDE),
        };
        let (cond, edges) = match term_sym(t, &ops) {
            TermSym::Goto { cond, edges } => (cond, edges),
            _ => return SrcOut::Bad(CC_UNDEF),
        };
        if cond == NONE || edges.len() != 2 {
            return SrcOut::Bad(CC_UNDEF);
        }
        let pre_env = ps.env.clone();
        let pre_dec = ps.decided.len();
        let pre_len = ar.nodes.len() as u32;
        let (bar0, pair0, ep0, step0, lits0) = (ps.next_bar, ps.next_pair, ps.epoch, ps.step, ps.lit_at.len());
        ps.decided.push((cond, true));
        let a0 = fork_arm(ar, f, px, ps, edges[0].0 .0, edges[0].1.clone(), merge, pre_len, &pre_env, work);
        ps.env = pre_env.clone();
        cut_decided(ps, pre_dec);
        ps.decided.push((cond, false));
        let a1 = fork_arm(ar, f, px, ps, edges[1].0 .0, edges[1].1.clone(), merge, pre_len, &pre_env, work);
        ps.env = pre_env;
        cut_decided(ps, pre_dec);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        // The arms move only `next_dec` (and `work`): the pairing cursors, the epoch, the src
        // row counter and the tgt literals are the fork's (P2 `fork_sound`; by construction,
        // checked anyway).
        let same = ps.next_bar == bar0 && ps.next_pair == pair0 && ps.epoch == ep0 && ps.step == step0 && ps.lit_at.len() == lits0;
        if !same {
            return SrcOut::Bad(CC_STRUCTURE);
        }
        match (a0, a1) {
            (ArmOut::Bad(c), _) => SrcOut::Bad(c),
            (_, ArmOut::Bad(c)) => SrcOut::Bad(c),
            (ArmOut::Closed, ArmOut::Closed) => SrcOut::Bad(CC_DECIDE),
            (ArmOut::Merge(x), ArmOut::Closed) => SrcOut::Edge(merge, x),
            (ArmOut::Closed, ArmOut::Merge(y)) => SrcOut::Edge(merge, y),
            (ArmOut::Merge(x), ArmOut::Merge(y)) => {
                if x == y {
                    SrcOut::Edge(merge, x)
                } else {
                    SrcOut::Bad(CC_STRUCTURE)
                }
            }
        }
    }

    /// `ps.decided` back to its first `n` entries.
    fn cut_decided(ps: &mut P, n: usize) {
        let mut v: Vec<(u32, bool)> = Vec::new();
        let mut i = 0;
        while i < n && i < ps.decided.len() {
            v.push(ps.decided[i]);
            i += 1;
        }
        ps.decided = v;
    }

    /// One arm, from the edge into `start` with arguments `args`, until it enters `merge`
    /// (at most one visit per block of `f`).
    #[allow(clippy::too_many_arguments)]
    fn fork_arm(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, start: u32, args: Vec<u32>, merge: u32, pre_len: u32, pre_env: &[u32], work: &mut u64) -> ArmOut {
        let mut out = ArmOut::Bad(CC_STRUCTURE);
        let mut cur = start;
        let mut cargs = args;
        let mut hops: usize = 0;
        let mut going = true;
        while going {
            if cur == merge {
                out = ArmOut::Merge(cargs.clone());
                going = false;
            } else if hops >= f.blocks.len() || (cur as usize) >= f.blocks.len() {
                out = ArmOut::Bad(CC_STRUCTURE);
                going = false;
            } else {
                hops += 1;
                if !arm_bind(ar, f, ps, pre_env, pre_len, cur, &cargs) {
                    out = ArmOut::Bad(CC_STRUCTURE);
                    going = false;
                } else {
                    match arm_block(ar, f, px, ps, cur as usize, pre_len, pre_env, work) {
                        ArmStep::Next(t, a) => {
                            cur = t;
                            cargs = a;
                        }
                        ArmStep::Closed => {
                            out = ArmOut::Closed;
                            going = false;
                        }
                        ArmStep::Bad(c) => {
                            out = ArmOut::Bad(c);
                            going = false;
                        }
                    }
                }
            }
        }
        out
    }

    /// Was `v` bound before the fork (defined on the path, or readable from the start
    /// contract)? An arm may not define it again.
    fn pre_bound(ps: &P, pre_env: &[u32], v: u32) -> bool {
        let u = v as usize;
        if u >= pre_env.len() || u >= ps.readable.len() {
            true
        } else {
            pre_env[u] != NONE || ps.readable[u]
        }
    }

    /// Is `x` a structural node over pre-fork nodes (ids below `pre_len`), constants and start
    /// values (`Val(u)`, `u` readable)? No `Fresh`, `CallRet` or machine leaf born in the arm.
    fn structural(ar: &Arena, ps: &P, x: u32, pre_len: u32, work: &mut u64) -> bool {
        let mut todo: Vec<u32> = Vec::new();
        todo.push(x);
        let mut ok = true;
        let mut i = 0;
        while ok && i < todo.len() {
            let n = todo[i];
            *work += 1;
            if todo.len() > FORK_DEF_NODES || n == NONE || !ar.has(n) {
                ok = false;
            } else if n >= pre_len {
                match ar.get(n) {
                    Node::Int(_) | Node::AtomC(_) | Node::NilC | Node::FloatC(_) | Node::LitC(_) | Node::I64C(_) | Node::BoolC(_) | Node::F64C(_) => {}
                    Node::Val(u) => {
                        ok = (u as usize) < ps.readable.len() && ps.readable[u as usize];
                    }
                    Node::Op(_, a, c) | Node::Fails(_, a, c) => {
                        if a != NONE {
                            todo.push(a);
                        }
                        if c != NONE {
                            todo.push(c);
                        }
                    }
                    _ => ok = false,
                }
            }
            i += 1;
        }
        ok
    }

    /// Bind block `t`'s parameters inside an arm: none may be bound before the fork, and each
    /// argument must be structural.
    fn arm_bind(ar: &Arena, f: &SsaFunction, ps: &mut P, pre_env: &[u32], pre_len: u32, t: u32, a: &[u32]) -> bool {
        let prm = &f.blocks[t as usize].params;
        let mut ok = prm.len() == a.len();
        let mut q = 0;
        let mut w: u64 = 0;
        while ok && q < prm.len() {
            if pre_bound(ps, pre_env, prm[q].0) || !structural(ar, ps, a[q], pre_len, &mut w) {
                ok = false;
            } else {
                ps.env[prm[q].0 as usize] = a[q];
            }
            q += 1;
        }
        ok
    }

    /// Block `b` inside an arm: its rows (pure, `Line`, a fallible row derived not failing),
    /// then its terminator (a `Jump`, or a `Branch` whose direction a derivation concludes).
    #[allow(clippy::too_many_arguments)]
    fn arm_block(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, pre_len: u32, pre_env: &[u32], work: &mut u64) -> ArmStep {
        let n = f.blocks[b].instrs.len();
        let mut k = 0;
        let mut res: Option<ArmStep> = None;
        while k < n && res.is_none() {
            res = arm_row(ar, f, px, ps, b, k, pre_len, pre_env, work);
            k += 1;
        }
        match res {
            Some(x) => x,
            None => arm_term(ar, f, px, ps, b, work),
        }
    }

    /// The decision of a condition inside an arm: a `Derive` only (no nested fork). `Some(true)`
    /// / `Some(false)`: the value it concludes; `None` with `closed`: it derives `⊥`.
    fn arm_decide(ar: &mut Arena, px: &crate::certfmt::PathExt, ps: &mut P, cond: u32, work: &mut u64) -> (Option<bool>, bool) {
        let d = match next_dec(ps, px) {
            Some(d) => d,
            None => return (None, false),
        };
        let st = match d {
            Decision::Derive { step, first, count } => derive_run(ar, ps, px, step, first, count, cond, work),
            _ => None,
        };
        match st {
            None => (None, false),
            Some(st) => {
                if st.bad {
                    (None, false)
                } else if st.bottom {
                    (None, true)
                } else if crate::certcheck_derive::concludes(&st, cond, true) {
                    (Some(true), false)
                } else if crate::certcheck_derive::concludes(&st, cond, false) {
                    (Some(false), false)
                } else {
                    (None, false)
                }
            }
        }
    }

    /// Row `k` of block `b` inside an arm (`None`: go on).
    #[allow(clippy::too_many_arguments)]
    fn arm_row(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, k: usize, pre_len: u32, pre_env: &[u32], work: &mut u64) -> Option<ArmStep> {
        let ins = &f.blocks[b].instrs[k];
        *work += 1;
        if matches!(ins, SsaInstr::Line { .. }) {
            return None;
        }
        let mut uses: Vec<ValId> = Vec::new();
        instr_uses(ins, &mut uses);
        let args = syms(ar, f, ps, &uses);
        if ar.overflow {
            return Some(ArmStep::Bad(REJECT_SIZE));
        }
        if has_none(&args) {
            return Some(ArmStep::Bad(CC_UNLISTED));
        }
        let s = instr_sym(ar, f, ins, &args);
        if ar.overflow {
            return Some(ArmStep::Bad(REJECT_SIZE));
        }
        if s.defs.len() != 1 || s.defs[0].1 == NONE {
            return Some(ArmStep::Bad(CC_STRUCTURE));
        }
        let (v, node) = (s.defs[0].0 .0, s.defs[0].1);
        let ok_kind = match s.kind {
            Kind::Pure => true,
            Kind::Fallible => s.fails != NONE,
            _ => false,
        };
        if !ok_kind {
            return Some(ArmStep::Bad(CC_STRUCTURE));
        }
        if s.kind == Kind::Fallible {
            let (val, closed) = arm_decide(ar, px, ps, s.fails, work);
            if ar.overflow {
                return Some(ArmStep::Bad(REJECT_SIZE));
            }
            if closed {
                return Some(ArmStep::Closed);
            }
            if val != Some(false) {
                return Some(ArmStep::Bad(CC_DECIDE));
            }
            ps.decided.push((s.fails, false));
        }
        let mut w: u64 = 0;
        if pre_bound(ps, pre_env, v) || !structural(ar, ps, node, pre_len, &mut w) {
            return Some(ArmStep::Bad(CC_STRUCTURE));
        }
        *work += w;
        ps.env[v as usize] = node;
        None
    }

    /// Block `b`'s terminator inside an arm.
    fn arm_term(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, work: &mut u64) -> ArmStep {
        let t = &f.blocks[b].term;
        let jump_or_branch = matches!(t, SsaTerm::Jump { .. } | SsaTerm::Branch { .. });
        if !jump_or_branch {
            return ArmStep::Bad(CC_STRUCTURE);
        }
        let mut uses: Vec<ValId> = Vec::new();
        term_uses(t, &mut uses);
        let ops = syms(ar, f, ps, &uses);
        if ar.overflow {
            return ArmStep::Bad(REJECT_SIZE);
        }
        if has_none(&ops) {
            return ArmStep::Bad(CC_UNLISTED);
        }
        let (cond, edges) = match term_sym(t, &ops) {
            TermSym::Goto { cond, edges } => (cond, edges),
            _ => return ArmStep::Bad(CC_UNDEF),
        };
        if cond == NONE {
            if edges.len() != 1 {
                return ArmStep::Bad(CC_UNDEF);
            }
            return ArmStep::Next(edges[0].0 .0, edges[0].1.clone());
        }
        if edges.len() != 2 {
            return ArmStep::Bad(CC_UNDEF);
        }
        let (val, closed) = arm_decide(ar, px, ps, cond, work);
        if ar.overflow {
            return ArmStep::Bad(REJECT_SIZE);
        }
        if closed {
            return ArmStep::Closed;
        }
        match val {
            Some(true) => {
                ps.decided.push((cond, true));
                ArmStep::Next(edges[0].0 .0, edges[0].1.clone())
            }
            Some(false) => {
                ps.decided.push((cond, false));
                ArmStep::Next(edges[1].0 .0, edges[1].1.clone())
            }
            None => ArmStep::Bad(CC_DECIDE),
        }
    }

    fn row_left(r: RowOut) -> Option<SrcOut> {
        match r {
            RowOut::Next => None,
            RowOut::Left(t, a) => Some(SrcOut::Edge(t, a)),
            RowOut::Bad(x) => Some(SrcOut::Bad(x)),
        }
    }

    fn fail_rows(instrs: &[SsaInstr]) -> u32 {
        let mut n: u32 = 0;
        let mut k = 0;
        while k < instrs.len() {
            if instr_edge(&instrs[k]).is_some() {
                n += 1;
            }
            k += 1;
        }
        n
    }

    /// Bind block `t`'s parameters to `a`; `false` on an arity mismatch.
    fn bind_params(f: &SsaFunction, ps: &mut P, t: u32, a: &[u32]) -> bool {
        let prm = &f.blocks[t as usize].params;
        if prm.len() != a.len() {
            return false;
        }
        let mut q = 0;
        while q < prm.len() {
            ps.env[prm[q].0 as usize] = a[q];
            q += 1;
        }
        true
    }

    fn block_params(ar: &mut Arena, f: &SsaFunction, ps: &P, b: u32) -> Vec<u32> {
        let prm = &f.blocks[b as usize].params;
        let mut out = Vec::new();
        let mut i = 0;
        while i < prm.len() {
            out.push(src_val(ar, f, ps, prm[i].0));
            i += 1;
        }
        out
    }

    enum RowOut {
        Next,
        Left(u32, Vec<u32>),
        Bad(u8),
    }

    /// The first row of `body` after its leading runtime checks (`RedsCheck` / `HeapCheck`):
    /// `Some(index)`, `None` when there is none (Lean `afterReductionHeader`).
    fn after_reduction_header(body: &[SsaInstr]) -> Option<usize> {
        let mut i = 0;
        let mut found = None;
        while i < body.len() && found.is_none() {
            match &body[i] {
                SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. } => i += 1,
                _ => found = Some(i),
            }
        }
        found
    }

    /// Does `body`, after its leading runtime checks, start with a `GetException` (or, when
    /// `catch`, also a `CatchValue`) primitive with no failure edge?
    fn lands_on(body: &[SsaInstr], catch: bool) -> bool {
        match after_reduction_header(body) {
            Some(i) => match &body[i] {
                SsaInstr::Prim { op: crate::ssa::PrimOp::GetException, fail: None, .. } => true,
                SsaInstr::Prim { op: crate::ssa::PrimOp::CatchValue, fail: None, .. } => catch,
                _ => false,
            },
            None => false,
        }
    }

    /// Does row `ins` have a failure edge into an exception handler landing (`handler_at`)? A
    /// helper of its own, so that `src_row`'s continuation is not split on the edge's `Option`.
    fn edge_into_handler(f: &SsaFunction, ins: &SsaInstr) -> bool {
        match instr_edge(ins) {
            Some(e) => handler_at(f, e.0 as usize),
            None => false,
        }
    }

    /// Is block `edge` of `f` an exception handler landing (Lean `handlerAt f edge` is `some _`,
    /// `Opt/Extracted/CoreToFullSsaExt.lean`): after its leading runtime checks it starts with
    /// `CatchValue` / `GetException`, or it has no other row and jumps to a block that starts
    /// (after its runtime checks) with `GetException`. Out of range: no.
    pub fn handler_at(f: &SsaFunction, edge: usize) -> bool {
        if edge >= f.blocks.len() {
            return false;
        }
        let row = &f.blocks[edge];
        match after_reduction_header(&row.instrs) {
            Some(_) => lands_on(&row.instrs, true),
            None => match &row.term {
                SsaTerm::Jump { target, .. } => {
                    let d = target.0 as usize;
                    d < f.blocks.len() && lands_on(&f.blocks[d].instrs, false)
                }
                _ => false,
            },
        }
    }

    fn src_row(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, k: usize, takes: bool, work: &mut u64) -> RowOut {
        let ins = &f.blocks[b].instrs[k];
        let mut uses: Vec<ValId> = Vec::new();
        instr_uses(ins, &mut uses);
        let args = syms(ar, f, ps, &uses);
        // After every call that interns: an overflowed arena (`MAX_NODES`) means nothing from
        // here on (fail closed at the row, not only after the whole walk).
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        if has_none(&args) {
            return RowOut::Bad(CC_UNLISTED);
        }
        if let SsaInstr::CallBif { mod_atom, fun_atom, args: bargs, .. } = ins {
            // Only a BIF-first name is a BIF barrier (`bif_first`); any other import is a call
            // into a module, not related here.
            if !has_key(&ps.bifs, (*mod_atom, *fun_atom, bargs.len())) {
                return RowOut::Bad(CC_UNDEF);
            }
        }
        // A failure edge into an exception handler raises there (the lift's `caughtPrimitive`),
        // it does not jump to a failure block: not related on this side, as `tgt_cover` refuses
        // a target barrier with a handler (`CC_COVER`).
        if edge_into_handler(f, ins) {
            return RowOut::Bad(CC_UNDEF);
        }
        let s = instr_sym(ar, f, ins, &args);
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        match s.kind {
            Kind::Marker => {
                if takes {
                    RowOut::Bad(CC_FORMAT)
                } else {
                    RowOut::Next
                }
            }
            Kind::Pure => {
                if takes || s.defs.len() != 1 || s.defs[0].1 == NONE {
                    return RowOut::Bad(CC_UNDEF);
                }
                ps.env[s.defs[0].0 .0 as usize] = s.defs[0].1;
                RowOut::Next
            }
            Kind::Fallible => {
                if s.defs.len() != 1 || s.fails == NONE {
                    return RowOut::Bad(CC_UNDEF);
                }
                let d = match next_dec(ps, px) {
                    Some(d) => d,
                    None => return RowOut::Bad(CC_DECIDE),
                };
                let justified = justifies(ar, ps, px, d, s.fails, takes, work);
                if ar.overflow {
                    return RowOut::Bad(REJECT_SIZE);
                }
                if !justified {
                    return RowOut::Bad(CC_DECIDE);
                }
                ps.decided.push((s.fails, takes));
                if takes {
                    match s.exit {
                        Some(t) => RowOut::Left(t.0, Vec::new()),
                        None => RowOut::Bad(CC_END),
                    }
                } else {
                    ps.env[s.defs[0].0 .0 as usize] = s.defs[0].1;
                    RowOut::Next
                }
            }
            Kind::Unsupported => RowOut::Bad(CC_UNDEF),
            _ => {
                // An effect: the next tgt barrier, by the certificate's pair.
                if takes {
                    // Exception edges are not related on this side yet (uncovered).
                    return RowOut::Bad(CC_END);
                }
                let key = match barrier_key(ins) {
                    Some(x) => x,
                    None => return RowOut::Bad(CC_UNDEF),
                };
                let paired = pair_barrier(ar, f, px, ps, &key, work);
                if ar.overflow {
                    return RowOut::Bad(REJECT_SIZE);
                }
                let res = match paired {
                    Some(r) => r,
                    None => return RowOut::Bad(CC_SYNC),
                };
                // Results: the src row's defs take the barrier's shared result nodes.
                if s.defs.len() != res.len() {
                    return RowOut::Bad(CC_SYNC);
                }
                if let SsaInstr::Send { dst, msg, .. } = ins {
                    // `pid ! msg` is `msg`: the def takes the message's own value, not the
                    // runtime's result word (no runtime fact is needed for it).
                    let v = src_val(ar, f, ps, msg.0);
                    if ar.overflow {
                        return RowOut::Bad(REJECT_SIZE);
                    }
                    if v == NONE {
                        return RowOut::Bad(CC_UNLISTED);
                    }
                    ps.env[dst.0 as usize] = v;
                    return RowOut::Next;
                }
                let mut d = 0;
                while d < s.defs.len() {
                    ps.env[s.defs[d].0 .0 as usize] = res[d];
                    d += 1;
                }
                RowOut::Next
            }
        }
    }

    /// The src barrier `key` at the current src step is the next tgt barrier, by the
    /// certificate's next pair: same step pair, op, `imm`, arity, and each operand expands to the
    /// barrier's argument word (`bar_args_ok`). On a match the pair is consumed and the barrier's
    /// shared result nodes are returned; `None` otherwise.
    fn pair_barrier(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, key: &(u32, Vec<u64>, Vec<ValId>), work: &mut u64) -> Option<Vec<u32>> {
        if ps.next_pair >= px.pairs.len() || ps.next_bar >= ps.bars.len() {
            return None;
        }
        let (ts, ss) = px.pairs[ps.next_pair];
        let bar = &ps.bars[ps.next_bar];
        if ts != bar.step || ss != ps.step || bar.op != key.0 || bar.imm != key.1 || bar.args.len() != key.2.len() {
            return None;
        }
        if !bar_args_ok(ar, f, ps, &key.2, work) {
            return None;
        }
        let res = ps.bars[ps.next_bar].results.clone();
        ps.next_bar += 1;
        ps.next_pair += 1;
        Some(res)
    }

    /// Each operand of the src barrier row expands to the paired tgt barrier's argument word, in
    /// the epoch the tgt barrier ran in (BARRIER-ARGS-AT-EPOCH: the walk ends in a later epoch
    /// when a barrier or collection follows this one).
    fn bar_args_ok(ar: &mut Arena, f: &SsaFunction, ps: &P, vs: &[ValId], work: &mut u64) -> bool {
        let epoch = ps.bars[ps.next_bar].epoch;
        let mut ok = true;
        let mut i = 0;
        while i < vs.len() && ok {
            let w = arg_word(ar, f, ps, vs[i].0, epoch, work);
            ok = w != NONE && w == ps.bars[ps.next_bar].args[i];
            i += 1;
        }
        ok
    }

    fn arg_word(ar: &mut Arena, f: &SsaFunction, ps: &P, u: u32, epoch: u32, work: &mut u64) -> u32 {
        let v = src_val(ar, f, ps, u);
        if v == NONE {
            NONE
        } else {
            vword_at(ar, ps, v, epoch, work)
        }
    }

    fn src_term(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, arm: u32, work: &mut u64) -> SrcOut {
        let t = &f.blocks[b].term;
        let mut uses: Vec<ValId> = Vec::new();
        term_uses(t, &mut uses);
        let ops = syms(ar, f, ps, &uses);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if has_none(&ops) {
            return SrcOut::Bad(CC_UNLISTED);
        }
        if let SsaTerm::Switch { val, kind, cases, default, default_args } = t {
            return src_switch(ar, f, px, ps, *val, *kind, cases, *default, default_args, arm, work);
        }
        if let SsaTerm::TailCallBif { mod_atom, fun_atom, args } = t {
            // A tail call to a BIF-first name: one BIF barrier `(B_CALL_BIF, [m, f], args)`,
            // paired like a `CallBif` row, then a return of its result. Any other name is a call
            // into another module, not related here (fail-closed).
            if arm != 0 {
                return SrcOut::Bad(CC_FORMAT);
            }
            if !has_key(&ps.bifs, (*mod_atom, *fun_atom, args.len())) {
                return SrcOut::Bad(CC_UNDEF);
            }
            let mut imm = Vec::new();
            imm.push(*mod_atom as u64);
            imm.push(*fun_atom as u64);
            let key = (B_CALL_BIF, imm, args.clone());
            let paired = pair_barrier(ar, f, px, ps, &key, work);
            if ar.overflow {
                return SrcOut::Bad(REJECT_SIZE);
            }
            return match paired {
                Some(res) => {
                    if res.len() == 1 {
                        let mut vs = Vec::new();
                        vs.push(res[0]);
                        SrcOut::Exit(TermSym::Return(vs))
                    } else {
                        SrcOut::Bad(CC_SYNC)
                    }
                }
                None => SrcOut::Bad(CC_SYNC),
            };
        }
        let ts = term_sym(t, &ops);
        match &ts {
            TermSym::Goto { cond, edges } => {
                if (arm as usize) >= edges.len() {
                    return SrcOut::Bad(CC_FORMAT);
                }
                if *cond != NONE {
                    // Branch: edge 0 iff `cond`.
                    if edges.len() != 2 {
                        return SrcOut::Bad(CC_UNDEF);
                    }
                    let d = match next_dec(ps, px) {
                        Some(d) => d,
                        None => return SrcOut::Bad(CC_DECIDE),
                    };
                    let justified = justifies(ar, ps, px, d, *cond, arm == 0, work);
                    if ar.overflow {
                        return SrcOut::Bad(REJECT_SIZE);
                    }
                    if !justified {
                        return SrcOut::Bad(CC_DECIDE);
                    }
                    ps.decided.push((*cond, arm == 0));
                }
                let (tb, a) = &edges[arm as usize];
                SrcOut::Edge(tb.0, a.clone())
            }
            TermSym::Return(_) | TermSym::TailCall(_, _) => {
                if arm != 0 {
                    SrcOut::Bad(CC_FORMAT)
                } else {
                    SrcOut::Exit(ts)
                }
            }
            _ => match t {
                SsaTerm::Unreachable => SrcOut::Exit(TermSym::Unreachable),
                // `Raise { class, reason }` (operand: the reason): the exception leaves the
                // function; the target raises the same class with the same reason word.
                SsaTerm::Raise { class, .. } => {
                    if arm != 0 || ops.len() != 1 {
                        SrcOut::Bad(CC_FORMAT)
                    } else {
                        SrcOut::Raise(*class, ops[0])
                    }
                }
                _ => SrcOut::Bad(CC_UNDEF),
            },
        }
    }

    /// `Switch { kind: Exact }` on atom / small keys, read as a decision tree: arm `k < n` is
    /// taken iff `val =:= key_k` and `val =/= key_j` for every `j < k`; the default (arm `n`)
    /// iff `val =/= key_j` for every key. Each key compared consumes one decision, justified as
    /// a `Branch` condition (`justifies`: `W_EXACT_EQ_IMM` on the key's immediate word). Any
    /// other switch kind stays unrelated (fail-closed).
    /// The constant node of a switch key (a helper outside the key loop: Aeneas does not expand
    /// a match on an enum place inside a loop body).
    fn switch_key_node(ar: &mut Arena, key: crate::ssa::SwitchKey) -> u32 {
        match key {
            crate::ssa::SwitchKey::Atom(x) => ar.intern(Node::AtomC(x)),
            crate::ssa::SwitchKey::Small(x) => ar.intern(Node::Int(x)),
        }
    }

    fn src_switch(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, val: ValId, kind: crate::ssa::SwitchKind, cases: &[crate::ssa::SwitchCase], default: crate::ssa::BlockId, default_args: &[ValId], arm: u32, work: &mut u64) -> SrcOut {
        if kind != crate::ssa::SwitchKind::Exact {
            return SrcOut::Bad(CC_UNDEF);
        }
        // The selected value is a `Term`: each case's `Op(OP_CMP, v, key)` is `opSig 200`,
        // both operands `Term` (rule 9 `TypedOps`); the key nodes (`Int` / `AtomC`) are.
        let vi = val.0 as usize;
        if vi >= f.val_types.len() || f.val_types[vi] != crate::ssa::ValType::Term {
            return SrcOut::Bad(CC_UNDEF);
        }
        let n = cases.len();
        let a = arm as usize;
        if a > n {
            return SrcOut::Bad(CC_FORMAT);
        }
        let v = src_val(ar, f, ps, val.0);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if v == NONE {
            return SrcOut::Bad(CC_UNLISTED);
        }
        // Keys `0..=a` (the taken one last, `holds`), or all `n` keys for the default.
        let last = if a < n { a + 1 } else { n };
        // No early return inside the loop (Aeneas): a failed decision stops the walk through `ok`.
        let mut j = 0;
        let mut ok = true;
        while ok && j < last {
            let k = switch_key_node(ar, cases[j].key);
            // `val =:= key` (`Cmp(EqExact)`, `OP_CMP + 0`, as `instr_sym` builds it).
            let cond = ar.intern(Node::Op(OP_CMP, v, k));
            match next_dec(ps, px) {
                Some(d) => {
                    if justifies(ar, ps, px, d, cond, j == a, work) {
                        ps.decided.push((cond, j == a));
                    } else {
                        ok = false;
                    }
                }
                None => ok = false,
            }
            if ar.overflow {
                ok = false;
            }
            j += 1;
        }
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if !ok {
            return SrcOut::Bad(CC_DECIDE);
        }
        let (tb, targs): (crate::ssa::BlockId, &[ValId]) = if a < n { (cases[a].target, &cases[a].args) } else { (default, default_args) };
        let edge_args = syms(ar, f, ps, targs);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        // The edge's arguments are re-resolved here: none may be unlisted (`bind_params` writes
        // them into the target's parameters, `envDenote_edge` needs each one bound).
        if has_none(&edge_args) {
            return SrcOut::Bad(CC_UNLISTED);
        }
        SrcOut::Edge(tb.0, edge_args)
    }

    /// The word of value node `v` on this path: `wexpand`, or for a fresh tuple / cons the
    /// boxed / list pointer of its allocation (`alloc_word`, `W_ALLOC`).
    fn vword(ar: &mut Arena, ps: &P, v: u32, work: &mut u64) -> u32 {
        vword_at(ar, ps, v, ps.epoch, work)
    }

    /// `vword` in epoch `epoch` of this path: `wexpand` at that epoch; `W_ALLOC` only in the
    /// path's last epoch (it reads that epoch's writes, `ps.mem`).
    fn vword_at(ar: &mut Arena, ps: &P, v: u32, epoch: u32, work: &mut u64) -> u32 {
        let w = wexpand(ar, &ps.lits, v, epoch, work);
        if w != NONE {
            w
        } else if epoch == ps.epoch {
            alloc_word(ar, ps, v, 0, work)
        } else {
            NONE
        }
    }

    /// **`W_ALLOC`**: the word of a fresh `MakeTuple(vs)` (`Op(OP_MAKE_TUPLE, list, Int(n))`) or
    /// `MakeCons(h, t)` value, read off the target's writes of the last epoch (`ps.mem`). There
    /// must be a base `h` such that, at `h`, the epoch wrote (8 bytes each, exactly once, no
    /// other write of the epoch at those bytes or after them overlapping the object):
    /// - tuple: the header `make_header(HDR_TUPLE, n)` at `h` and field `i`'s word at
    ///   `h + 8(i+1)`; the word is `h + TAG_PRIMARY_BOXED`;
    /// - cons: the head's word at `h`, the tail's at `h + 8`; the word is `h + TAG_PRIMARY_LIST`;
    ///
    /// and the object lies in the region this epoch pushed the heap top over: the heap-top
    /// register held `top0` when the epoch began and holds `top_final` at the end of the walk,
    /// on the same base as `h`, with `top0 <= h` and `h + size <= top_final` (so `h` is fresh
    /// heap, not some other live object). That `[top0, top_final)` is below the heap limit is
    /// the target's own heap check (the `Gc` barrier before the allocation; the Lean side's
    /// guard on the write), not checked here. Field words are `vword`s (nested allocations, up
    /// to depth 8). `NONE` when no such allocation is there (fail-closed).
    fn alloc_word(ar: &mut Arena, ps: &P, v: u32, depth: u32, work: &mut u64) -> u32 {
        use crate::abi::{make_header, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_LIST};
        if depth > 8 || ps.heap == NONE || ps.heap0 == NONE {
            return NONE;
        }
        // The object's words at offsets 0, 8, ..., and its pointer tag.
        let mut want: Vec<u32> = Vec::new();
        let tag: u64 = match ar.get(v) {
            Node::Op(op, l, n) if op == crate::ssa_sym::ssa::OP_MAKE_TUPLE => {
                let arity = match ar.get(n) {
                    Node::Int(k) if k >= 0 && (k as u64) < (1u64 << 32) => k as u64,
                    _ => return NONE,
                };
                let mut items: Vec<u32> = Vec::new();
                if !crate::ssa_sym::ssa::list_items(ar, l, &mut items) || items.len() as u64 != arity {
                    return NONE;
                }
                if items.len() > MAX_ALLOC_FIELDS {
                    return NONE;
                }
                want.push(ar.imm(make_header(HDR_TUPLE, arity)));
                match field_words(ar, ps, &items, 0, depth, work, want) {
                    Some(ws) => want = ws,
                    None => return NONE,
                }
                TAG_PRIMARY_BOXED
            }
            Node::Op(op, hd, tl) if op == crate::ssa_sym::ssa::OP_MAKE_CONS => {
                let a = field_word(ar, ps, hd, depth, work);
                let b = field_word(ar, ps, tl, depth, work);
                if a == NONE || b == NONE {
                    return NONE;
                }
                want.push(a);
                want.push(b);
                TAG_PRIMARY_LIST
            }
            _ => return NONE,
        };
        let size = 8 * want.len() as i64;
        // Candidate bases: the base of each 8-byte write at offset 0 of the epoch whose value is
        // the object's first word.
        let mut found = NONE;
        let mut c = 0;
        while c < ps.mem.len() && found == NONE {
            *work += 1;
            let (a, w, val) = ps.mem[c];
            let (h, off) = base_off(ar, a);
            // `a` = `h + off` is the object's start (its first word).
            if w == 8 && val == want[0] {
                // The object `[a, a + size)` lies in the region this epoch pushed the heap top
                // over: `top0 <= a` and `a + size <= top_final`, on one base.
                let (tb, t0) = base_off(ar, ps.heap0);
                let (fb, tf) = base_off(ar, ps.heap);
                let rel = off.wrapping_sub(t0);
                if h == tb && fb == tb && rel >= 0 && rel.saturating_add(size) <= tf.wrapping_sub(t0) && alloc_at(ar, ps, h, off, &want) {
                    found = a;
                }
            }
            c += 1;
        }
        if found == NONE {
            NONE
        } else {
            let t = ar.imm(tag);
            ar.add(found, t, false)
        }
    }

    /// Bound on the fields of one allocated tuple `alloc_word` relates (more: `NONE`, fail
    /// closed). It bounds `field_words`'s recursion, which is a recursion rather than a loop so
    /// that the extracted `alloc_word` / `field_word` / `field_words` group is plainly mutually
    /// recursive (a loop around a recursive call is not monotone for Lean's `partial_fixpoint`).
    const MAX_ALLOC_FIELDS: usize = 256;

    /// `want` with the `field_word`s of `items[i..]` appended; `None` when one is `NONE`.
    fn field_words(ar: &mut Arena, ps: &P, items: &[u32], i: usize, depth: u32, work: &mut u64, want: Vec<u32>) -> Option<Vec<u32>> {
        if i >= items.len() {
            Some(want)
        } else {
            let w = field_word(ar, ps, items[i], depth, work);
            if w == NONE {
                None
            } else {
                let mut want = want;
                want.push(w);
                field_words(ar, ps, items, i + 1, depth, work, want)
            }
        }
    }

    /// `vword` of a field, one allocation level deeper.
    fn field_word(ar: &mut Arena, ps: &P, x: u32, depth: u32, work: &mut u64) -> u32 {
        let w = wexpand(ar, &ps.lits, x, ps.epoch, work);
        if w != NONE {
            w
        } else {
            alloc_word(ar, ps, x, depth + 1, work)
        }
    }

    /// `!seen && val == want` (loop-free, so the extraction types it as a `Bool`).
    fn unseen_word(seen: bool, val: u32, want: u32) -> bool {
        if seen {
            false
        } else {
            val == want
        }
    }

    /// Base `h` holds exactly `want` (word `k` at `h + 8k`): every epoch write on base `h`
    /// overlapping `[h, h + 8 len)` is an aligned 8-byte write of one word, each word is written
    /// exactly once with its value, and every write on another base after the first of them is
    /// provably outside the object (`disjoint`).
    fn alloc_at(ar: &mut Arena, ps: &P, h: u32, o: i64, want: &[u32]) -> bool {
        let n = want.len();
        let size = 8 * n as i64;
        // Offsets below are relative to the object's start `h + o`.
        // The epoch's writes into `[h, h + size)` on base `h`, and the earliest of them.
        let mut first = ps.mem.len();
        let mut i = 0;
        while i < ps.mem.len() {
            let (a, w, _) = ps.mem[i];
            let (b, off0) = base_off(ar, a);
            let off = off0.wrapping_sub(o);
            if b == h && off.saturating_add(w as i64) > 0 && off < size && i < first {
                first = i;
            }
            i += 1;
        }
        let mut seen: Vec<bool> = Vec::new();
        seen.resize(n, false);
        let mut ok = first < ps.mem.len();
        let mut i = 0;
        while i < ps.mem.len() && ok {
            let (a, w, val) = ps.mem[i];
            let (b, off0) = base_off(ar, a);
            let off = off0.wrapping_sub(o);
            if b == h {
                if off.saturating_add(w as i64) > 0 && off < size {
                    // Inside the object: exactly one whole word, written once, the right value.
                    if w != 8 || off % 8 != 0 || off < 0 {
                        ok = false;
                    } else {
                        let k = (off / 8) as usize;
                        ok = unseen_word(seen[k], val, want[k]);
                        seen[k] = true;
                    }
                }
            } else if i > first {
                // A write elsewhere once the object is being written must be provably outside it.
                let mut k = 0;
                while k < n && ok {
                    let kk = ar.imm((o as u64).wrapping_add(8 * k as u64));
                    let wa = ar.add(h, kk, false);
                    ok = disjoint(ar, a, w, wa, 8);
                    k += 1;
                }
            }
            i += 1;
        }
        let mut k = 0;
        while k < n && ok {
            ok = seen[k];
            k += 1;
        }
        ok
    }

    fn words_equal(ar: &mut Arena, ps: &P, vals: &[u32], words: &[u32], work: &mut u64) -> bool {
        let mut ok = vals.len() == words.len();
        let mut i = 0;
        while ok && i < vals.len() {
            let w = vword(ar, ps, vals[i], work);
            ok = w != NONE && w == words[i];
            i += 1;
        }
        ok
    }

    /// A source `Raise { class, reason }` against the target's end: a `Raise` whose class node
    /// is the immediate `class` (the runtime call's class argument, `RtArg::Imm`) and whose reason
    /// is the reason's word.
    fn raise_ok(ar: &mut Arena, ps: &P, class: u64, reason: u32, tgt: &SegEnd, work: &mut u64) -> u8 {
        let ok = match tgt {
            SegEnd::Raise { class: c, reason: r } => {
                let k = ar.imm(class);
                *c == k && words_equal(ar, ps, &[reason], &[*r], work)
            }
            _ => false,
        };
        if ok {
            VALID
        } else {
            CC_END
        }
    }

    fn exit_ok(ar: &mut Arena, ps: &P, src: &TermSym, tgt: &SegEnd, work: &mut u64) -> u8 {
        let ok = match (src, tgt) {
            (TermSym::Return(vs), SegEnd::Return { vals }) => words_equal(ar, ps, vs, vals, work),
            (TermSym::TailCall(callee, vs), SegEnd::TailCall { callee: Callee::Direct(c), args, .. }) => {
                *callee == *c && words_equal(ar, ps, vs, args, work)
            }
            (TermSym::Unreachable, SegEnd::Unreachable) => true,
            _ => false,
        };
        if ok {
            VALID
        } else {
            CC_END
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::certfmt::{MachCarry, PathCert, PathExt};
        use crate::opt_verify::cut::{CutCert, CutInv};
        use crate::opt_verify::seg::SymStep;
        use crate::ssa::{BlockId, CallConv, FuncId, SsaBlock, ValType};

        fn func(blocks: Vec<SsaBlock>, val_types: Vec<ValType>) -> SsaFunction {
            SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: blocks[0].params.len() as u16,
                conv: CallConv::Boxed,
                param_types: Vec::new(),
                ret_types: alloc::vec![ValType::Term],
                blocks,
                val_types,
            }
        }

        fn contract(locs: Vec<(MachLoc, LocMeaning)>) -> ContractExt {
            ContractExt {
                copies: Vec::new(),
                claims: Vec::new(),
                pending: Vec::new(),
                avail: Vec::new(),
                live: Vec::new(),
                mach: MachCarry { frame_live: false, flags: None, reds_owed: false, must_yield: false },
                mach_locs: locs,
            }
        }

        fn px(decisions: Vec<Decision>) -> PathExt {
            PathExt { pairs: Vec::new(), decisions, tgt_decisions: Vec::new(), infeasible_fact: NONE, word_premises: Vec::new(), derive_steps: Vec::new() }
        }

        fn st(kind: StepKind, writes: Vec<Write>, next: u32) -> SymStep {
            SymStep { kind, writes, fails: NONE, exit: NONE, next }
        }

        fn val(u: u32) -> LocMeaning {
            LocMeaning::Val { lane: crate::certfmt::LANE_I64, e: ValExpr::Val(u) }
        }

        /// `start_term` (LV): only a term value a start location binds is a start term (once);
        /// an unbound term value, a non-term value and an entry word are not.
        #[test]
        fn start_terms_are_the_bound_term_values() {
            let blk = SsaBlock { id: BlockId(0), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let f = func(alloc::vec![blk], alloc::vec![ValType::Term, ValType::Term, ValType::I64]);
            let mut ar = Arena::new();
            let mut st = MState::new();
            start_term(&mut ar, &f, &val(1), &mut st);
            start_term(&mut ar, &f, &val(1), &mut st);
            start_term(&mut ar, &f, &val(2), &mut st);
            start_term(&mut ar, &f, &val(9), &mut st);
            start_term(&mut ar, &f, &LocMeaning::EntryWord { reg: 3 }, &mut st);
            let v1 = ar.val(1);
            assert_eq!(st.terms, alloc::vec![v1]);
            assert!(!contains(&st.terms, ar.val(0)));
        }

        /// `has_none`: a src row with an operand that has no symbol (`NONE`) is refused at the row
        /// (`CC_UNLISTED`), a barrier's operands and an edge's arguments likewise.
        #[test]
        fn has_none_finds_a_missing_symbol() {
            assert!(!has_none(&[]));
            assert!(!has_none(&[1, 2, 3]));
            assert!(has_none(&[NONE]));
            assert!(has_none(&[1, NONE, 3]));
            assert!(has_none(&[1, 2, NONE]));
        }

        /// `src_row_at`: src step `ss` numbers the path's rows block by block, each block's
        /// terminator one step after its rows; a step past the first block is a row of a later
        /// block (the row whose results a paired barrier binds).
        #[test]
        fn src_row_at_counts_across_blocks() {
            let blk = |id: u32, n: u32, term: SsaTerm| SsaBlock { id: BlockId(id), params: Vec::new(), instrs: (0..n).map(|_| SsaInstr::RedsCheck { cost: 1 }).collect(), term };
            let jmp = |t: u32| SsaTerm::Jump { target: BlockId(t), args: Vec::new() };
            let f = func(alloc::vec![blk(0, 3, jmp(2)), blk(1, 5, jmp(2)), blk(2, 2, SsaTerm::Return(alloc::vec![ValId(0)]))], alloc::vec![ValType::Term]);
            let pc = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0, 2], f_arms: alloc::vec![0, 0], end: PathEnd::Exit };
            // Block 0: steps 0..3 rows, 3 its terminator; block 2: steps 4, 5 rows, 6 its terminator.
            assert_eq!(src_row_at(&f, &pc, 0), Some((0, 0)));
            assert_eq!(src_row_at(&f, &pc, 2), Some((0, 2)));
            assert_eq!(src_row_at(&f, &pc, 3), None);
            assert_eq!(src_row_at(&f, &pc, 4), Some((2, 0)));
            assert_eq!(src_row_at(&f, &pc, 5), Some((2, 1)));
            assert_eq!(src_row_at(&f, &pc, 6), None);
            let bad = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0, 9], f_arms: alloc::vec![0, 0], end: PathEnd::Exit };
            assert_eq!(src_row_at(&f, &bad, 5), None);
        }

        /// `handler_at` is Lean `handlerAt`: a landing row (after runtime checks) or an empty
        /// trampoline into a `GetException` landing; an ordinary failure block is not.
        #[test]
        fn handler_at_finds_landings() {
            let prim = |op: crate::ssa::PrimOp, n: u32| SsaInstr::Prim { dsts: (0..n).map(ValId).collect(), op, args: Vec::new(), fail: None };
            let blk = |id: u32, instrs: Vec<SsaInstr>, term: SsaTerm| SsaBlock { id: BlockId(id), params: Vec::new(), instrs, term };
            let ret = || SsaTerm::Return(alloc::vec![ValId(0)]);
            let f = func(
                alloc::vec![
                    blk(0, Vec::new(), ret()),
                    // try landing behind a heap check
                    blk(1, alloc::vec![SsaInstr::HeapCheck { words: 4 }, prim(crate::ssa::PrimOp::GetException, 3)], ret()),
                    // catch landing
                    blk(2, alloc::vec![prim(crate::ssa::PrimOp::CatchValue, 1)], ret()),
                    // trampoline into the try landing
                    blk(3, alloc::vec![SsaInstr::RedsCheck { cost: 1 }], SsaTerm::Jump { target: BlockId(1), args: Vec::new() }),
                    // trampoline into the catch landing: not a try handler
                    blk(4, Vec::new(), SsaTerm::Jump { target: BlockId(2), args: Vec::new() }),
                    // ordinary failure block
                    blk(5, alloc::vec![prim(crate::ssa::PrimOp::BuildStacktrace, 1)], ret()),
                ],
                alloc::vec![ValType::Term; 3],
            );
            let got: Vec<bool> = (0..7).map(|b| handler_at(&f, b)).collect();
            assert_eq!(got, alloc::vec![false, true, true, true, false, false, false]);
            // A row's failure edge into a landing is refused by `src_row` (`edge_into_handler`);
            // an edge into an ordinary failure block, or no edge, is not such a row.
            let failing = |to: Option<u32>| SsaInstr::Prim { dsts: alloc::vec![ValId(0)], op: crate::ssa::PrimOp::BuildStacktrace, args: Vec::new(), fail: to.map(BlockId) };
            assert!(edge_into_handler(&f, &failing(Some(1))));
            assert!(edge_into_handler(&f, &failing(Some(3))));
            assert!(!edge_into_handler(&f, &failing(Some(5))));
            assert!(!edge_into_handler(&f, &failing(None)));
        }

        /// `max(a, b)` on `I64`: block 0 compares and branches; blocks 1 / 2 return a / b.
        /// No verified facts (`Any` for every value): DERIVE source 4 empty.
        fn any_facts(f: &SsaFunction) -> Vec<crate::witness::ValFact> {
            alloc::vec![crate::witness::ValFact::Any; f.val_types.len()]
        }

        fn max_fn() -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::CmpLt { dst: ValId(2), lhs: ValId(0), rhs: ValId(1) }],
                term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(1)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            func(alloc::vec![b0, b1, b2], alloc::vec![ValType::I64, ValType::I64, ValType::Bool])
        }

        /// `cmp r0, r1; jl L1; ret r0; L1: ret r1` as one segment.
        fn max_seg(ar: &mut Arena, swap_returns: bool) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let r1 = ar.intern(in_reg(1));
            let cmp = ar.intern(Node::Sub(r0, r1));
            let fl = ar.intern(in_flags());
            let cond = ar.intern(Node::SetCC(cond_code(Cond::Lt), fl, fl));
            let (x, y) = if swap_returns { (r0, r1) } else { (r1, r0) };
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                    st(StepKind::Branch { cond, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![x] }), (3, SegEnd::Return { vals: alloc::vec![y] })],
            }
        }

        fn max_cert(rule: u16) -> Cert {
            let d = Decision::FromTgtWord { step: 1, rule, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            }
        }

        fn abi() -> Abi {
            Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 }
        }

        /// `f(a, b)` on `I64`: block 0 branches on `a < b`; arms 1 / 2 jump to block 3 (`arms`
        /// gives each arm's rows and jump arguments, block 3's parameters `params`), which
        /// returns `ret`. The target returns `r0` with no compare at all.
        fn fork_fn(arm1: Vec<SsaInstr>, args1: Vec<ValId>, arm2: Vec<SsaInstr>, args2: Vec<ValId>, params: Vec<ValId>, ret: ValId, nvals: usize) -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::CmpLt { dst: ValId(2), lhs: ValId(0), rhs: ValId(1) }],
                term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: arm1, term: SsaTerm::Jump { target: BlockId(3), args: args1 } };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: arm2, term: SsaTerm::Jump { target: BlockId(3), args: args2 } };
            let b3 = SsaBlock { id: BlockId(3), params, instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ret]) };
            let mut ty = alloc::vec![ValType::I64, ValType::I64, ValType::Bool];
            while ty.len() < nvals {
                ty.push(ValType::Bool);
            }
            func(alloc::vec![b0, b1, b2, b3], ty)
        }

        fn fork_seg(ar: &mut Arena) -> Segment {
            let r0 = ar.intern(in_reg(0));
            Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] }
        }

        fn fork_cert(d: Decision) -> Cert {
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0, 3], f_arms: alloc::vec![0, 0], end: PathEnd::Exit }],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            }
        }

        fn fork_check(f: &SsaFunction, d: Decision) -> u8 {
            let mut ar = Arena::new();
            let seg = fork_seg(&mut ar);
            check_mach(&mut ar, f, &any_facts(f), &[seg], &fork_cert(d), &abi())
        }

        /// DERIVE source 4: a verified fact (`vals`, in-process) decides a type test of a start
        /// value the target never tests; `Any`, or a non-Term value, gives no fact.
        #[test]
        fn source4_fact_decides_a_type_test() {
            let tt = |test| SsaInstr::Prim { dsts: alloc::vec![ValId(2)], op: crate::ssa::PrimOp::TypeTest(test), args: alloc::vec![ValId(0)], fail: None };
            let mk = |lane: ValType| {
                let b0 = SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0), ValId(1)],
                    instrs: alloc::vec![tt(crate::ssa::TypeTest::Tuple)],
                    term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
                };
                let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
                let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
                func(alloc::vec![b0, b1, b2], alloc::vec![lane, ValType::Term, ValType::Bool])
            };
            // The target branches on something unrelated (its literal only anchors the epoch).
            let seg = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let cmp = ar.intern(Node::Sub(r1, r1));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                        st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let cert = Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![0], f_blocks: alloc::vec![0, 1], f_arms: alloc::vec![0, 0], end: PathEnd::Exit }],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(alloc::vec![Decision::Derive { step: 1, first: 0, count: 0 }])],
                cut_rank: alloc::vec![0],
            };
            let tuple = crate::witness::ValFact::Tuple { arity: 2 };
            let run = |lane: ValType, v0: crate::witness::ValFact| {
                let f = mk(lane);
                let mut vals = any_facts(&f);
                vals[0] = v0;
                let mut ar = Arena::new();
                let sg = seg(&mut ar);
                check_mach_listed(&mut ar, &f, &vals, &[sg], &cert, &abi())
            };
            assert_eq!(run(ValType::Term, tuple), VALID);
            assert_eq!(run(ValType::Term, crate::witness::ValFact::Any), CC_DECIDE);
            assert_eq!(run(ValType::Term, crate::witness::ValFact::Atom { id: 1 }), CC_DECIDE);
            assert_ne!(run(ValType::I64, tuple), VALID);
            // `vals` of the wrong length: refused.
            let f = mk(ValType::Term);
            let mut ar = Arena::new();
            let sg = seg(&mut ar);
            assert_eq!(check_mach_listed(&mut ar, &f, &[tuple], &[sg], &cert, &abi()), CC_FORMAT);
        }

        /// DERIVE source 4 for a tuple fact also states its arity: `Tuple { arity: 2 }` decides
        /// `test_arity(v, 2)` true, and nothing about `test_arity(v, 3)`.
        #[test]
        fn source4_tuple_fact_decides_its_arity() {
            let mk = |n: u32| {
                let ta = SsaInstr::Prim { dsts: alloc::vec![ValId(2)], op: crate::ssa::PrimOp::TestArity(n), args: alloc::vec![ValId(0)], fail: None };
                let b0 = SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0), ValId(1)],
                    instrs: alloc::vec![ta],
                    term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
                };
                let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
                let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
                func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Term, ValType::Bool])
            };
            let seg = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let cmp = ar.intern(Node::Sub(r1, r1));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                        st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let cert = Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![0], f_blocks: alloc::vec![0, 1], f_arms: alloc::vec![0, 0], end: PathEnd::Exit }],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(alloc::vec![Decision::Derive { step: 1, first: 0, count: 0 }])],
                cut_rank: alloc::vec![0],
            };
            let run = |n: u32, fact: crate::witness::ValFact| {
                let f = mk(n);
                let mut vals = any_facts(&f);
                vals[0] = fact;
                let mut ar = Arena::new();
                let sg = seg(&mut ar);
                check_mach_listed(&mut ar, &f, &vals, &[sg], &cert, &abi())
            };
            let t2 = crate::witness::ValFact::Tuple { arity: 2 };
            assert_eq!(run(2, t2), VALID);
            assert_eq!(run(3, t2), CC_DECIDE);
            assert_eq!(run(0, t2), CC_DECIDE);
            assert_eq!(run(1, t2), CC_DECIDE);
            assert_eq!(run(0, crate::witness::ValFact::Atom { id: 1 }), CC_DECIDE);
        }


        /// DERIVE source 4 seeds facts only on readable, unbound, Term-lane start values: an I64 /
        /// Bool / F64 value's type tests mean something else, so a verified fact on it seeds nothing
        /// (RC mutation 4796 `&&`→`||`: a SmallInt fact on an I64 word would put tag bits in Γ).
        #[test]
        fn source4_facts_term_lane_only() {
            let seed = |lane: ValType, readable: bool, bound: bool| {
                let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
                let f = func(alloc::vec![b0], alloc::vec![lane]);
                let mut ar = Arena::new();
                let mut ps = P {
                    env: alloc::vec![if bound { 0 } else { NONE }],
                    readable: alloc::vec![readable],
                    lits: Lits::new(),
                    lit_at: Vec::new(),
                    bars: Vec::new(),
                    next_bar: 0,
                    next_pair: 0,
                    next_dec: 0,
                    step: 0,
                    epoch: 0,
                    bifs: Vec::new(),
                    mem: Vec::new(),
                    heap: NONE,
                    heap0: NONE,
                    bar_res: Vec::new(),
                    decided: Vec::new(),
                    facts: Vec::new(),
                };
                let small = crate::witness::ValFact::SmallInt { lo: 0, hi: 7 };
                source4_facts(&mut ar, &f, &[small], &mut ps);
                ps.facts.len()
            };
            assert_eq!(seed(ValType::Term, true, false), 1);
            assert_eq!(seed(ValType::I64, true, false), 0);
            assert_eq!(seed(ValType::Bool, true, false), 0);
            assert_eq!(seed(ValType::F64, true, false), 0);
            assert_eq!(seed(ValType::Term, false, false), 0);
            assert_eq!(seed(ValType::Term, true, true), 0);
        }

        /// RULES.md "DERIVE" §6: a src `Branch` the target never tests, both arms entering block 3
        /// alike: the fork walks both and goes on at 3; without it the branch is undecided.
        #[test]
        fn fork_joins_equal_arms() {
            let fork = Decision::Fork { merge: 3 };
            let f = fork_fn(Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), ValId(0), 3);
            assert_eq!(fork_check(&f, fork), VALID);
            assert_eq!(fork_check(&f, Decision::Const), CC_DECIDE);
            // Pure rows inside the arms, equal block arguments (node by node): joined.
            let add = |d: u32| SsaInstr::CmpLt { dst: ValId(d), lhs: ValId(0), rhs: ValId(1) };
            let g = fork_fn(alloc::vec![SsaInstr::Line { line: 1 }, add(3)], alloc::vec![ValId(3)], alloc::vec![add(4)], alloc::vec![ValId(4)], alloc::vec![ValId(5)], ValId(0), 6);
            assert_eq!(fork_check(&g, fork), VALID);
        }

        #[test]
        fn fork_refuses_unequal_arms_impure_rows_and_rebinding() {
            let fork = Decision::Fork { merge: 3 };
            // The arms pass different values to block 3's parameter.
            let f = fork_fn(Vec::new(), alloc::vec![ValId(0)], Vec::new(), alloc::vec![ValId(1)], alloc::vec![ValId(3)], ValId(3), 4);
            assert_eq!(fork_check(&f, fork), CC_STRUCTURE);
            // A reduction check inside an arm (P1 09:38: refuses the fork).
            let g = fork_fn(alloc::vec![SsaInstr::RedsCheck { cost: 1 }], Vec::new(), Vec::new(), Vec::new(), Vec::new(), ValId(0), 3);
            assert_eq!(fork_check(&g, fork), CC_STRUCTURE);
            // An arm redefines a value bound before the fork (`b`, readable from the contract).
            let redef = SsaInstr::CmpLt { dst: ValId(1), lhs: ValId(0), rhs: ValId(0) };
            let h = fork_fn(alloc::vec![redef], Vec::new(), Vec::new(), Vec::new(), Vec::new(), ValId(0), 3);
            assert_eq!(fork_check(&h, fork), CC_STRUCTURE);
            // A fork with nothing to join: no further decision is a fork's.
            let k = fork_fn(Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), ValId(0), 3);
            assert_eq!(fork_check(&k, Decision::Fork { merge: 2 }), CC_STRUCTURE);
        }

        /// DERIVE source 3 keeps the polarity of a decided src condition: `a < b` decided by the
        /// target's compare (arm 0: true, arm 1: false) decides a second `Branch` on the same
        /// condition the same way (`Decision::Derive` with no steps), and never the other way.
        #[test]
        fn source3_keeps_the_decided_polarity() {
            let br = |id: u32, t: u32, e: u32| SsaBlock {
                id: BlockId(id),
                params: Vec::new(),
                instrs: Vec::new(),
                term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(t), then_args: Vec::new(), else_bb: BlockId(e), else_args: Vec::new() },
            };
            let ret = |id: u32, v: u32| SsaBlock { id: BlockId(id), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(v)]) };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::CmpLt { dst: ValId(2), lhs: ValId(0), rhs: ValId(1) }],
                term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            // b1 (a < b) and b2 (a >= b) test `a < b` again; b3 / b5 return b, b4 / b6 return a.
            let f = func(alloc::vec![b0, br(1, 3, 4), br(2, 5, 6), ret(3, 1), ret(4, 0), ret(5, 1), ret(6, 0)], alloc::vec![ValType::I64, ValType::I64, ValType::Bool]);
            let tgt = Decision::FromTgtWord { step: 1, rule: W_I64_CMP, first: 0, count: 0 };
            let src3 = Decision::Derive { step: 1, first: 0, count: 0 };
            let cert = |lt: (u32, u32), ge: (u32, u32)| {
                let path = |g: u32, arms: (u32, u32), blk: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![g], f_blocks: alloc::vec![0, 1 + g, blk], f_arms: alloc::vec![g, arms.1, 0], end: PathEnd::Exit };
                Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0)],
                        paths: alloc::vec![path(0, lt, lt.0), path(1, ge, ge.0)],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                    paths: alloc::vec![px(alloc::vec![tgt, src3]), px(alloc::vec![tgt, src3])],
                    cut_rank: alloc::vec![0],
                }
            };
            let run = |c: Cert| {
                let mut ar = Arena::new();
                let seg = max_seg(&mut ar, false);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &c, &abi())
            };
            // `a < b` then the same test true (b3); `a >= b` then the same test false (b6).
            assert_eq!(run(cert((3, 0), (6, 1))), VALID);
            // The second test taken the other way on either side: not decided by source 3.
            assert_eq!(run(cert((4, 1), (6, 1))), CC_DECIDE);
            assert_eq!(run(cert((3, 0), (5, 0))), CC_DECIDE);
        }

        /// Inside a fork arm (RULES.md "DERIVE" §6): a `Branch` goes the way its derivation
        /// concludes (here from the arm's own assumption, source 3), and is refused when nothing
        /// is concluded; a fallible row needs its failure derived false; a block parameter bound
        /// before the fork may not be bound again; and after `merge` the arms' assumptions are
        /// gone (source 3 cut back), so the fork's condition is undecided again.
        #[test]
        fn fork_arms_decide_bind_and_cut_back() {
            let cmp = |d: u32, a: u32, b: u32| SsaInstr::CmpLt { dst: ValId(d), lhs: ValId(a), rhs: ValId(b) };
            let blk = |id: u32, params: Vec<ValId>, instrs: Vec<SsaInstr>, term: SsaTerm| SsaBlock { id: BlockId(id), params, instrs, term };
            let br = |c: u32, t: u32, e: u32| SsaTerm::Branch { cond: ValId(c), then_bb: BlockId(t), then_args: Vec::new(), else_bb: BlockId(e), else_args: Vec::new() };
            let jmp = |t: u32, args: Vec<ValId>| SsaTerm::Jump { target: BlockId(t), args };
            let ret = |v: u32| SsaTerm::Return(alloc::vec![ValId(v)]);
            // b0(a, b): c = a < b, d = b < a; branch c -> b1 / b2. b3 is the merge.
            let mk = |rest: Vec<SsaBlock>| {
                let mut bs = alloc::vec![blk(0, alloc::vec![ValId(0), ValId(1)], alloc::vec![cmp(2, 0, 1), cmp(3, 1, 0)], br(2, 1, 2))];
                bs.extend(rest);
                func(bs, alloc::vec![ValType::I64, ValType::I64, ValType::Bool, ValType::Bool, ValType::Bool, ValType::I64, ValType::I64])
            };
            // The target branches on something unrelated (its literal anchors the epoch) and
            // returns `r0` both ways.
            let seg = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let z = ar.intern(Node::Sub(r1, r1));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: z }], 1),
                        st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let fork = Decision::Fork { merge: 3 };
            let derive = Decision::Derive { step: 1, first: 0, count: 0 };
            let run = |f: &SsaFunction, f_blocks: Vec<u32>, decisions: Vec<Decision>| {
                let f_arms = alloc::vec![0; f_blocks.len()];
                let path = |g: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![g], f_blocks: f_blocks.clone(), f_arms: f_arms.clone(), end: PathEnd::Exit };
                let cert = Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0)],
                        paths: alloc::vec![path(0), path(1)],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                    paths: alloc::vec![px(decisions.clone()), px(decisions.clone())],
                    cut_rank: alloc::vec![0],
                };
                let mut ar = Arena::new();
                let sg = seg(&mut ar);
                check_mach(&mut ar, f, &any_facts(f), &[sg], &cert, &abi())
            };
            // Arm c tests c again: its assumption decides it (true: b3); the other way (b4)
            // would return b, not a merge.
            let again = mk(alloc::vec![blk(1, Vec::new(), Vec::new(), br(2, 3, 4)), blk(2, Vec::new(), Vec::new(), jmp(3, Vec::new())), blk(3, Vec::new(), Vec::new(), ret(0)), blk(4, Vec::new(), Vec::new(), ret(1))]);
            assert_eq!(run(&again, alloc::vec![0, 3], alloc::vec![fork, derive]), VALID);
            // Arm c tests d = b < a: not concluded (no fact on d): refused, not taken either way
            // or treated as closed.
            let undecided = mk(alloc::vec![blk(1, Vec::new(), Vec::new(), br(3, 3, 4)), blk(2, Vec::new(), Vec::new(), jmp(3, Vec::new())), blk(3, Vec::new(), Vec::new(), ret(0)), blk(4, Vec::new(), Vec::new(), ret(1))]);
            assert_eq!(run(&undecided, alloc::vec![0, 3], alloc::vec![fork, derive]), CC_DECIDE);
            // A fallible row in an arm whose failure nothing derives: refused.
            let add = SsaInstr::Add { dst: ValId(5), lhs: ValId(0), rhs: ValId(1), overflow: Some(BlockId(4)) };
            let fallible = mk(alloc::vec![blk(1, Vec::new(), alloc::vec![add], jmp(3, Vec::new())), blk(2, Vec::new(), Vec::new(), jmp(3, Vec::new())), blk(3, Vec::new(), Vec::new(), ret(0)), blk(4, Vec::new(), Vec::new(), ret(1))]);
            assert_eq!(run(&fallible, alloc::vec![0, 3], alloc::vec![fork, derive]), CC_DECIDE);
            // Arm c enters b7, whose parameter is `b` (bound before the fork: a start value):
            // refused. The same with a fresh parameter: joined.
            let rebind = |p: u32| mk(alloc::vec![blk(1, Vec::new(), Vec::new(), jmp(7, alloc::vec![ValId(0)])), blk(2, Vec::new(), Vec::new(), jmp(3, Vec::new())), blk(3, Vec::new(), Vec::new(), ret(0)), blk(4, Vec::new(), Vec::new(), ret(1)), blk(5, Vec::new(), Vec::new(), ret(0)), blk(6, Vec::new(), Vec::new(), ret(0)), blk(7, alloc::vec![ValId(p)], Vec::new(), jmp(3, Vec::new()))]);
            assert_eq!(run(&rebind(1), alloc::vec![0, 3], alloc::vec![fork]), CC_STRUCTURE);
            assert_eq!(run(&rebind(6), alloc::vec![0, 3], alloc::vec![fork]), VALID);
            // A row in arm c redefines d (defined in b0 before the fork, not a start value):
            // refused; the same row defining a fresh value: joined.
            let redef = |dst: u32| mk(alloc::vec![blk(1, Vec::new(), alloc::vec![cmp(dst, 0, 1)], jmp(3, Vec::new())), blk(2, Vec::new(), Vec::new(), jmp(3, Vec::new())), blk(3, Vec::new(), Vec::new(), ret(0))]);
            assert_eq!(run(&redef(3), alloc::vec![0, 3], alloc::vec![fork]), CC_STRUCTURE);
            assert_eq!(run(&redef(4), alloc::vec![0, 3], alloc::vec![fork]), VALID);
            // After the merge, c is tested again: the arms' assumptions are cut back, so it is
            // not decided (both would be ⊥).
            let after = mk(alloc::vec![blk(1, Vec::new(), Vec::new(), jmp(3, Vec::new())), blk(2, Vec::new(), Vec::new(), jmp(3, Vec::new())), blk(3, Vec::new(), Vec::new(), br(2, 5, 6)), blk(4, Vec::new(), Vec::new(), ret(1)), blk(5, Vec::new(), Vec::new(), ret(0)), blk(6, Vec::new(), Vec::new(), ret(0))]);
            assert_eq!(run(&after, alloc::vec![0, 3, 5], alloc::vec![fork, derive]), CC_DECIDE);
        }

        /// A src condition decided before a fork is still decided after its merge (source 3 is
        /// cut back to the fork's entries, not cleared): `a < b` decided by the target's compare,
        /// then a fork on `b < a`, then `a < b` again, decided by source 3 alone.
        #[test]
        fn source3_keeps_pre_fork_facts_past_the_merge() {
            let blk = |id: u32, instrs: Vec<SsaInstr>, term: SsaTerm| SsaBlock { id: BlockId(id), params: if id == 0 { alloc::vec![ValId(0), ValId(1)] } else { Vec::new() }, instrs, term };
            let br = |c: u32, t: u32, e: u32| SsaTerm::Branch { cond: ValId(c), then_bb: BlockId(t), then_args: Vec::new(), else_bb: BlockId(e), else_args: Vec::new() };
            let jmp = |t: u32| SsaTerm::Jump { target: BlockId(t), args: Vec::new() };
            let ret = |v: u32| SsaTerm::Return(alloc::vec![ValId(v)]);
            let cmp = |d: u32, a: u32, b: u32| SsaInstr::CmpLt { dst: ValId(d), lhs: ValId(a), rhs: ValId(b) };
            // b0: c = a < b, d = b < a; branch c -> b1 / b2. b1: fork on d (b6 / b7 -> b5).
            // b5: branch c -> b8 (return b) / b9 (return a).
            let f = func(
                alloc::vec![
                    blk(0, alloc::vec![cmp(2, 0, 1), cmp(3, 1, 0)], br(2, 1, 2)),
                    blk(1, Vec::new(), br(3, 6, 7)),
                    blk(2, Vec::new(), ret(0)),
                    blk(3, Vec::new(), ret(0)),
                    blk(4, Vec::new(), ret(0)),
                    blk(5, Vec::new(), br(2, 8, 9)),
                    blk(6, Vec::new(), jmp(5)),
                    blk(7, Vec::new(), jmp(5)),
                    blk(8, Vec::new(), ret(1)),
                    blk(9, Vec::new(), ret(0)),
                ],
                alloc::vec![ValType::I64, ValType::I64, ValType::Bool, ValType::Bool],
            );
            let tgt = Decision::FromTgtWord { step: 1, rule: W_I64_CMP, first: 0, count: 0 };
            let src3 = Decision::Derive { step: 1, first: 0, count: 0 };
            let cert = |last: u32, arm: u32| Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![
                        PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![0], f_blocks: alloc::vec![0, 1, 5, last], f_arms: alloc::vec![0, 0, arm, 0], end: PathEnd::Exit },
                        PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![1], f_blocks: alloc::vec![0, 2], f_arms: alloc::vec![1, 0], end: PathEnd::Exit },
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(alloc::vec![tgt, Decision::Fork { merge: 5 }, src3]), px(alloc::vec![tgt])],
                cut_rank: alloc::vec![0],
            };
            let run = |c: Cert| {
                let mut ar = Arena::new();
                let seg = max_seg(&mut ar, false);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &c, &abi())
            };
            assert_eq!(run(cert(8, 0)), VALID);
            assert_eq!(run(cert(9, 1)), CC_DECIDE);
        }

        /// `structural` itself: pre-fork nodes, constants, readable start values and value
        /// operations over them are structural; a node born in the arm that is a machine leaf
        /// (`Fresh`), an unreadable start value, `NONE`, or a walk past `FORK_DEF_NODES` is not.
        #[test]
        fn structural_refuses_leaves_unreadable_values_and_overlong_walks() {
            let mut ar = Arena::new();
            let pre = ar.val(0);
            let pre_len = ar.nodes.len() as u32;
            let mut ps = test_p(Lits::new());
            ps.readable = alloc::vec![true, true, false];
            let mut w = 0u64;
            let k = ar.intern(Node::Int(3));
            let v1 = ar.val(1);
            let v2 = ar.val(2);
            let op = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_ADD_TERM, pre, k));
            let op1 = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_ADD_TERM, op, v1));
            assert!(structural(&ar, &ps, pre, pre_len, &mut w));
            assert!(structural(&ar, &ps, k, pre_len, &mut w));
            assert!(structural(&ar, &ps, op1, pre_len, &mut w));
            let fresh = ar.fresh();
            let bad = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_ADD_TERM, op, fresh));
            assert!(!structural(&ar, &ps, fresh, pre_len, &mut w));
            assert!(!structural(&ar, &ps, bad, pre_len, &mut w));
            assert!(!structural(&ar, &ps, v2, pre_len, &mut w));
            let v9 = ar.val(9);
            assert!(!structural(&ar, &ps, v9, pre_len, &mut w));
            assert!(!structural(&ar, &ps, NONE, pre_len, &mut w));
            // x_k = op(x_{k-1}, x_{k-1}) over x_0 = op: the walk does not dedup, so x_k lists
            // 2^(k+2) - 1 nodes: x_9 (2047) is within FORK_DEF_NODES, x_13 (32767) is not.
            let mut x = op;
            let mut depth = 0;
            let mut at9 = NONE;
            while depth < 13 {
                x = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_ADD_TERM, x, x));
                depth += 1;
                if depth == 9 {
                    at9 = x;
                }
            }
            assert!(structural(&ar, &ps, at9, pre_len, &mut w));
            assert!(!structural(&ar, &ps, x, pre_len, &mut w));
        }

        /// At `merge` the environment is the one before the fork: a value an arm defined is gone.
        #[test]
        fn fork_restores_the_environment() {
            let fork = Decision::Fork { merge: 3 };
            let add = |d: u32| SsaInstr::CmpLt { dst: ValId(d), lhs: ValId(0), rhs: ValId(1) };
            let f = fork_fn(alloc::vec![add(3)], Vec::new(), alloc::vec![add(3)], Vec::new(), Vec::new(), ValId(3), 4);
            assert_ne!(fork_check(&f, fork), VALID);
        }

        #[test]
        fn accepts_max_and_rejects_wrong_return() {
            let f = max_fn();
            let mut ar = Arena::new();
            let seg = max_seg(&mut ar, false);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &max_cert(W_I64_CMP), &abi()), VALID);
            let mut ar2 = Arena::new();
            let bad = max_seg(&mut ar2, true);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[bad], &max_cert(W_I64_CMP), &abi()), CC_END);
        }

        /// A path ending at a cut: `b0(a, b) -> b1(b, a)`, `b1(x, y) -> return x`. The edge
        /// is checked against the end cut's contract (each location holds the end block's
        /// parameter bound by the edge), the edge's arguments bind the end block's parameters
        /// in order, the end block must be the cut's, and every certificate list must match
        /// the function's cuts. The correct swap is accepted; each corruption is rejected.
        #[test]
        fn edge_paths_check_the_end_contract_and_the_certificate_shape() {
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: Vec::new(), term: SsaTerm::Jump { target: BlockId(1), args: alloc::vec![ValId(1), ValId(0)] } };
            let b1 = SsaBlock { id: BlockId(1), params: alloc::vec![ValId(2), ValId(3)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(2)]) };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::I64; 4]);
            // `swap`: the edge segment exchanges r0 / r1 (else leaves them).
            let segs = |ar: &mut Arena, swap: bool| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let (w0, w1) = if swap { (r1, r0) } else { (r0, r1) };
                let s0 = Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: w0 }, Write { loc: Loc::Reg(1), val: w1 }], 1),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(1, SegEnd::Edge { block: 1, args: alloc::vec![r0, r1] })],
                };
                let s1 = Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] };
                alloc::vec![s0, s1]
            };
            let good = || Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0), (1, 1)],
                    paths: alloc::vec![
                        PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(1) },
                        PathCert { g_blocks: alloc::vec![1], g_arms: Vec::new(), f_blocks: alloc::vec![1], f_arms: alloc::vec![0], end: PathEnd::Exit },
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }, CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![
                    contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))]),
                    contract(alloc::vec![(MachLoc::Reg(0), val(2)), (MachLoc::Reg(1), val(3))]),
                ],
                paths: alloc::vec![px(Vec::new()), px(Vec::new())],
                cut_rank: alloc::vec![1, 0],
            };
            let run = |cert: &Cert, swap: bool| {
                let mut ar = Arena::new();
                let ss = segs(&mut ar, swap);
                check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &ss, cert, &abi())
            };
            assert_eq!(run(&good(), true), VALID);
            // The edge without the swap: r0 holds `a`, the contract wants `x = b`.
            assert_ne!(run(&good(), false), VALID);
            // The end contract read in the other order.
            let mut c = good();
            c.contracts[1].mach_locs = alloc::vec![(MachLoc::Reg(0), val(3)), (MachLoc::Reg(1), val(2))];
            assert_ne!(run(&c, true), VALID);
            // One end-contract location wrong (the loop over the end contract checks each).
            let mut c = good();
            c.contracts[1].mach_locs[1] = (MachLoc::Reg(1), val(2));
            assert_ne!(run(&c, true), VALID);
            // The path claims to end at block 0 (not the end cut's block).
            let mut c = good();
            c.cut.paths[0].end = PathEnd::Block(0);
            assert_ne!(run(&c, true), VALID);
            // The path claims to end at the exit.
            let mut c = good();
            c.cut.paths[0].end = PathEnd::Exit;
            assert_ne!(run(&c, true), VALID);
            // The cut pairs tgt label 1 with src block 0.
            let mut c = good();
            c.cut.cuts[1] = (1, 0);
            assert_ne!(run(&c, true), VALID);
            // Certificate lists that do not match the cuts.
            let mut c = good();
            c.contracts.push(c.contracts[1].clone());
            assert_ne!(run(&c, true), VALID);
            let mut c = good();
            c.cut_rank.push(0);
            assert_ne!(run(&c, true), VALID);
            let mut c = good();
            c.paths.push(px(Vec::new()));
            assert_ne!(run(&c, true), VALID);
            // Each of the following is refused by its own check (the exact code): a later check
            // refusing the same certificate for another reason would hide a missing one.
            let mut got: Vec<(&str, u8, u8)> = Vec::new();
            // Cuts out of order, or pointing past the function's blocks.
            let mut c = good();
            c.cut.cuts = alloc::vec![(1, 1), (0, 0)];
            got.push(("cuts out of order", run(&c, true), CC_FORMAT));
            let mut c = good();
            c.cut.cuts = alloc::vec![(0, 0), (0, 0)];
            got.push(("cuts repeated", run(&c, true), CC_FORMAT));
            let mut c = good();
            c.cut.cuts[1] = (1, 5);
            got.push(("cut past the blocks", run(&c, true), CC_FORMAT));
            // The entry: a cut at tgt label 0, at src block 0, whose contract is the ABI's.
            let mut c = good();
            c.cut.cuts = alloc::vec![(1, 0), (2, 1)];
            got.push(("no entry cut", run(&c, true), CC_ENTRY));
            let mut c = good();
            c.cut.cuts[0] = (0, 1);
            got.push(("entry cut at src block 1", run(&c, true), CC_ENTRY));
            let mut c = good();
            c.contracts[0].mach_locs = alloc::vec![(MachLoc::Reg(0), val(1)), (MachLoc::Reg(1), val(0))];
            got.push(("entry contract not the ABI's", run(&c, true), CC_ENTRY));
            // A leftover decision or pair on a path is a sync error, not ignored, at an edge
            // (path 0) and at the exit (path 1).
            let dec = Decision::FromTgtWord { step: 0, rule: W_I64_CMP, first: 0, count: 0 };
            let mut c = good();
            c.paths[0].decisions.push(dec);
            got.push(("leftover decision at an edge", run(&c, true), CC_SYNC));
            let mut c = good();
            c.paths[1].decisions.push(dec);
            got.push(("leftover decision at the exit", run(&c, true), CC_SYNC));
            let mut c = good();
            c.paths[1].pairs.push((0, 0));
            got.push(("leftover pair at the exit", run(&c, true), CC_SYNC));
            let mut c = good();
            c.paths[0].pairs.push((0, 0));
            got.push(("leftover pair at an edge", run(&c, true), CC_SYNC));
            // One src arm per src block.
            let mut c = good();
            c.cut.paths[1].f_arms = alloc::vec![0, 0];
            got.push(("an extra src arm", run(&c, true), CC_FORMAT));
            // A path whose src walks a block needs no rank decrease (only a stutter does).
            let mut c = good();
            c.cut_rank = alloc::vec![0, 1];
            got.push(("rank up on a src step", run(&c, true), VALID));
            let bad: Vec<_> = got.iter().filter(|g| g.1 != g.2).collect();
            assert!(bad.is_empty(), "(case, got, want): {:?}", bad);
        }

        /// The same edge through frame slots: `b0` stores `b` / `a` in `[SpEntry - 8]` /
        /// `[SpEntry - 16]`, the end cut's contract names those slots, `b1` returns the first.
        /// The contract's slot locations are read where they are (`loc_node`); stores in the
        /// other order, a narrow store, and a contract naming another slot are refused.
        #[test]
        fn edge_through_frame_slots() {
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: Vec::new(), term: SsaTerm::Jump { target: BlockId(1), args: alloc::vec![ValId(1), ValId(0)] } };
            let b1 = SsaBlock { id: BlockId(1), params: alloc::vec![ValId(2), ValId(3)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(2)]) };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::I64; 4]);
            // `order`: true stores b at -8 and a at -16; `width` of the stores.
            let segs = |ar: &mut Arena, order: bool, width: u8| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let sp = ar.intern(Node::SpEntry);
                let k8 = ar.imm((-8i64) as u64);
                let k16 = ar.imm((-16i64) as u64);
                let a8 = ar.add(sp, k8, false);
                let a16 = ar.add(sp, k16, false);
                let (v8, v16) = if order { (r1, r0) } else { (r0, r1) };
                let m8 = ar.intern(in_mem(a8, 8));
                let m16 = ar.intern(in_mem(a16, 8));
                let s0 = Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: a8, width }, val: v8 }, Write { loc: Loc::Mem { addr: a16, width: 8 }, val: v16 }], 1),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(1, SegEnd::Edge { block: 1, args: alloc::vec![m8, m16] })],
                };
                let s1 = Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![m8] })] };
                alloc::vec![s0, s1]
            };
            let good = || Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0), (1, 1)],
                    paths: alloc::vec![
                        PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(1) },
                        PathCert { g_blocks: alloc::vec![1], g_arms: Vec::new(), f_blocks: alloc::vec![1], f_arms: alloc::vec![0], end: PathEnd::Exit },
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }, CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![
                    contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))]),
                    contract(alloc::vec![(MachLoc::Slot(-16), val(3)), (MachLoc::Slot(-8), val(2))]),
                ],
                paths: alloc::vec![px(Vec::new()), px(Vec::new())],
                cut_rank: alloc::vec![1, 0],
            };
            let abi_s = Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 64, stack_hi: 0 };
            let run = |cert: &Cert, order: bool, width: u8| {
                let mut ar = Arena::new();
                let ss = segs(&mut ar, order, width);
                check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &ss, cert, &abi_s)
            };
            assert_eq!(run(&good(), true, 8), VALID);
            assert_ne!(run(&good(), false, 8), VALID);
            assert_ne!(run(&good(), true, 4), VALID);
            let mut c = good();
            c.contracts[1].mach_locs = alloc::vec![(MachLoc::Slot(-24), val(3)), (MachLoc::Slot(-8), val(2))];
            assert_ne!(run(&c, true, 8), VALID);
            let mut c = good();
            c.contracts[1].mach_locs = alloc::vec![(MachLoc::Slot(-16), val(2)), (MachLoc::Slot(-8), val(3))];
            assert_ne!(run(&c, true, 8), VALID);
            // Locations listed out of order: a format error.
            let mut c = good();
            c.contracts[1].mach_locs = alloc::vec![(MachLoc::Slot(-8), val(2)), (MachLoc::Slot(-16), val(3))];
            assert_eq!(run(&c, true, 8), CC_FORMAT);
            let mut c = good();
            c.contracts[1].mach_locs = alloc::vec![(MachLoc::Slot(-16), val(3)), (MachLoc::Slot(-16), val(3))];
            assert_eq!(run(&c, true, 8), CC_FORMAT);
        }

        /// A stutter path (the src stays at its block while the tgt moves from one cut to
        /// another): tgt `L0 -> L2` (both at src block 0), `L2 -> L1` (the swap of `b0 -> b1`),
        /// `L1: return`. The stutter must end at its start block and lower the cut rank (the
        /// tgt cannot loop without src progress).
        #[test]
        fn stutter_paths_stay_at_their_block_and_lower_the_rank() {
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: Vec::new(), term: SsaTerm::Jump { target: BlockId(1), args: alloc::vec![ValId(1), ValId(0)] } };
            let b1 = SsaBlock { id: BlockId(1), params: alloc::vec![ValId(2), ValId(3)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(2)]) };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::I64; 4]);
            let segs = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let s0 = Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Edge { block: 2, args: alloc::vec![r0, r1] })] };
                let s1 = Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] };
                let s2 = Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: r1 }, Write { loc: Loc::Reg(1), val: r0 }], 1),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(1, SegEnd::Edge { block: 1, args: alloc::vec![r0, r1] })],
                };
                alloc::vec![s0, s1, s2]
            };
            let inv = || CutInv { eqs: Vec::new(), facts: Vec::new() };
            let good = || Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0), (1, 1), (2, 0)],
                    paths: alloc::vec![
                        PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: Vec::new(), f_arms: Vec::new(), end: PathEnd::Block(0) },
                        PathCert { g_blocks: alloc::vec![1], g_arms: Vec::new(), f_blocks: alloc::vec![1], f_arms: alloc::vec![0], end: PathEnd::Exit },
                        PathCert { g_blocks: alloc::vec![2], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(1) },
                    ],
                    inv: alloc::vec![inv(), inv(), inv()],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![
                    contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))]),
                    contract(alloc::vec![(MachLoc::Reg(0), val(2)), (MachLoc::Reg(1), val(3))]),
                    contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))]),
                ],
                paths: alloc::vec![px(Vec::new()), px(Vec::new()), px(Vec::new())],
                cut_rank: alloc::vec![2, 0, 1],
            };
            let run = |cert: &Cert| {
                let mut ar = Arena::new();
                let ss = segs(&mut ar);
                check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &ss, cert, &abi())
            };
            let mut got: Vec<(&str, u8, u8)> = Vec::new();
            got.push(("good", run(&good()), VALID));
            let mut c = good();
            c.cut_rank = alloc::vec![1, 0, 1];
            got.push(("stutter to an equal rank", run(&c), CC_RANK));
            let mut c = good();
            c.cut_rank = alloc::vec![1, 0, 2];
            got.push(("stutter to a higher rank", run(&c), CC_RANK));
            let mut c = good();
            c.cut.paths[0].end = PathEnd::Block(1);
            got.push(("stutter ending at another block", run(&c), CC_FORMAT));
            let mut c = good();
            c.cut.paths[0].end = PathEnd::Exit;
            got.push(("stutter ending at the exit", run(&c), CC_END));
            // The stutter's end contract reads the start block's parameters.
            let mut c = good();
            c.contracts[2].mach_locs = alloc::vec![(MachLoc::Reg(0), val(1)), (MachLoc::Reg(1), val(0))];
            got.push(("stutter end contract swapped", run(&c), CC_END));
            let bad: Vec<_> = got.iter().filter(|g| g.1 != g.2).collect();
            assert!(bad.is_empty(), "(case, got, want): {:?}", bad);
        }

        /// A src walk over two blocks (`b0(a, b) -> b1(b, a)`, `b1(x, y) -> return x`) against
        /// a tgt `return r1`: each next block of the walk must be the edge's target. `b2` has
        /// `b1`'s shape (it returns `x`), so walking it after binding `b1`'s parameters would
        /// give the same result: only the next-block check refuses it.
        #[test]
        fn src_walk_follows_the_edges() {
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: Vec::new(), term: SsaTerm::Jump { target: BlockId(1), args: alloc::vec![ValId(1), ValId(0)] } };
            let b1 = SsaBlock { id: BlockId(1), params: alloc::vec![ValId(2), ValId(3)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(2)]) };
            let b2 = SsaBlock { id: BlockId(2), params: alloc::vec![ValId(4), ValId(5)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(2)]) };
            let f = func(alloc::vec![b0, b1, b2], alloc::vec![ValType::I64; 6]);
            let seg = |ar: &mut Arena| {
                let r1 = ar.intern(in_reg(1));
                Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r1] })] }
            };
            let good = || Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0, 1], f_arms: alloc::vec![0, 0], end: PathEnd::Exit }],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(Vec::new())],
                cut_rank: alloc::vec![0],
            };
            let run = |cert: &Cert| {
                let mut ar = Arena::new();
                let sg = seg(&mut ar);
                check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &[sg], cert, &abi())
            };
            let mut got: Vec<(&str, u8, u8)> = Vec::new();
            got.push(("good", run(&good()), VALID));
            let mut c = good();
            c.cut.paths[0].f_blocks = alloc::vec![0, 2];
            got.push(("next block not the edge's target", run(&c), CC_FORMAT));
            let mut c = good();
            c.cut.paths[0].f_arms = alloc::vec![0];
            got.push(("a src arm missing", run(&c), CC_FORMAT));
            let mut c = good();
            c.cut.paths[0].f_blocks = alloc::vec![0];
            c.cut.paths[0].f_arms = alloc::vec![0];
            got.push(("walk stops at the edge", run(&c), CC_END));
            let bad: Vec<_> = got.iter().filter(|g| g.1 != g.2).collect();
            assert!(bad.is_empty(), "(case, got, want): {:?}", bad);
        }

        /// `derive_decision`'s Γ: the literal's epoch's literals, and as `unborn` the results of
        /// the barriers that ran in that epoch or later (a word of the literal's epoch cannot
        /// name them). `y` is the result of the barrier at tgt step 0 (epoch 0); the literal
        /// `y == 107` (step 1) decides `y =:= 107` only when it was taken after the barrier's
        /// epoch. Only that barrier's own results are unborn; a derivation range need not
        /// reach the end of `derive_steps`.
        #[test]
        fn derive_decision_refuses_unborn_barrier_results() {
            use crate::certcheck_derive::{Step, AX_LIT, AX_WEQ};
            let mut ar = Arena::new();
            let y = ar.val(5);
            let other = ar.val(6);
            let k = ar.imm(1727);
            let lit = ar.intern(Node::SetCC(cond_code(Cond::Eq), y, k));
            let key = ar.intern(Node::Int(107));
            let cond = ar.intern(Node::Op(OP_CMP, y, key));
            let s = |row: u16, a: u32, k: u64| Step { row, a, b: 0, c: 0, d: 0, k };
            let mut x = px(Vec::new());
            x.derive_steps = alloc::vec![s(AX_LIT, 0, 0), s(AX_WEQ, cond, 1), s(AX_LIT, 0, 0)];
            let ps = |lit_ep: u32, bar_ep: u32, res: Vec<(u32, Vec<u32>)>| P {
                env: Vec::new(),
                readable: Vec::new(),
                lits: Lits::new(),
                lit_at: alloc::vec![(1, lit, true, lit_ep)],
                bars: alloc::vec![Bar { step: 0, op: 0, imm: Vec::new(), args: Vec::new(), results: Vec::new(), epoch: bar_ep }],
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 0,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                bar_res: res,
                decided: Vec::new(),
                facts: Vec::new(),
            };
            let mut run = |p: &P| {
                let mut w = 0u64;
                derive_decision(&mut ar, p, &x, 1, 0, 2, cond, true, &mut w)
            };
            let mine = || alloc::vec![(7, alloc::vec![other]), (0, alloc::vec![other, y])];
            // Taken after the barrier's epoch: `y` is born.
            assert!(run(&ps(1, 0, mine())));
            // Taken in the barrier's epoch, or before a later barrier: `y` is unborn.
            assert!(!run(&ps(0, 0, mine())));
            assert!(!run(&ps(0, 1, mine())));
            // `y` the result of a tgt step that is no barrier of the path: not unborn.
            assert!(run(&ps(0, 0, alloc::vec![(7, alloc::vec![y]), (0, alloc::vec![other])])));
        }

        /// A decision on a tuple field read before a GC: the field word is the literal's epoch's
        /// memory (`Load(t + 6, 0)`), not the path's last epoch's (the GC started epoch 1).
        #[test]
        fn decision_before_a_gc_takes_its_own_epoch() {
            let atom = crate::abi::encode_atom(3);
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![
                    SsaInstr::TupleGet { dst: ValId(1), tuple: ValId(0), idx: 0 },
                    SsaInstr::ConstAtom { dst: ValId(2), atom_id: 3 },
                    SsaInstr::Prim { dsts: alloc::vec![ValId(3)], op: crate::ssa::PrimOp::Cmp(crate::ssa::CmpOp::EqExact), args: alloc::vec![ValId(1), ValId(2)], fail: None },
                ],
                term: SsaTerm::Branch { cond: ValId(3), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let f = func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Term, ValType::Term, ValType::Bool]);
            let seg = |ar: &mut Arena, gc: bool| {
                let r0 = ar.intern(in_reg(0));
                let k6 = ar.imm(6);
                let fa = ar.add(r0, k6, false);
                let fw = ar.intern(in_mem(fa, 8));
                let ka = ar.imm(atom);
                let cmp = ar.intern(Node::Sub(fw, ka));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                let g = |next: u32| st(StepKind::Gc { sp: 0, roots: alloc::vec![Loc::Reg(0)], kept: Vec::new(), room: 0 }, Vec::new(), next);
                let tail = |next: u32| if gc { g(next) } else { st(StepKind::Stutter, Vec::new(), next) };
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                        st(StepKind::Branch { cond: eq, then_step: 2, else_step: 4 }, Vec::new(), NONE),
                        tail(3),
                        st(StepKind::End, Vec::new(), NONE),
                        tail(5),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(3, SegEnd::Return { vals: alloc::vec![r0] }), (5, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let d = Decision::FromTgtWord { step: 1, rule: W_EXACT_EQ_IMM, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let cert = Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            };
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let mut ar = Arena::new();
            let plain = seg(&mut ar, false);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[plain], &cert, &one), VALID);
            let mut ar2 = Arena::new();
            let with_gc = seg(&mut ar2, true);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[with_gc], &cert, &one), VALID);
        }

        /// `Decision::Derive` end to end: a derivation that concludes the arm's value decides it
        /// (`=:=` of a parameter and an atom, both arms); one that concludes the other value, an
        /// empty one, or one past `derive_steps` does not.
        #[test]
        fn derive_decision_decides_only_what_the_replay_concludes() {
            use crate::certcheck_derive::{Step, AX_IMM_NE, AX_SATURATE, AX_SEED, AX_WEQ};
            let atom = crate::abi::encode_atom(3);
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![
                    SsaInstr::ConstAtom { dst: ValId(1), atom_id: 3 },
                    SsaInstr::Prim { dsts: alloc::vec![ValId(2)], op: crate::ssa::PrimOp::Cmp(crate::ssa::CmpOp::EqExact), args: alloc::vec![ValId(0), ValId(1)], fail: None },
                ],
                term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let f = func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Term, ValType::Bool]);
            let seg = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                let ka = ar.imm(atom);
                let cmp = ar.intern(Node::Sub(r0, ka));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                        st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let s = |row: u16, k: u64| Step { row, a: NONE, b: NONE, c: NONE, d: NONE, k };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let with = |then_steps: Vec<Step>, then_count: u32, else_steps: Vec<Step>| {
                let mut p0 = px(alloc::vec![Decision::Derive { step: 1, first: 0, count: then_count }]);
                p0.derive_steps = then_steps;
                let n = else_steps.len() as u32;
                let mut p1 = px(alloc::vec![Decision::Derive { step: 1, first: 0, count: n }]);
                p1.derive_steps = else_steps;
                Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0)],
                        paths: alloc::vec![path(0, 1), path(1, 2)],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                    paths: alloc::vec![p0, p1],
                    cut_rank: alloc::vec![0],
                }
            };
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let run = |cert: &Cert| {
                let mut ar = Arena::new();
                let sg = seg(&mut ar);
                check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &[sg], cert, &one)
            };
            let eq_true = alloc::vec![s(AX_SEED, 0), s(AX_SATURATE, 0), s(AX_WEQ, 1)];
            let ne_false = alloc::vec![s(AX_SEED, 0), s(AX_SATURATE, 0), s(AX_IMM_NE, 0)];
            assert_eq!(run(&with(eq_true.clone(), 3, ne_false.clone())), VALID);
            // The else arm claimed by "equal words": the replay is refused there.
            assert_ne!(run(&with(eq_true.clone(), 3, eq_true.clone())), VALID);
            // The then arm claimed by "different words".
            assert_ne!(run(&with(ne_false.clone(), 3, ne_false.clone())), VALID);
            // An empty derivation concludes nothing.
            assert_ne!(run(&with(eq_true.clone(), 0, ne_false.clone())), VALID);
            // A range past `derive_steps`.
            assert_ne!(run(&with(eq_true.clone(), 4, ne_false.clone())), VALID);
        }

        /// At an epoch boundary only relocation-invariant literals survive: an immediate tag test
        /// on a value's word and a stable word's comparison stay; a tag-clearing mask test, a
        /// raw comparison of a value's word, and a current-epoch load are dropped.
        #[test]
        fn filter_lits_keeps_relocation_invariant_literals() {
            let mut ar = Arena::new();
            let v = ar.val(0);
            let k15 = ar.imm(15);
            let tag = ar.alu(crate::mach::AluOp::And, v, k15);
            let tag_test = ar.intern(Node::SetCC(cond_code(Cond::Eq), tag, k15));
            let hi = ar.imm(!0xFu64);
            let ptr = ar.alu(crate::mach::AluOp::And, v, hi);
            let k48 = ar.imm(48);
            let ptr_test = ar.intern(Node::SetCC(cond_code(Cond::Eq), ptr, k48));
            let raw = ar.intern(Node::SetCC(cond_code(Cond::Eq), v, k48));
            let sp = ar.intern(Node::SpEntry);
            let old = ar.intern(Node::Load(sp, 0));
            let old_cmp = ar.intern(Node::SetCC(cond_code(Cond::Eq), old, k48));
            let cur = ar.intern(Node::Load(sp, 1));
            let cur_cmp = ar.intern(Node::SetCC(cond_code(Cond::Eq), cur, k48));
            let ordered = ar.intern(Node::SetCC(cond_code(Cond::Ult), tag, k15));
            // Pointer arithmetic whose low bits happen to be 11 (B's counterexample).
            let k1 = ar.imm(1);
            let bumped = ar.intern(Node::Add(v, k1));
            let all = ar.imm(!0u64);
            let masked_ptr = ar.intern(Node::And(bumped, all));
            let k_addr = ar.imm(0x1000 | 3);
            let ptr_eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), masked_ptr, k_addr));
            let mut lits = Lits::new();
            for n in [tag_test, ptr_test, raw, old_cmp, cur_cmp, ordered, ptr_eq] {
                lits.push(n, true);
            }
            // "Not this immediate tag" (the word may be a non-root pointer the GC kills).
            lits.push(tag_test, false);
            filter_lits(&ar, &mut lits, 1);
            assert_eq!(lits.v, alloc::vec![(tag_test, true), (old_cmp, true)]);
        }

        /// A word that cancelled an SSA value away (`x - x`) does not relate a condition on it; a
        /// word that still reads every value does.
        #[test]
        fn word_rule_needs_every_value_leaf_in_the_words() {
            let mut ar = Arena::new();
            let x = ar.val(0);
            let y = ar.val(1);
            let zero = ar.imm(0);
            let xx = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_SUB_I64, x, x));
            let xy = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_SUB_I64, x, y));
            let wxy = ar.intern(Node::Sub(x, y));
            let c0 = ar.intern(Node::I64C(0));
            assert!(!value_leaves_kept(&ar, xx, c0, zero, zero));
            assert!(value_leaves_kept(&ar, xy, c0, wxy, zero));
            // A value read by neither word is missing.
            assert!(!value_leaves_kept(&ar, xy, c0, x, zero));
        }

        /// The word-side walk stops at a value node (`Op` / `Fails`), like Lean `Live.Kid`: a
        /// value leaf under an `Op` inside a word is not read by the word.
        #[test]
        fn word_walk_stops_at_value_nodes() {
            let mut ar = Arena::new();
            let x = ar.val(0);
            let y = ar.val(1);
            let op = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_SUB_I64, x, y));
            let w = ar.intern(Node::Add(op, x));
            let mut out: Vec<u32> = Vec::new();
            assert!(crate::certcheck_word::collect_nodes(&ar, w, NONE, false, &mut out));
            assert!(contains_u32(&out, op) && contains_u32(&out, x) && !contains_u32(&out, y));
            let fails = ar.intern(Node::Fails(crate::ssa_sym::ssa::OP_SUB_I64, y, y));
            let mut out2: Vec<u32> = Vec::new();
            assert!(crate::certcheck_word::collect_nodes(&ar, fails, NONE, false, &mut out2));
            assert!(!contains_u32(&out2, y));
        }

        /// `W_EXACT_EQ_IMM` relates `=:=` to word equality only against an immediate constant; a
        /// pointer-tagged constant is refused.
        #[test]
        fn exact_eq_imm_needs_an_immediate_constant() {
            let mut ar = Arena::new();
            let a = ar.val(0);
            let imm = ar.imm(0x1003);
            let ptr = ar.imm(0x1002);
            let lit_imm = ar.intern(Node::SetCC(cond_code(Cond::Eq), a, imm));
            let lit_ptr = ar.intern(Node::SetCC(cond_code(Cond::Eq), a, ptr));
            assert!(exact_eq_imm_rule(&mut ar, OP_CMP, a, imm, lit_imm, true, true));
            assert!(!exact_eq_imm_rule(&mut ar, OP_CMP, a, ptr, lit_ptr, true, true));
            assert!(!exact_eq_imm_rule(&mut ar, OP_CMP, a, ptr, lit_ptr, false, false));
        }

        /// Only a tag literal asserting equality survives an epoch boundary: `Eq` false ("not
        /// this immediate") is dropped, `Ne` false (the same equality) is kept.
        #[test]
        fn filter_lits_keeps_only_equality_tag_literals() {
            let mut ar = Arena::new();
            let v = ar.val(0);
            let k3 = ar.imm(3);
            let m = ar.intern(Node::And(v, k3));
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), m, k3));
            let ne = ar.intern(Node::SetCC(cond_code(Cond::Ne), m, k3));
            let mut lits = Lits::new();
            lits.push(eq, false);
            lits.push(ne, false);
            lits.push(eq, true);
            lits.push(ne, true);
            filter_lits(&ar, &mut lits, 1);
            assert_eq!(lits.v, alloc::vec![(ne, false), (eq, true)]);
        }

        /// A word premise must be a literal of the decision's epoch: one taken before a
        /// collection is refused (NODE-ID 4).
        #[test]
        fn premises_are_of_the_decision_epoch() {
            let f = max_fn();
            let mut ar = Arena::new();
            let v = ar.val(0);
            let k3 = ar.imm(3);
            let m = ar.intern(Node::And(v, k3));
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), m, k3));
            let ps = P {
                env: alloc::vec![NONE; f.val_types.len()],
                readable: alloc::vec![true; f.val_types.len()],
                lits: Lits::new(),
                lit_at: alloc::vec![(4, eq, true, 0), (9, eq, true, 1)],
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 1,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                bar_res: Vec::new(),
                decided: Vec::new(),
                facts: Vec::new(),
            };
            let mut x = px(Vec::new());
            x.word_premises = alloc::vec![
                WordPremise::TgtLit { step: 4, polarity: true },
                WordPremise::TgtLit { step: 9, polarity: true },
            ];
            assert!(premises(&ps, &x, 0, 1, 0).is_some());
            assert!(premises(&ps, &x, 0, 1, 1).is_none());
            assert!(premises(&ps, &x, 1, 1, 1).is_some());
            assert!(premises(&ps, &x, 0, 2, 1).is_none());
        }

        /// An arena that has overflowed (`MAX_NODES`) makes the src row walk refuse at the row,
        /// not only `check_mach` after the whole walk.
        #[test]
        fn src_row_refuses_on_overflowed_arena() {
            let f = max_fn();
            let mut ar = Arena::new();
            let mut ps = P {
                env: alloc::vec![NONE; f.val_types.len()],
                readable: alloc::vec![true; f.val_types.len()],
                lits: Lits::new(),
                lit_at: Vec::new(),
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 0,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                bar_res: Vec::new(),
                decided: Vec::new(),
                facts: Vec::new(),
            };
            ps.env[0] = ar.val(0);
            ps.env[1] = ar.val(1);
            let px = px(Vec::new());
            let mut work = 0u64;
            ar.overflow = true;
            let out = src_row(&mut ar, &f, &px, &mut ps, 0, 0, false, &mut work);
            assert!(matches!(out, RowOut::Bad(REJECT_SIZE)));
        }

        #[test]
        fn rejects_overflowed_arena() {
            let f = max_fn();
            let mut ar = Arena::new();
            let seg = max_seg(&mut ar, false);
            ar.overflow = true;
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &max_cert(W_I64_CMP), &abi()), REJECT_SIZE);
        }

        #[test]
        fn entry_ok_refuses_entry_word_elsewhere() {
            let f = max_fn();
            let ew = LocMeaning::EntryWord { reg: 3 };
            let at = |l: MachLoc| contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1)), (l, ew.clone())]);
            assert!(entry_ok(&f, &at(MachLoc::Reg(3)), &abi()));
            assert!(!entry_ok(&f, &at(MachLoc::Reg(5)), &abi()));
            assert!(!entry_ok(&f, &at(MachLoc::Slot(-8)), &abi()));
            assert!(!entry_ok(&f, &at(MachLoc::CtxWord(0)), &abi()));
            let wide = contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1)), (MachLoc::Reg(259), LocMeaning::EntryWord { reg: 259 })]);
            assert!(!entry_ok(&f, &wide, &abi()));
            // `Csr(r as u8)`: 255 is the largest register with its own entry word, 256 wraps.
            let at_r = |r: u32| contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1)), (MachLoc::Reg(r), LocMeaning::EntryWord { reg: r })]);
            assert!(entry_ok(&f, &at_r(255), &abi()));
            assert!(!entry_ok(&f, &at_r(256), &abi()));
        }

        #[test]
        fn rejects_wrong_rule_and_wrong_entry() {
            let f = max_fn();
            let mut ar = Arena::new();
            let seg = max_seg(&mut ar, false);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &max_cert(W_TERM_ORDER), &abi()), CC_DECIDE);
            let swapped = Abi { arg_locs: alloc::vec![MachLoc::Reg(1), MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &max_cert(W_I64_CMP), &swapped), CC_ENTRY);
        }

        /// `raise error, r0`: the function raises class `EXC` with the reason in its argument.
        fn raise_fn() -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: Vec::new(),
                term: SsaTerm::Raise { class: 1, reason: ValId(0) },
            };
            func(alloc::vec![b0], alloc::vec![ValType::Term])
        }

        /// `mov rsi, class; mov rdx, r0; call raise`: the runtime raise with `(class, reason)`.
        fn raise_seg(ar: &mut Arena, class: u64, reason_reg: u32) -> Segment {
            let k = ar.imm(class);
            let r0 = ar.intern(in_reg(reason_reg));
            let c = ar.intern(in_reg(6));
            let r = ar.intern(in_reg(2));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(6), val: k }], 1),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(2), val: r0 }], 2),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Raise { class: c, reason: r })],
            }
        }

        fn raise_cert() -> Cert {
            let path = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![px(Vec::new())],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn target_paths_must_cover_every_arm() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = atom_test_fn(crate::ssa::TypeTest::Atom);
            // Only the `then` arm of the target branch listed: the `else` arm is unchecked.
            let mut ar = Arena::new();
            let seg = atom_test_seg(&mut ar);
            let mut half = atom_cert();
            half.cut.paths = alloc::vec![half.cut.paths[0].clone()];
            half.paths = alloc::vec![half.paths[0].clone()];
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &half, &one), CC_COVER);
            // The same arms twice.
            let mut ar2 = Arena::new();
            let seg2 = atom_test_seg(&mut ar2);
            let mut dup = atom_cert();
            dup.cut.paths[1] = dup.cut.paths[0].clone();
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), core::slice::from_ref(&seg2), &dup, &one), CC_COVER);
            // Arms that stop short of an end.
            let mut ar3 = Arena::new();
            let seg3 = atom_test_seg(&mut ar3);
            let mut short = atom_cert();
            short.cut.paths[0].g_arms = Vec::new();
            assert_ne!(check_mach(&mut ar3, &f, &any_facts(&f), core::slice::from_ref(&seg3), &short, &one), VALID);
            // A call with an exception handler: refused (the handler edge is not walked).
            let mut ar5 = Arena::new();
            let mut seg5 = atom_test_seg(&mut ar5);
            assert_eq!(tgt_cover(core::slice::from_ref(&seg5), &atom_cert()), VALID);
            seg5.steps[0].kind = StepKind::Barrier { op: 0, imm: Vec::new(), args: Vec::new(), roots: Vec::new() };
            seg5.steps[0].writes = Vec::new();
            seg5.steps[0].exit = 7;
            assert_eq!(tgt_cover(core::slice::from_ref(&seg5), &atom_cert()), CC_COVER);
            // The listed paths alone pass `check_mach_listed` (not a verdict).
            let mut ar4 = Arena::new();
            let seg4 = atom_test_seg(&mut ar4);
            let mut half4 = atom_cert();
            half4.cut.paths = alloc::vec![half4.cut.paths[0].clone()];
            half4.paths = alloc::vec![half4.paths[0].clone()];
            assert_eq!(check_mach_listed(&mut ar4, &f, &any_facts(&f), core::slice::from_ref(&seg4), &half4, &one), VALID);
        }

        #[test]
        fn raise_matches_class_and_reason() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = raise_fn();
            let mut ar = Arena::new();
            let seg = raise_seg(&mut ar, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &raise_cert(), &one), VALID);
            // Another class, or another reason word: rejected.
            let mut ar2 = Arena::new();
            let wrong_class = raise_seg(&mut ar2, 2, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[wrong_class], &raise_cert(), &one), CC_END);
            let mut ar3 = Arena::new();
            let wrong_reason = raise_seg(&mut ar3, 1, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[wrong_reason], &raise_cert(), &one), CC_END);
            // A raise has one arm: a certificate naming arm 1 of it is malformed.
            let mut c = raise_cert();
            c.cut.paths[0].f_arms = alloc::vec![1];
            let mut ar4 = Arena::new();
            let seg4 = raise_seg(&mut ar4, 1, 0);
            assert_eq!(check_mach(&mut ar4, &f, &any_facts(&f), &[seg4], &c, &one), CC_FORMAT);
        }

        /// A raise ends the path like a return: a certificate decision or pair left unused at
        /// it is a sync error.
        #[test]
        fn raise_leaves_nothing_unused() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = raise_fn();
            let dec = Decision::FromTgtWord { step: 0, rule: W_I64_CMP, first: 0, count: 0 };
            let mut c = raise_cert();
            c.paths[0].decisions.push(dec);
            let mut ar = Arena::new();
            let seg = raise_seg(&mut ar, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &[seg], &c, &one), CC_SYNC);
            let mut c = raise_cert();
            c.paths[0].pairs.push((0, 0));
            let mut ar = Arena::new();
            let seg = raise_seg(&mut ar, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &[seg], &c, &one), CC_SYNC);
        }

        /// A fallible src row (`UnboxI64`) runs as not failing only by a decision that
        /// justifies it: with no target literal to justify it (a straight `ret r0`), every
        /// decision is refused, and so is a missing one.
        #[test]
        fn an_unjustified_fallible_row_is_refused() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::UnboxI64 { dst: ValId(1), src: ValId(0), fail: BlockId(1) }],
                term: SsaTerm::Return(alloc::vec![ValId(0)]),
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::Term, ValType::I64]);
            let seg = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] }
            };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let cert = |decisions: Vec<Decision>| Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![1], end: PathEnd::Exit }],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![px(decisions)],
                cut_rank: alloc::vec![0],
            };
            let decs = [
                alloc::vec![Decision::Const],
                alloc::vec![Decision::FromTgtWord { step: 0, rule: crate::certcheck_word::W_UNBOX, first: 0, count: 0 }],
                alloc::vec![Decision::Derive { step: 0, first: 0, count: 0 }],
                Vec::new(),
            ];
            for d in decs {
                let mut ar = Arena::new();
                let s0 = seg(&mut ar);
                assert_eq!(check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &[s0], &cert(d.clone()), &one), CC_DECIDE, "{d:?}");
            }
        }

        /// A tail call ends a path when the target tail-calls the same function with the same
        /// argument words: another callee or other arguments are refused.
        #[test]
        fn tail_calls_match_callee_and_arguments() {
            let two = Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: Vec::new(), term: SsaTerm::TailCallDirect { callee: FuncId(3), args: alloc::vec![ValId(1), ValId(0)] } };
            let f = func(alloc::vec![b0], alloc::vec![ValType::I64, ValType::I64]);
            let seg = |ar: &mut Arena, callee: u32, swap: bool| {
                let (r0, r1) = (ar.intern(in_reg(0)), ar.intern(in_reg(1)));
                let args = if swap { alloc::vec![r1, r0] } else { alloc::vec![r0, r1] };
                Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::TailCall { callee: Callee::Direct(callee), imm: Vec::new(), args })] }
            };
            let cert = || Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Exit }],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(Vec::new())],
                cut_rank: alloc::vec![0],
            };
            let run = |callee: u32, swap: bool| {
                let mut ar = Arena::new();
                let s0 = seg(&mut ar, callee, swap);
                check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &[s0], &cert(), &two)
            };
            assert_eq!(run(3, true), VALID);
            assert_eq!(run(4, true), CC_END);
            assert_eq!(run(3, false), CC_END);
            assert_eq!(run(4, false), CC_END);
        }

        /// The src side of a path ending at a cut must reach the cut's own block: `b0` jumps to
        /// `b2`, the target edge goes to cut `(1, 1)`, the certificate claims block 1.
        #[test]
        fn the_src_end_block_is_the_cuts() {
            let mk = |target: u32| {
                let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: Vec::new(), term: SsaTerm::Jump { target: BlockId(target), args: alloc::vec![ValId(0), ValId(1)] } };
                let b1 = SsaBlock { id: BlockId(1), params: alloc::vec![ValId(2), ValId(3)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(2)]) };
                let b2 = SsaBlock { id: BlockId(2), params: alloc::vec![ValId(4), ValId(5)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(4)]) };
                func(alloc::vec![b0, b1, b2], alloc::vec![ValType::I64; 6])
            };
            let segs = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let s0 = Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Edge { block: 1, args: alloc::vec![r0, r1] })] };
                let s1 = Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] };
                alloc::vec![s0, s1]
            };
            let cert = || Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0), (1, 1)],
                    paths: alloc::vec![
                        PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(1) },
                        PathCert { g_blocks: alloc::vec![1], g_arms: Vec::new(), f_blocks: alloc::vec![1], f_arms: alloc::vec![0], end: PathEnd::Exit },
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }, CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![
                    contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))]),
                    contract(alloc::vec![(MachLoc::Reg(0), val(2)), (MachLoc::Reg(1), val(3))]),
                ],
                paths: alloc::vec![px(Vec::new()), px(Vec::new())],
                cut_rank: alloc::vec![1, 0],
            };
            let run = |target: u32| {
                let mut ar = Arena::new();
                let ss = segs(&mut ar);
                check_mach(&mut ar, &mk(target), &alloc::vec![crate::witness::ValFact::Any; mk(target).val_types.len()], &ss, &cert(), &abi())
            };
            assert_eq!(run(1), VALID);
            assert_ne!(run(2), VALID);
        }

        /// Target coverage with nested branches: arms `[0, 0]`, `[0, 1]`, `[1]`. A certificate
        /// listing `[0, 0]` and `[1]` leaves `[0, 1]` unchecked: refused before any path is
        /// walked; with all three listed, coverage passes (whatever the paths then say).
        #[test]
        fn nested_target_arms_must_all_be_covered() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = atom_test_fn(crate::ssa::TypeTest::Atom);
            let mut ar = Arena::new();
            let r0 = ar.intern(in_reg(0));
            let k = ar.imm(5);
            let cmp = ar.intern(Node::Sub(r0, k));
            let fl = ar.intern(in_flags());
            let cond = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            let seg = Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                    st(StepKind::Branch { cond, then_step: 2, else_step: 6 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 3),
                    st(StepKind::Branch { cond, then_step: 4, else_step: 5 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(4, SegEnd::Return { vals: alloc::vec![r0] }), (5, SegEnd::Return { vals: alloc::vec![r0] }), (6, SegEnd::Return { vals: alloc::vec![r0] })],
            };
            let cert = |arms: Vec<Vec<u32>>| {
                let mut c = atom_cert();
                let path = |g: Vec<u32>| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, 1], f_arms: alloc::vec![0, 0], end: PathEnd::Exit };
                c.cut.paths = arms.iter().map(|a| path(a.clone())).collect();
                c.paths = arms.iter().map(|_| px(Vec::new())).collect();
                c
            };
            let segs = core::slice::from_ref(&seg);
            assert_eq!(tgt_cover(segs, &cert(alloc::vec![alloc::vec![0, 0], alloc::vec![1]])), CC_COVER);
            assert_eq!(tgt_cover(segs, &cert(alloc::vec![alloc::vec![0, 1], alloc::vec![1]])), CC_COVER);
            assert_eq!(tgt_cover(segs, &cert(alloc::vec![alloc::vec![0, 0], alloc::vec![0, 1]])), CC_COVER);
            assert_eq!(tgt_cover(segs, &cert(alloc::vec![alloc::vec![0, 0], alloc::vec![0, 1], alloc::vec![1], alloc::vec![1]])), CC_COVER);
            assert_eq!(tgt_cover(segs, &cert(alloc::vec![alloc::vec![0, 0], alloc::vec![0, 1], alloc::vec![1]])), VALID);
            assert_eq!(tgt_cover(segs, &cert(alloc::vec![alloc::vec![1], alloc::vec![0, 1], alloc::vec![0, 0]])), VALID);
            let _ = (&f, &one, &mut ar);
        }

        /// `W_TYPE_SET` for binaries: the match-context flag only matters for a sub binary, the
        /// size only for heap and sub binaries; masked payload words need their own mask; a
        /// header premise must be about this word's header and say equal.
        #[test]
        fn binary_rule_reads_each_field_for_its_subtag() {
            use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUBTAG_MASK, HDR_SUB_BIN};
            let mut ar = Arena::new();
            let eqc = cond_code(Cond::Eq);
            let w = ar.val(1);
            let v = ar.val(2);
            let at = |ar: &mut Arena, b: u32, off: i64| {
                let k = ar.imm(off as u64);
                let a = ar.add(b, k, false);
                ar.intern(Node::Load(a, 0))
            };
            let k3 = ar.imm(3);
            let tag = ar.alu(AluOp::And, w, k3);
            let two = ar.imm(2);
            let boxed = ar.intern(Node::SetCC(eqc, tag, two));
            let hw = at(&mut ar, w, -2);
            let sm = ar.imm(HDR_SUBTAG_MASK);
            let hs = ar.alu(AluOp::And, hw, sm);
            let hdr = |ar: &mut Arena, sub: u64| {
                let k = ar.imm(sub);
                ar.intern(Node::SetCC(eqc, hs, k))
            };
            let fw = at(&mut ar, w, 14);
            let fsh = ar.intern(Node::Shift(shift_code(crate::mach::ShiftOp::Shr), fw, 62));
            let one_k = ar.imm(1);
            let fm = ar.alu(AluOp::And, fsh, one_k);
            let z = ar.imm(0);
            let flag_zero = ar.intern(Node::SetCC(eqc, fm, z));
            let sw = at(&mut ar, w, 6);
            let k7 = ar.imm(7);
            let sz = ar.alu(AluOp::And, sw, k7);
            let size_whole = ar.intern(Node::SetCC(eqc, sz, z));
            let lits = |xs: &[(u32, bool)]| {
                let mut l = Lits::new();
                for &(n, p) in xs {
                    l.push(n, p);
                }
                l
            };
            let heap = hdr(&mut ar, HDR_HEAP_BIN);
            let refc = hdr(&mut ar, HDR_REFC_BIN);
            let sub = hdr(&mut ar, HDR_SUB_BIN);
            // A heap binary with bit 62 of `[w + 14]` set is still a bitstring.
            let l = lits(&[(boxed, true), (heap, true), (flag_zero, false)]);
            assert!(!binary_rule(&mut ar, &l, false, w, false, 0));
            assert!(binary_rule(&mut ar, &l, false, w, true, 0));
            // A sub binary with the flag set is a match context: no bitstring.
            let l = lits(&[(boxed, true), (sub, true), (flag_zero, false)]);
            assert!(binary_rule(&mut ar, &l, false, w, false, 0));
            assert!(!binary_rule(&mut ar, &l, false, w, true, 0));
            // A refc binary with an odd `[w + 6]` is still a binary; a heap binary is not.
            let l = lits(&[(boxed, true), (refc, true), (size_whole, false)]);
            assert!(!binary_rule(&mut ar, &l, true, w, false, 0));
            assert!(binary_rule(&mut ar, &l, true, w, true, 0));
            let l = lits(&[(boxed, true), (heap, true), (size_whole, false)]);
            assert!(binary_rule(&mut ar, &l, true, w, false, 0));
            assert!(!binary_rule(&mut ar, &l, true, w, true, 0));
            // Without the boxed premise nothing about the header counts.
            let l = lits(&[(heap, true), (size_whole, true)]);
            assert!(!binary_rule(&mut ar, &l, true, w, true, 0));
            // `masked_word`: the mask itself must match, in either operand order.
            let sz3 = ar.alu(AluOp::And, sw, k3);
            assert!(masked_word(&ar, sz, w, 6, 0, 7, 0));
            let sz_rev = ar.intern(Node::And(k7, sw));
            assert!(masked_word(&ar, sz_rev, w, 6, 0, 7, 0));
            assert!(!masked_word(&ar, sz3, w, 6, 0, 7, 0));
            let both = ar.intern(Node::And(k3, k7));
            assert!(!masked_word(&ar, both, w, 6, 0, 7, 0));
            assert!(!masked_word(&ar, sz, v, 6, 0, 7, 0));
            assert!(!masked_word(&ar, sz, w, 14, 0, 7, 0));
            assert!(masked_word(&ar, fm, w, 14, 62, 1, 0));
            assert!(!masked_word(&ar, fm, w, 14, 61, 1, 0));
            // `pre_header_is`: this word's header, equal, that value.
            let h2 = crate::abi::make_header(crate::abi::HDR_TUPLE, 2);
            let k_h2 = ar.imm(h2);
            let eq_h2 = ar.intern(Node::SetCC(eqc, hw, k_h2));
            let hv = at(&mut ar, v, -2);
            let eq_v = ar.intern(Node::SetCC(eqc, hv, k_h2));
            let ne_h2 = ar.intern(Node::SetCC(cond_code(Cond::Ne), hw, k_h2));
            assert!(pre_header_is(&mut ar, &lits(&[(eq_h2, true)]), w, h2, 0));
            assert!(!pre_header_is(&mut ar, &lits(&[(eq_h2, true)]), w, h2 + 64, 0));
            assert!(!pre_header_is(&mut ar, &lits(&[(eq_h2, false)]), w, h2, 0));
            assert!(!pre_header_is(&mut ar, &lits(&[(eq_v, true)]), w, h2, 0));
            assert!(!pre_header_is(&mut ar, &lits(&[(ne_h2, true)]), w, h2, 0));
            assert!(pre_header_is(&mut ar, &lits(&[(ne_h2, false)]), w, h2, 0));
            assert!(!pre_header_is(&mut ar, &lits(&[(eq_h2, true)]), w, h2, 1));
        }

        /// The heap region is for `Term` values only: `p` boxed (a target tag test), a write to
        /// its header word `[p - 2]` is apart from the stack slot `[SpEntry - 8]`, so the slot
        /// still reads back `v`. With `p` an `I64` lane value the same write may alias the slot.
        #[test]
        fn only_term_values_point_into_the_heap() {
            let mk = |lane: ValType| {
                let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(1)]) };
                func(alloc::vec![b0], alloc::vec![lane, ValType::Term])
            };
            let seg = |ar: &mut Arena| {
                let (r0, r1, r2) = (ar.intern(in_reg(0)), ar.intern(in_reg(1)), ar.intern(in_reg(2)));
                let k3 = ar.imm(3);
                let t = ar.intern(Node::And(r0, k3));
                let two = ar.imm(2);
                let cmp = ar.intern(Node::Sub(t, two));
                let fl = ar.intern(in_flags());
                let cond = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                let sp = ar.intern(Node::SpEntry);
                let m8 = ar.imm((-8i64) as u64);
                let slot = ar.add(sp, m8, false);
                let m2 = ar.imm((-2i64) as u64);
                let hdr = ar.add(r0, m2, false);
                let z = ar.imm(0);
                let back = ar.intern(in_mem(slot, 8));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                        st(StepKind::Branch { cond, then_step: 2, else_step: 6 }, Vec::new(), NONE),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: slot, width: 8 }, val: r1 }], 3),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: hdr, width: 8 }, val: z }], 4),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(2), val: back }], 5),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(5, SegEnd::Return { vals: alloc::vec![r2] }), (6, SegEnd::Return { vals: alloc::vec![r1] })],
                }
            };
            let cert = |lane: u8| {
                let path = |arm: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Exit };
                let m0 = LocMeaning::Val { lane, e: ValExpr::Val(0) };
                let m1 = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(1) };
                Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0)],
                        paths: alloc::vec![path(0), path(1)],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), m0), (MachLoc::Reg(1), m1)])],
                    paths: alloc::vec![px(Vec::new()), px(Vec::new())],
                    cut_rank: alloc::vec![0],
                }
            };
            let abi2 = Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 64, stack_hi: 0 };
            let mut ar = Arena::new();
            let s0 = seg(&mut ar);
            assert_eq!(check_mach(&mut ar, &mk(ValType::Term), &alloc::vec![crate::witness::ValFact::Any; mk(ValType::Term).val_types.len()], &[s0], &cert(crate::certfmt::LANE_TERM), &abi2), VALID);
            let mut ar = Arena::new();
            let s0 = seg(&mut ar);
            assert_ne!(check_mach(&mut ar, &mk(ValType::I64), &alloc::vec![crate::witness::ValFact::Any; mk(ValType::I64).val_types.len()], &[s0], &cert(crate::certfmt::LANE_I64), &abi2), VALID);
        }

        fn atom_test_fn(test: crate::ssa::TypeTest) -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(1)], op: crate::ssa::PrimOp::TypeTest(test), args: alloc::vec![ValId(0)], fail: None }],
                term: SsaTerm::Branch { cond: ValId(1), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable };
            func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Bool])
        }

        /// `and t, r0, 63; cmp t, 0x0B; jne L; ret r0; L: ud2`.
        fn atom_test_seg(ar: &mut Arena) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let m = ar.imm(0x3F);
            let t = ar.intern(Node::And(r0, m));
            let tag = ar.imm(0x0B);
            let cmp = ar.intern(Node::Sub(t, tag));
            let fl = ar.intern(in_flags());
            let cond = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                    st(StepKind::Branch { cond, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Unreachable)],
            }
        }

        fn atom_cert() -> Cert {
            let d = Decision::FromTgtWord { step: 1, rule: W_TYPE_SET, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            }
        }

        /// `switch x { a5 -> B1; a6 -> B2; _ -> B3 }`, every arm returning `x`.
        fn switch_fn(kind: crate::ssa::SwitchKind) -> SsaFunction {
            use crate::ssa::{SwitchCase, SwitchKey};
            let ret = |i: u32| SsaBlock { id: BlockId(i), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: Vec::new(),
                term: SsaTerm::Switch {
                    val: ValId(0),
                    kind,
                    cases: alloc::vec![
                        SwitchCase { key: SwitchKey::Atom(5), target: BlockId(1), args: Vec::new() },
                        SwitchCase { key: SwitchKey::Atom(6), target: BlockId(2), args: Vec::new() },
                    ],
                    default: BlockId(3),
                    default_args: Vec::new(),
                },
            };
            func(alloc::vec![b0, ret(1), ret(2), ret(3)], alloc::vec![ValType::Term])
        }

        /// `cmp r0, k1; je L1; cmp r0, k2; je L2; ret r0` (each arm returns r0).
        fn switch_seg(ar: &mut Arena, k1: u64, k2: u64) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            let a = ar.imm(k1);
            let b = ar.imm(k2);
            let c1 = ar.intern(Node::Sub(r0, a));
            let c2 = ar.intern(Node::Sub(r0, b));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 4),
                    st(StepKind::Branch { cond: eq, then_step: 5, else_step: 6 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![
                    (2, SegEnd::Return { vals: alloc::vec![r0] }),
                    (5, SegEnd::Return { vals: alloc::vec![r0] }),
                    (6, SegEnd::Return { vals: alloc::vec![r0] }),
                ],
            }
        }

        fn switch_cert() -> Cert {
            let d = |step: u32| Decision::FromTgtWord { step, rule: W_EXACT_EQ_IMM, first: 0, count: 0 };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(alloc::vec![0], 0, 1), path(alloc::vec![1, 0], 1, 2), path(alloc::vec![1, 1], 2, 3)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![px(alloc::vec![d(1)]), px(alloc::vec![d(1), d(4)]), px(alloc::vec![d(1), d(4)])],
                cut_rank: alloc::vec![0],
            }
        }

        /// A switch's decided compares enter source 3 with their polarity: in the `a5` arm a
        /// second switch on the same value takes `a5` by derivation alone (and the `a6` arm
        /// only `a6`, its `a5` compare being false).
        #[test]
        fn switch_decisions_keep_their_polarity() {
            use crate::abi::TAG_ATOM;
            use crate::ssa::{SwitchCase, SwitchKey};
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let sw = |id: u32, t1: u32, t2: u32, d: u32| SsaBlock {
                id: BlockId(id),
                params: if id == 0 { alloc::vec![ValId(0)] } else { Vec::new() },
                instrs: Vec::new(),
                term: SsaTerm::Switch {
                    val: ValId(0),
                    kind: crate::ssa::SwitchKind::Exact,
                    cases: alloc::vec![
                        SwitchCase { key: SwitchKey::Atom(5), target: BlockId(t1), args: Vec::new() },
                        SwitchCase { key: SwitchKey::Atom(6), target: BlockId(t2), args: Vec::new() },
                    ],
                    default: BlockId(d),
                    default_args: Vec::new(),
                },
            };
            let ret = |i: u32| SsaBlock { id: BlockId(i), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            // b0: switch x {a5 -> b1; a6 -> b2; _ -> b3}; b1: switch x {a5 -> b4; a6 -> b5; _ -> b6}.
            let f = func(alloc::vec![sw(0, 1, 2, 3), sw(1, 4, 5, 6), ret(2), ret(3), ret(4), ret(5), ret(6)], alloc::vec![ValType::Term]);
            let d = |step: u32| Decision::FromTgtWord { step, rule: W_EXACT_EQ_IMM, first: 0, count: 0 };
            let src3 = Decision::Derive { step: 1, first: 0, count: 0 };
            let cert = |inner_arm: u32, inner_blk: u32| {
                let path = |g: Vec<u32>, fb: Vec<u32>, fa: Vec<u32>| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: fb, f_arms: fa, end: PathEnd::Exit };
                let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
                let inner = if inner_arm == 0 { alloc::vec![d(1), src3] } else { alloc::vec![d(1), src3, src3] };
                Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0)],
                        paths: alloc::vec![
                            path(alloc::vec![0], alloc::vec![0, 1, inner_blk], alloc::vec![0, inner_arm, 0]),
                            path(alloc::vec![1, 0], alloc::vec![0, 2], alloc::vec![1, 0]),
                            path(alloc::vec![1, 1], alloc::vec![0, 3], alloc::vec![2, 0]),
                        ],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                    paths: alloc::vec![px(inner), px(alloc::vec![d(1), d(4)]), px(alloc::vec![d(1), d(4)])],
                    cut_rank: alloc::vec![0],
                }
            };
            let (w5, w6) = ((5u64 << 6) | TAG_ATOM, (6u64 << 6) | TAG_ATOM);
            let run = |c: Cert| {
                let mut ar = Arena::new();
                let seg = switch_seg(&mut ar, w5, w6);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &c, &one)
            };
            assert_eq!(run(cert(0, 4)), VALID);
            // The inner switch's `a6` arm needs its `a5` compare false: source 3 says true.
            assert_eq!(run(cert(1, 5)), CC_DECIDE);
        }

        #[test]
        fn exact_switch_is_a_compare_chain() {
            use crate::abi::TAG_ATOM;
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let (w5, w6, w7) = ((5u64 << 6) | TAG_ATOM, (6u64 << 6) | TAG_ATOM, (7u64 << 6) | TAG_ATOM);
            let f = switch_fn(crate::ssa::SwitchKind::Exact);
            let mut ar = Arena::new();
            let seg = switch_seg(&mut ar, w5, w6);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &switch_cert(), &one), VALID);
            // The target tests another key: the arm (and the default) are not justified.
            let mut ar2 = Arena::new();
            let wrong = switch_seg(&mut ar2, w5, w7);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[wrong], &switch_cert(), &one), CC_DECIDE);
            // Arms swapped against the target's order of tests.
            let mut ar3 = Arena::new();
            let swapped = switch_seg(&mut ar3, w6, w5);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[swapped], &switch_cert(), &one), CC_DECIDE);
            // A tuple-arity switch is not related.
            let g = switch_fn(crate::ssa::SwitchKind::TupleArity);
            let mut ar4 = Arena::new();
            let seg4 = switch_seg(&mut ar4, w5, w6);
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg4], &switch_cert(), &one), CC_UNDEF);
            // An exact switch on a non-`Term` value is not related.
            let mut h = switch_fn(crate::ssa::SwitchKind::Exact);
            h.val_types[0] = ValType::I64;
            let mut ar5 = Arena::new();
            let seg5 = switch_seg(&mut ar5, w5, w6);
            assert_eq!(check_mach(&mut ar5, &h, &any_facts(&h), &[seg5], &switch_cert(), &one), CC_UNDEF);
        }

        /// The atom table of the BIF tests: `erlang:abs/1` resolves BIF first, `lists:reverse/1`
        /// does not (a call into another module).
        fn bif_abi() -> Abi {
            let mut names = Vec::new();
            for n in ["erlang", "abs", "lists", "reverse", "apply"] {
                names.push(String::from(n));
            }
            Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names, heap_reg: NONE, stack_lo: 0, stack_hi: 0 }
        }

        /// `f(x) -> m:n(x)` as a `TailCallBif` (`tail`) or as `y = CallBif m:n(x); return y`.
        fn bif_fn(m: u32, n: u32, tail: bool) -> SsaFunction {
            let (instrs, term) = if tail {
                (Vec::new(), SsaTerm::TailCallBif { mod_atom: m, fun_atom: n, args: alloc::vec![ValId(0)] })
            } else {
                (
                    alloc::vec![SsaInstr::CallBif { dst: ValId(1), mod_atom: m, fun_atom: n, args: alloc::vec![ValId(0)], exc: None }],
                    SsaTerm::Return(alloc::vec![ValId(1)]),
                )
            };
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0)], instrs, term };
            func(alloc::vec![b0], alloc::vec![ValType::Term, ValType::Term])
        }

        /// The target: one `B_CALL_BIF (m, n)` barrier on `arg_reg`, its result in r0, then `ret r0`.
        fn bif_seg(ar: &mut Arena, m: u64, n: u64, arg_reg: u32) -> Segment {
            let a = ar.intern(in_reg(arg_reg));
            let r0 = ar.intern(in_reg(0));
            let placeholder = ar.imm(0);
            let mut bar = st(
                StepKind::Barrier { op: B_CALL_BIF, imm: alloc::vec![m, n], args: alloc::vec![a], roots: Vec::new() },
                alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }, Write { loc: Loc::Flags, val: NONE }],
                1,
            );
            bar.exit = NONE;
            Segment {
                steps: alloc::vec![bar, st(StepKind::End, Vec::new(), NONE)],
                ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
            }
        }

        fn bif_cert() -> Cert {
            let path = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let mut p = px(Vec::new());
            p.pairs = alloc::vec![(0, 0)];
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![p],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn tail_bif_is_a_barrier_then_its_return() {
            let f = bif_fn(0, 1, true);
            let mut ar = Arena::new();
            let seg = bif_seg(&mut ar, 0, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &bif_cert(), &bif_abi()), VALID);
            // Another BIF name on the target, or another argument word: no pair.
            let mut ar2 = Arena::new();
            let other = bif_seg(&mut ar2, 0, 3, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[other], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar3 = Arena::new();
            let wrong_arg = bif_seg(&mut ar3, 0, 1, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[wrong_arg], &bif_cert(), &bif_abi()), CC_SYNC);
            // A tail call to a name that does not resolve BIF first (`lists:reverse/1`), or one the
            // atom table does not name: unrelated, even against a matching barrier.
            let g = bif_fn(2, 3, true);
            let mut ar4 = Arena::new();
            let seg4 = bif_seg(&mut ar4, 2, 3, 0);
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg4], &bif_cert(), &bif_abi()), CC_UNDEF);
            let no_names = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let mut ar5 = Arena::new();
            let seg5 = bif_seg(&mut ar5, 0, 1, 0);
            assert_eq!(check_mach(&mut ar5, &f, &any_facts(&f), &[seg5], &bif_cert(), &no_names), CC_UNDEF);
            // The target returns something other than the barrier's result.
            let mut ar6 = Arena::new();
            let mut seg6 = bif_seg(&mut ar6, 0, 1, 0);
            let r1 = ar6.intern(in_reg(1));
            seg6.ends = alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r1] })];
            assert_eq!(check_mach(&mut ar6, &f, &any_facts(&f), &[seg6], &bif_cert(), &bif_abi()), CC_END);
        }

        /// `bif_seg` with a GC (`r0` its only root) between the barrier and the return.
        fn bif_gc_seg(ar: &mut Arena) -> Segment {
            let mut s = bif_seg(ar, 0, 1, 0);
            let r0 = ar.intern(in_reg(0));
            s.steps[0].next = 1;
            s.steps.insert(1, st(StepKind::Gc { sp: 0, roots: alloc::vec![Loc::Reg(0)], kept: Vec::new(), room: 0 }, Vec::new(), 2));
            s.ends = alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] })];
            s
        }

        #[test]
        fn barrier_result_survives_a_gc_as_its_value() {
            // `y = abs(x)`, a GC with `y` live in `r0`, `return y`: the result is `Val(y)`, which
            // the GC keeps (the returned value's representation in the moved heap).
            let f = bif_fn(0, 1, false);
            let mut ar = Arena::new();
            let seg = bif_gc_seg(&mut ar);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &bif_cert(), &bif_abi()), VALID);
            // The same row paired twice would name `y` twice: refused.
            let mut c = bif_cert();
            c.paths[0].pairs = alloc::vec![(0, 0), (0, 0)];
            let mut ar2 = Arena::new();
            let seg2 = bif_gc_seg(&mut ar2);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &c, &bif_abi()), CC_SYNC);
        }

        /// `W_TERM_ORDER`: term `<` (`OP_CMP + 4`) / `>=` (`OP_CMP + 5`) of two smalls is the
        /// signed word order; `>=` holds exactly when the word `<` does not. Any other op, a
        /// missing or non-small operand, or a literal of the wrong polarity is refused.
        #[test]
        fn term_order_rule_is_signed_order_of_smalls() {
            let mut ar = Arena::new();
            let mut pre = Lits::new();
            fix_lit(&mut ar, 1, &mut pre);
            let wa = ar.val(1);
            let wb = ar.imm(0x2F);
            let big = ar.val(2);
            let boxed = ar.imm(0x10);
            let lt = ar.intern(Node::SetCC(cond_code(Cond::Lt), wa, wb));
            let lt_op = OP_CMP + 4;
            let ge_op = OP_CMP + 5;
            let cases: [(u16, u32, bool, bool, bool); 10] = [
                (lt_op, wb, true, true, true),
                (lt_op, wb, true, false, false),
                (lt_op, wb, false, false, true),
                (ge_op, wb, true, false, true),
                (ge_op, wb, true, true, false),
                (ge_op, wb, false, true, true),
                (OP_CMP, wb, true, true, false),
                (OP_CMP + 6, wb, true, true, false),
                (lt_op, NONE, true, true, false),
                (lt_op, boxed, true, true, false),
            ];
            let mut i = 0;
            while i < cases.len() {
                let (op, b, pol, holds, want) = cases[i];
                assert_eq!(term_order_rule(&mut ar, &pre, op, wa, b, lt, pol, holds), want, "case {}", i);
                i += 1;
            }
            let lt2 = ar.intern(Node::SetCC(cond_code(Cond::Lt), big, wb));
            assert!(!term_order_rule(&mut ar, &pre, lt_op, big, wb, lt2, true, true));
        }

        /// `W_EXACT_EQ_IMM`: `=:=` (`OP_CMP`) / `=/=` (`OP_CMP + 1`) against an immediate constant
        /// word is word equality (`=/=` holds when the words differ); a pointer-tagged constant,
        /// no constant, or another op is refused. `W_TERM_EQ_FAST`: equal words decide the
        /// four equality ops (`OP_CMP ..= OP_CMP + 3`) only.
        #[test]
        fn exact_eq_imm_and_term_eq_fast_rules() {
            let mut ar = Arena::new();
            let wa = ar.val(1);
            let imm = ar.imm(0x3F);
            let ptr = ar.imm(0x12);
            let other = ar.val(2);
            let eqc = cond_code(Cond::Eq);
            let lit = ar.intern(Node::SetCC(eqc, wa, imm));
            let cases: [(u16, u32, bool, bool, bool); 8] = [
                (OP_CMP, imm, true, true, true),
                (OP_CMP, imm, true, false, false),
                (OP_CMP + 1, imm, true, false, true),
                (OP_CMP + 1, imm, true, true, false),
                (OP_CMP + 1, imm, false, true, true),
                (OP_CMP + 2, imm, true, true, false),
                (OP_CMP, NONE, true, true, false),
                (OP_CMP, other, true, true, false),
            ];
            let mut i = 0;
            while i < cases.len() {
                let (op, b, pol, holds, want) = cases[i];
                assert_eq!(exact_eq_imm_rule(&mut ar, op, wa, b, lit, pol, holds), want, "exact_eq_imm case {}", i);
                i += 1;
            }
            let lp = ar.intern(Node::SetCC(eqc, wa, ptr));
            assert!(!exact_eq_imm_rule(&mut ar, OP_CMP, wa, ptr, lp, true, true));
            // Equal words: `==` / `=:=` hold, `/=` / `=/=` do not; ops past the four refused.
            let lo = ar.intern(Node::SetCC(eqc, wa, other));
            let cases: [(u16, u32, bool, bool); 7] = [
                (OP_CMP, other, true, true),
                (OP_CMP + 2, other, true, true),
                (OP_CMP + 1, other, false, true),
                (OP_CMP + 3, other, false, true),
                (OP_CMP + 3, other, true, false),
                (OP_CMP + 4, other, true, false),
                (OP_CMP, NONE, true, false),
            ];
            let mut i = 0;
            while i < cases.len() {
                let (op, b, holds, want) = cases[i];
                assert_eq!(term_eq_fast_rule(&mut ar, op, wa, b, lo, true, holds), want, "term_eq_fast case {}", i);
                i += 1;
            }
            if OP_CMP > 0 {
                assert!(!term_eq_fast_rule(&mut ar, OP_CMP - 1, wa, other, lo, true, true));
            }
        }

        /// `word_rule` dispatch: each rule relates only its own ops (a `Fails` op is the op with
        /// bit 15 set) in its own direction. `W_I64_CMP`: the word compare; `W_TERM_CMP`: any of
        /// the runtime / small-order / immediate-equality / equal-words paths; `W_UNBOX`,
        /// `W_I64_ARITH`, `W_TERM_ADD`: only "does not fail", from a small / no-overflow fact.
        #[test]
        fn word_rule_relates_each_rule_to_its_ops() {
            use crate::certcheck_word::{W_I64_ARITH, W_TERM_ADD, W_UNBOX};
            use crate::ssa_sym::ssa::{OP_ADD_I64, OP_ADD_TERM, OP_EQ_I64, OP_LT_I64, OP_SUB_I64, OP_SUB_TERM, OP_UNBOX_I64};
            let mut ar = Arena::new();
            let ps = P {
                env: Vec::new(),
                readable: Vec::new(),
                lits: Lits::new(),
                lit_at: Vec::new(),
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 0,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                bar_res: Vec::new(),
                decided: Vec::new(),
                facts: Vec::new(),
            };
            let x = ar.val(1);
            let y = ar.val(2);
            let eqc = cond_code(Cond::Eq);
            let ltc = cond_code(Cond::Lt);
            let op = |ar: &mut Arena, o: u16, a: u32, b: u32| ar.intern(Node::Op(o, a, b));
            let fl = |ar: &mut Arena, o: u16, a: u32, b: u32| ar.intern(Node::Fails(o, a, b));
            let none = Lits::new();
            let wr = |ar: &mut Arena, pre: &Lits, rule: u16, cond: u32, holds: bool, lit: u32, pol: bool| {
                let mut w = 0u64;
                word_rule(ar, &ps, pre, rule, cond, holds, lit, pol, 0, &mut w)
            };
            // W_I64_CMP.
            let lit_eq = ar.intern(Node::SetCC(eqc, x, y));
            let lit_lt = ar.intern(Node::SetCC(ltc, x, y));
            let c_eq = op(&mut ar, OP_EQ_I64, x, y);
            let c_lt = op(&mut ar, OP_LT_I64, x, y);
            let c_sub = op(&mut ar, OP_SUB_I64, x, y);
            assert!(wr(&mut ar, &none, W_I64_CMP, c_eq, true, lit_eq, true));
            assert!(!wr(&mut ar, &none, W_I64_CMP, c_eq, false, lit_eq, true));
            assert!(wr(&mut ar, &none, W_I64_CMP, c_lt, true, lit_lt, true));
            assert!(!wr(&mut ar, &none, W_I64_CMP, c_lt, true, lit_eq, true));
            assert!(!wr(&mut ar, &none, W_I64_CMP, c_sub, true, lit_eq, true));
            // W_TERM_CMP: one path each.
            let mut smalls = Lits::new();
            fix_lit(&mut ar, 1, &mut smalls);
            fix_lit(&mut ar, 2, &mut smalls);
            let c_tlt = op(&mut ar, OP_CMP + 4, x, y);
            assert!(wr(&mut ar, &smalls, W_TERM_CMP, c_tlt, true, lit_lt, true));
            assert!(!wr(&mut ar, &none, W_TERM_CMP, c_tlt, true, lit_lt, true));
            let c_teq = op(&mut ar, OP_CMP, x, y);
            assert!(wr(&mut ar, &none, W_TERM_CMP, c_teq, true, lit_eq, true));
            let k = ar.intern(Node::Int(5));
            let mut w0 = 0u64;
            let wk = crate::certcheck_word::wexpand(&mut ar, &none, k, 0, &mut w0);
            assert_eq!(ar.imm_of(wk).map(|c| c & 3), Some(3));
            let lit_k = ar.intern(Node::SetCC(eqc, x, wk));
            let c_tk = op(&mut ar, OP_CMP, x, k);
            // `x =:= 5` false from "x's word is not 5's": only the immediate-equality path.
            assert!(wr(&mut ar, &none, W_TERM_CMP, c_tk, false, lit_k, false));
            assert!(!wr(&mut ar, &none, W_EXACT_EQ_IMM, c_tk, true, lit_k, false));
            // W_UNBOX: "does not fail" of a small only.
            let mut sx = Lits::new();
            fix_lit(&mut ar, 1, &mut sx);
            let c_unbox = fl(&mut ar, OP_UNBOX_I64, x, NONE);
            let o_unbox = op(&mut ar, OP_UNBOX_I64, x, NONE);
            let c_unbox_y = fl(&mut ar, OP_UNBOX_I64, y, NONE);
            assert!(wr(&mut ar, &sx, W_UNBOX, c_unbox, false, NONE, true));
            assert!(!wr(&mut ar, &sx, W_UNBOX, c_unbox, true, NONE, true));
            assert!(!wr(&mut ar, &sx, W_UNBOX, o_unbox, false, NONE, true));
            assert!(!wr(&mut ar, &sx, W_UNBOX, c_unbox_y, false, NONE, true));
            // W_I64_ARITH: no overflow of the add / sub.
            let kn = ar.imm(cond_code(Cond::NoOvf) as u64);
            let sum = ar.intern(Node::Add(x, y));
            let no_add = ar.intern(Node::Opaque(OPQ_FLAGS_COND, kn, sum));
            let no_sub = ar.intern(Node::SetCC(cond_code(Cond::NoOvf), x, y));
            let mut nov = Lits::new();
            nov.push(no_add, true);
            nov.push(no_sub, true);
            let c_add = fl(&mut ar, OP_ADD_I64, x, y);
            let c_sbi = fl(&mut ar, OP_SUB_I64, x, y);
            let c_lt_f = fl(&mut ar, OP_LT_I64, x, y);
            assert!(wr(&mut ar, &nov, W_I64_ARITH, c_add, false, NONE, true));
            assert!(wr(&mut ar, &nov, W_I64_ARITH, c_sbi, false, NONE, true));
            assert!(!wr(&mut ar, &nov, W_I64_ARITH, c_add, true, NONE, true));
            assert!(!wr(&mut ar, &none, W_I64_ARITH, c_add, false, NONE, true));
            assert!(!wr(&mut ar, &nov, W_I64_ARITH, c_lt_f, false, NONE, true));
            // W_TERM_ADD: both small and no overflow of `a + (b - 15)`.
            let f15 = ar.imm(15);
            let b15 = ar.add(y, f15, true);
            let tsum = ar.intern(Node::Add(x, b15));
            let no_t = ar.intern(Node::Opaque(OPQ_FLAGS_COND, kn, tsum));
            let no_ts = ar.intern(Node::SetCC(cond_code(Cond::NoOvf), x, b15));
            let mut tl = Lits::new();
            fix_lit(&mut ar, 1, &mut tl);
            fix_lit(&mut ar, 2, &mut tl);
            let mut tl_only_x = Lits::new();
            fix_lit(&mut ar, 1, &mut tl_only_x);
            tl.push(no_t, true);
            tl.push(no_ts, true);
            tl_only_x.push(no_t, true);
            let c_tadd = fl(&mut ar, OP_ADD_TERM, x, y);
            let c_tsub = fl(&mut ar, OP_SUB_TERM, x, y);
            let c_tmul = fl(&mut ar, OP_ADD_I64, x, y);
            assert!(wr(&mut ar, &tl, W_TERM_ADD, c_tadd, false, NONE, true));
            assert!(wr(&mut ar, &tl, W_TERM_ADD, c_tsub, false, NONE, true));
            assert!(!wr(&mut ar, &tl, W_TERM_ADD, c_tadd, true, NONE, true));
            assert!(!wr(&mut ar, &tl_only_x, W_TERM_ADD, c_tadd, false, NONE, true));
            assert!(!wr(&mut ar, &tl, W_TERM_ADD, c_tmul, false, NONE, true));
        }

        /// `W_HDR_ARITY` on its own: `TestArity(w, n)` from the exact header word (or the header
        /// `>> 6` against `n`) read in the literal's epoch, `n` in `0..2^30`; `is_tuple(w)` true
        /// from a boxed premise and a tuple header; `IsTaggedTuple(w, arity, atom)` true from a
        /// boxed premise, a header premise and field 0, false from "not boxed", "(boxed) another
        /// header" or "(boxed, that header) another field 0".
        #[test]
        fn hdr_arity_rule_cases() {
            use crate::abi::{encode_atom, make_header, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
            let mut ar = Arena::new();
            let w = ar.val(1);
            let eqc = cond_code(Cond::Eq);
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.add(w, km2, false);
            let hw = ar.intern(Node::Load(ha, 0));
            let hw_old = ar.intern(Node::Load(ha, 1));
            let k6 = ar.imm(6);
            let fa = ar.add(w, k6, false);
            let fw = ar.intern(Node::Load(fa, 0));
            let k3 = ar.imm(TAG_PRIMARY_MASK);
            let tag = ar.alu(AluOp::And, w, k3);
            let boxed = ar.imm(TAG_PRIMARY_BOXED);
            let tag_lit = ar.intern(Node::SetCC(eqc, tag, boxed));
            let lit = |ar: &mut Arena, x: u32, k: u64| {
                let kn = ar.imm(k);
                ar.intern(Node::SetCC(eqc, x, kn))
            };
            let int = |ar: &mut Arena, n: i64| ar.intern(Node::Int(n));
            let none = Lits::new();
            let mut bx = Lits::new();
            bx.push(tag_lit, true);
            // TestArity.
            let two = int(&mut ar, 2);
            let h2 = make_header(HDR_TUPLE, 2);
            let l2 = lit(&mut ar, hw, h2);
            let l3 = lit(&mut ar, hw, make_header(HDR_TUPLE, 3));
            let l2_old = lit(&mut ar, hw_old, h2);
            let sh = ar.intern(Node::Shift(shift_code(crate::mach::ShiftOp::Shr), hw, 6));
            let ls = lit(&mut ar, sh, 2);
            let ta = OP_TEST_ARITY;
            assert!(hdr_arity_rule(&mut ar, &none, ta, w, two, true, l2, true, 0));
            assert!(hdr_arity_rule(&mut ar, &none, ta, w, two, false, l2, false, 0));
            assert!(!hdr_arity_rule(&mut ar, &none, ta, w, two, false, l2, true, 0));
            assert!(!hdr_arity_rule(&mut ar, &none, ta, w, two, true, l3, true, 0));
            assert!(!hdr_arity_rule(&mut ar, &none, ta, w, two, true, l2_old, true, 0));
            assert!(hdr_arity_rule(&mut ar, &none, ta, w, two, true, ls, true, 0));
            let zero = int(&mut ar, 0);
            let l0 = lit(&mut ar, hw, make_header(HDR_TUPLE, 0));
            assert!(hdr_arity_rule(&mut ar, &none, ta, w, zero, true, l0, true, 0));
            let top = int(&mut ar, 0x3FFF_FFFF);
            let ltop = lit(&mut ar, hw, make_header(HDR_TUPLE, 0x3FFF_FFFF));
            assert!(hdr_arity_rule(&mut ar, &none, ta, w, top, true, ltop, true, 0));
            let over = int(&mut ar, 0x4000_0000);
            assert!(!hdr_arity_rule(&mut ar, &none, ta, w, over, true, l0, true, 0));
            let neg = int(&mut ar, -1);
            assert!(!hdr_arity_rule(&mut ar, &none, ta, w, neg, true, l0, true, 0));
            // is_tuple: holds only, boxed premise, a tuple header.
            let it = OP_TYPE_TEST + 12;
            assert!(hdr_arity_rule(&mut ar, &bx, it, w, NONE, true, l2, true, 0));
            assert!(!hdr_arity_rule(&mut ar, &none, it, w, NONE, true, l2, true, 0));
            assert!(!hdr_arity_rule(&mut ar, &bx, it, w, NONE, false, l2, false, 0));
            let lodd = lit(&mut ar, hw, h2 | 0x14);
            assert!(!hdr_arity_rule(&mut ar, &bx, it, w, NONE, true, lodd, true, 0));
            // IsTaggedTuple(w, 2, atom 7).
            let tt = OP_IS_TAGGED_TUPLE;
            let p = int(&mut ar, (2i64 << 32) | 7);
            let la = lit(&mut ar, fw, encode_atom(7));
            let mut bxh = Lits::new();
            bxh.push(tag_lit, true);
            bxh.push(l2, true);
            assert!(hdr_arity_rule(&mut ar, &bxh, tt, w, p, true, la, true, 0));
            assert!(!hdr_arity_rule(&mut ar, &bx, tt, w, p, true, la, true, 0));
            assert!(!hdr_arity_rule(&mut ar, &bxh, tt, w, p, true, la, false, 0));
            assert!(hdr_arity_rule(&mut ar, &none, tt, w, p, false, tag_lit, false, 0));
            assert!(!hdr_arity_rule(&mut ar, &none, tt, w, p, false, tag_lit, true, 0));
            assert!(hdr_arity_rule(&mut ar, &bx, tt, w, p, false, l2, false, 0));
            assert!(!hdr_arity_rule(&mut ar, &none, tt, w, p, false, l2, false, 0));
            assert!(hdr_arity_rule(&mut ar, &bxh, tt, w, p, false, la, false, 0));
            assert!(!hdr_arity_rule(&mut ar, &bx, tt, w, p, false, la, false, 0));
            // "Not this tuple" needs the header word itself to differ: field 0 differing from the
            // header's value says nothing about the header.
            let lfh = lit(&mut ar, fw, h2);
            assert!(!hdr_arity_rule(&mut ar, &bx, tt, w, p, false, lfh, false, 0));
            let p0 = int(&mut ar, 7);
            assert!(!hdr_arity_rule(&mut ar, &bxh, tt, w, p0, true, la, true, 0));
            let pbig = int(&mut ar, (2i64 << 32) | 0x100_0000);
            let labig = lit(&mut ar, fw, encode_atom(0x100_0000 & 0xFF_FFFF));
            assert!(!hdr_arity_rule(&mut ar, &bxh, tt, w, pbig, true, labig, true, 0));
        }

        /// `W_ALLOC` (`alloc_word` / `alloc_at`): a fresh tuple's word is `h + 2` (cons: `h + 1`)
        /// for a base `h` at which the epoch wrote the header and each field exactly once, as
        /// aligned 8-byte words, inside `[heap0, heap)`; a write on another base after the
        /// object's first word must be provably apart from it. Every way to miss is `NONE`.
        #[test]
        fn alloc_word_needs_one_exact_fresh_object() {
            use crate::abi::{make_header, HDR_TUPLE};
            use crate::ssa_sym::ssa::{OP_LIST, OP_MAKE_CONS, OP_MAKE_TUPLE};
            let mut ar = Arena::new();
            let h = ar.fresh();
            let at = |ar: &mut Arena, b: u32, k: i64| {
                let kk = ar.imm(k as u64);
                ar.add(b, kk, false)
            };
            let x = ar.val(1);
            let y = ar.val(2);
            let mut w0 = 0u64;
            let wx = crate::certcheck_word::wexpand(&mut ar, &Lits::new(), x, 0, &mut w0);
            let wy = crate::certcheck_word::wexpand(&mut ar, &Lits::new(), y, 0, &mut w0);
            assert!(wx != NONE && wy != NONE);
            let tail = ar.intern(Node::Op(OP_LIST, y, NONE));
            let list = ar.intern(Node::Op(OP_LIST, x, tail));
            let int = |ar: &mut Arena, n: i64| ar.intern(Node::Int(n));
            let two = int(&mut ar, 2);
            let tup = ar.intern(Node::Op(OP_MAKE_TUPLE, list, two));
            let hdr = ar.imm(make_header(HDR_TUPLE, 2));
            let mk = |heap0: u32, heap: u32, mem: Vec<(u32, u8, u32)>| P {
                env: Vec::new(),
                readable: Vec::new(),
                lits: Lits::new(),
                lit_at: Vec::new(),
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 0,
                bifs: Vec::new(),
                mem,
                heap,
                heap0,
                bar_res: Vec::new(),
                decided: Vec::new(),
                facts: Vec::new(),
            };
            let h8 = at(&mut ar, h, 8);
            let h16 = at(&mut ar, h, 16);
            let h24 = at(&mut ar, h, 24);
            let h64 = at(&mut ar, h, 64);
            let good = alloc::vec![(h, 8u8, hdr), (h8, 8, wx), (h16, 8, wy)];
            let run = |ar: &mut Arena, p: &P, v: u32, depth: u32| {
                let mut w = 0u64;
                alloc_word(ar, p, v, depth, &mut w)
            };
            let want = at(&mut ar, h, 2);
            assert_eq!(run(&mut ar, &mk(h, h64, good.clone()), tup, 0), want);
            // The heap top exactly at the object's end; one word short; the object below heap0.
            assert_eq!(run(&mut ar, &mk(h, h24, good.clone()), tup, 0), want);
            assert_eq!(run(&mut ar, &mk(h, h16, good.clone()), tup, 0), NONE);
            assert_eq!(run(&mut ar, &mk(h8, h64, good.clone()), tup, 0), NONE);
            // No heap registers; too deep.
            assert_eq!(run(&mut ar, &mk(NONE, h64, good.clone()), tup, 0), NONE);
            assert_eq!(run(&mut ar, &mk(h, NONE, good.clone()), tup, 0), NONE);
            assert_eq!(run(&mut ar, &mk(h, h64, good.clone()), tup, 9), NONE);
            assert_eq!(run(&mut ar, &mk(h, h64, good.clone()), tup, 8), want);
            // A write on another base between two of the object's words is not provably outside
            // the object: refused (`first` is the object's earliest word, not a later one). The
            // same write before the object's first word is not checked.
            let other = ar.fresh();
            let o8 = at(&mut ar, other, 8);
            let mid = alloc::vec![(h, 8u8, hdr), (o8, 8, wx), (h8, 8, wx), (h16, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, mid), tup, 0), NONE);
            let mid2 = alloc::vec![(h, 8u8, hdr), (h8, 8, wx), (o8, 8, wx), (h16, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, mid2), tup, 0), NONE);
            let before = alloc::vec![(o8, 8u8, wx), (h, 8, hdr), (h8, 8, wx), (h16, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, before), tup, 0), want);
            // Arity disagreeing with the list, or out of range.
            let three = int(&mut ar, 3);
            let neg = int(&mut ar, -1);
            let t3 = ar.intern(Node::Op(OP_MAKE_TUPLE, list, three));
            let tn = ar.intern(Node::Op(OP_MAKE_TUPLE, list, neg));
            assert_eq!(run(&mut ar, &mk(h, h64, good.clone()), t3, 0), NONE);
            assert_eq!(run(&mut ar, &mk(h, h64, good.clone()), tn, 0), NONE);
            // Missing, doubled, misaligned or wrong words.
            let m: Vec<(u32, u8, u32)> = good[..2].to_vec();
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            let mut m = good.clone();
            m.push((h8, 8, wx));
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            let h12 = at(&mut ar, h, 12);
            let mut m = good.clone();
            m.push((h12, 4, wx));
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            let m = alloc::vec![(h, 8u8, hdr), (h8, 8, wy), (h16, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            // Writes outside the object on its base are fine; a write on an unknown base after the
            // object began may alias it, before it began it is overwritten.
            let mut m = good.clone();
            m.push((h24, 8, wx));
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), want);
            let u = ar.val(9);
            let mut m = good.clone();
            m.push((u, 8, wx));
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            let mut m = alloc::vec![(u, 8u8, wx)];
            m.extend(good.iter().cloned());
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), want);
            // At an offset from heap0: `h + 16 + 2`.
            let h40 = at(&mut ar, h, 40);
            let m = alloc::vec![(h16, 8u8, hdr), (h24, 8, wx), (h40, 8, wy)];
            let h32 = at(&mut ar, h, 32);
            let m2 = alloc::vec![(h16, 8u8, hdr), (h24, 8, wx), (h32, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            let want16 = at(&mut ar, h, 18);
            assert_eq!(run(&mut ar, &mk(h, h64, m2.clone()), tup, 0), want16);
            assert_eq!(run(&mut ar, &mk(h, h32, m2), tup, 0), NONE);
            // A cons: head at `h`, tail at `h + 8`, word `h + 1`.
            let cons = ar.intern(Node::Op(OP_MAKE_CONS, x, y));
            let want_c = at(&mut ar, h, 1);
            assert_eq!(run(&mut ar, &mk(h, h64, alloc::vec![(h, 8u8, wx), (h8, 8, wy)]), cons, 0), want_c);
            assert_eq!(run(&mut ar, &mk(h, h64, alloc::vec![(h, 8u8, wx)]), cons, 0), NONE);
            // A field with no word is no match even for a write of an unknown value (`NONE`).
            let opaque = ar.intern(Node::Op(OP_MAKE_CONS + 101, x, y));
            let cons_o = ar.intern(Node::Op(OP_MAKE_CONS, opaque, y));
            assert_eq!(run(&mut ar, &mk(h, h64, alloc::vec![(h, 8u8, NONE), (h8, 8, wy)]), cons_o, 0), NONE);
            let cons_o2 = ar.intern(Node::Op(OP_MAKE_CONS, x, opaque));
            assert_eq!(run(&mut ar, &mk(h, h64, alloc::vec![(h, 8u8, wx), (h8, 8, NONE)]), cons_o2, 0), NONE);
            // Other ops are no allocation.
            let other = ar.intern(Node::Op(OP_MAKE_CONS + 100, x, y));
            assert_eq!(run(&mut ar, &mk(h, h64, alloc::vec![(h, 8u8, wx), (h8, 8, wy)]), other, 0), NONE);
            // A field word written narrow (4 aligned bytes), or as a misaligned word: no object.
            let m = alloc::vec![(h, 8u8, hdr), (h8, 4, wx), (h16, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            let m = alloc::vec![(h, 8u8, hdr), (h12, 8, wx), (h16, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, m), tup, 0), NONE);
            // An arity that disagrees with the list, with a header of that arity written: no object.
            let hdr3 = ar.imm(make_header(HDR_TUPLE, 3));
            let m = alloc::vec![(h, 8u8, hdr3), (h8, 8, wx), (h16, 8, wy), (h24, 8, wy)];
            assert_eq!(run(&mut ar, &mk(h, h64, m), t3, 0), NONE);
        }

        /// A fixnum fact is a `SmallInt` range inside the 60-bit small range `[-2^59, 2^59)`.
        #[test]
        fn fixnum_fact_is_a_small_range_inside_60_bits() {
            use crate::witness::ValFact;
            let m = 1i64 << 59;
            assert!(fixnum_fact(ValFact::SmallInt { lo: -m, hi: m - 1 }));
            assert!(fixnum_fact(ValFact::SmallInt { lo: 0, hi: 0 }));
            assert!(!fixnum_fact(ValFact::SmallInt { lo: -m - 1, hi: 0 }));
            assert!(!fixnum_fact(ValFact::SmallInt { lo: 0, hi: m }));
            assert!(!fixnum_fact(ValFact::Any));
            assert!(!fixnum_fact(ValFact::Nil));
        }

        /// `arms_reach_end`: one arm per branch and per fallible float step, every arm used, a
        /// fallible step's arm 1 ends the walk, an arm above 1 or a step past the segment is
        /// refused. `s0` an infallible float, `s1` a fallible one, `s2` a branch to `s3` / `s4`.
        #[test]
        fn arms_reach_end_counts_branch_and_failure_arms() {
            let mut ar = Arena::new();
            let x = ar.val(1);
            let fl = |fails: u32, next: u32| SymStep { kind: StepKind::Float, writes: Vec::new(), fails, exit: NONE, next };
            let end = || SymStep { kind: StepKind::End, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE };
            let br = |then_step: u32, else_step: u32| SymStep { kind: StepKind::Branch { cond: x, then_step, else_step }, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE };
            let s = Segment { steps: alloc::vec![fl(NONE, 1), fl(x, 2), br(3, 4), end(), end()], ends: Vec::new() };
            let cases: [(&[u32], bool); 9] = [
                (&[0, 0], true),
                (&[0, 1], true),
                (&[1], true),
                (&[1, 0], false),
                (&[0], false),
                (&[], false),
                (&[2], false),
                (&[0, 2], false),
                (&[0, 0, 0], false),
            ];
            let mut i = 0;
            while i < cases.len() {
                assert_eq!(arms_reach_end(&s, cases[i].0), cases[i].1, "arms {:?}", cases[i].0);
                i += 1;
            }
            // A branch arm past the segment's steps.
            let s2 = Segment { steps: alloc::vec![br(1, 9), end()], ends: Vec::new() };
            assert!(arms_reach_end(&s2, &[0]));
            assert!(!arms_reach_end(&s2, &[1]));
        }

        /// The pairing key of each src effect row: its op, its immediates and its operands in
        /// order (callee or names first); rows that are no barrier have none.
        #[test]
        fn barrier_keys_name_op_imm_and_operands() {
            let v = |n: u32| ValId(n);
            let k = |ins: SsaInstr| barrier_key(&ins);
            assert_eq!(
                k(SsaInstr::CallDirect { dsts: alloc::vec![v(9)], callee: FuncId(4), args: alloc::vec![v(1), v(2)], exc: None }),
                Some((B_CALL_DIRECT, alloc::vec![4], alloc::vec![v(1), v(2)]))
            );
            assert_eq!(
                k(SsaInstr::CallBif { dst: v(9), mod_atom: 5, fun_atom: 6, args: alloc::vec![v(3)], exc: None }),
                Some((B_CALL_BIF, alloc::vec![5, 6], alloc::vec![v(3)]))
            );
            assert_eq!(
                k(SsaInstr::CallApply { dst: v(9), mod_val: v(1), fun_val: v(2), args: alloc::vec![v(3), v(4)], exc: None }),
                Some((B_CALL_APPLY, Vec::new(), alloc::vec![v(1), v(2), v(3), v(4)]))
            );
            assert_eq!(
                k(SsaInstr::CallFun { dst: v(9), fun_val: v(1), args: alloc::vec![v(3), v(4)], exc: None }),
                Some((B_CALL_FUN, Vec::new(), alloc::vec![v(1), v(3), v(4)]))
            );
            assert_eq!(
                k(SsaInstr::MakeFun { dst: v(9), callee: FuncId(7), free: alloc::vec![v(2), v(1)] }),
                Some((B_MAKE_FUN, alloc::vec![7], alloc::vec![v(2), v(1)]))
            );
            assert_eq!(k(SsaInstr::Send { dst: v(9), pid: v(1), msg: v(2), move_unique: false }).map(|x| x.0), Some(B_SEND));
            assert_eq!(k(SsaInstr::ConstNil { dst: v(9) }), None);
        }

        /// A contract's `Const(u)` is the node of the constant row defining `u`, in whichever
        /// block and position it is; a value no constant row defines has none.
        #[test]
        fn const_node_finds_the_defining_constant_row() {
            let rows0 = alloc::vec![
                SsaInstr::ConstSmall { dst: ValId(1), val: 7 },
                SsaInstr::ConstAtom { dst: ValId(2), atom_id: 3 },
            ];
            let rows1 = alloc::vec![
                SsaInstr::ConstNil { dst: ValId(3) },
                SsaInstr::ConstFloatBits { dst: ValId(4), bits: 0x4000_0000_0000_0000 },
                SsaInstr::ConstLiteral { dst: ValId(5), lit: 0 },
            ];
            let all: Vec<SsaInstr> = rows0.iter().chain(rows1.iter()).cloned().collect();
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0)], instrs: rows0, term: SsaTerm::Jump { target: BlockId(1), args: Vec::new() } };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: rows1, term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::Term; 6]);
            let mut ar = Arena::new();
            let mut i = 0;
            while i < all.len() {
                let u = i as u32 + 1;
                assert!(defines_const(&all[i], u));
                assert!(!defines_const(&all[i], u + 1));
                let want = instr_sym(&mut ar, &f, &all[i], &[]).defs[0].1;
                assert_ne!(want, NONE);
                assert_eq!(const_node(&mut ar, &f, u), want, "value {}", u);
                i += 1;
            }
            // The parameter and a value nothing defines.
            assert_eq!(const_node(&mut ar, &f, 0), NONE);
            assert_eq!(const_node(&mut ar, &f, 9), NONE);
        }

        /// A pair names the src row by its step on the walk, counting every row and every
        /// terminator: `b0: a = 'x'; jump b1`, `b1: y = abs(x); return y` puts the call at src
        /// step 2.
        #[test]
        fn pairs_count_src_rows_and_terminators() {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(2), atom_id: 3 }],
                term: SsaTerm::Jump { target: BlockId(1), args: Vec::new() },
            };
            let b1 = SsaBlock {
                id: BlockId(1),
                params: Vec::new(),
                instrs: alloc::vec![SsaInstr::CallBif { dst: ValId(1), mod_atom: 0, fun_atom: 1, args: alloc::vec![ValId(0)], exc: None }],
                term: SsaTerm::Return(alloc::vec![ValId(1)]),
            };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::Term; 3]);
            let run = |src_step: u32| {
                let mut c = bif_cert();
                c.cut.paths[0].f_blocks = alloc::vec![0, 1];
                c.cut.paths[0].f_arms = alloc::vec![0, 0];
                c.paths[0].pairs = alloc::vec![(0, src_step)];
                let mut ar = Arena::new();
                let seg = bif_seg(&mut ar, 0, 1, 0);
                check_mach(&mut ar, &f, &alloc::vec![crate::witness::ValFact::Any; f.val_types.len()], &[seg], &c, &bif_abi())
            };
            assert_eq!(run(2), VALID);
            assert_eq!(run(1), CC_SYNC);
            assert_eq!(run(0), CC_SYNC);
        }

        #[test]
        fn call_bif_without_handler_pairs_with_its_barrier() {
            let f = bif_fn(0, 1, false);
            let mut ar = Arena::new();
            let seg = bif_seg(&mut ar, 0, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &bif_cert(), &bif_abi()), VALID);
            let mut ar2 = Arena::new();
            let other = bif_seg(&mut ar2, 0, 3, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[other], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar3 = Arena::new();
            let wrong_arg = bif_seg(&mut ar3, 0, 1, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[wrong_arg], &bif_cert(), &bif_abi()), CC_SYNC);
            // With an exception edge it is not related yet.
            let mut g = bif_fn(0, 1, false);
            if let SsaInstr::CallBif { exc, .. } = &mut g.blocks[0].instrs[0] {
                *exc = Some(BlockId(0));
            }
            let mut ar4 = Arena::new();
            let seg4 = bif_seg(&mut ar4, 0, 1, 0);
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg4], &bif_cert(), &bif_abi()), CC_UNDEF);
            // A call into a module (`lists:reverse/1`), even against a matching barrier.
            let h = bif_fn(2, 3, false);
            let mut ar5 = Arena::new();
            let seg5 = bif_seg(&mut ar5, 2, 3, 0);
            assert_eq!(check_mach(&mut ar5, &h, &any_facts(&h), &[seg5], &bif_cert(), &bif_abi()), CC_UNDEF);
        }

        #[test]
        fn apply_is_not_a_bif_barrier() {
            let names = bif_abi().names;
            assert!(bif_first(&names, 0, 1, 1));
            assert!(!bif_first(&names, 0, 4, 2) && !bif_first(&names, 0, 4, 3));
            assert!(!bif_first(&names, 2, 3, 1) && !bif_first(&names, 0, 9, 1));
        }

        /// `f(p, m) -> p ! m` (`Send`, its value the message) against one `B_SEND` barrier on
        /// `(pid_reg, msg_reg)`, its result in r0, then a return.
        #[test]
        fn send_pairs_with_its_barrier() {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::Send { dst: ValId(2), pid: ValId(0), msg: ValId(1), move_unique: false }],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            };
            let f = func(alloc::vec![b0], alloc::vec![ValType::Term, ValType::Term, ValType::Term]);
            let two = Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let term = |u| LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) };
            // The target returns the message register (`ret_reg`), not the runtime's result.
            let seg = |ar: &mut Arena, op: u32, a: u32, b: u32, ret_reg: u32| {
                let pa = ar.intern(in_reg(a));
                let pb = ar.intern(in_reg(b));
                let r0 = ar.intern(in_reg(ret_reg));
                let placeholder = ar.imm(0);
                Segment {
                    steps: alloc::vec![
                        // The returned register is a safepoint root (the send may collect).
                        st(StepKind::Barrier { op, imm: Vec::new(), args: alloc::vec![pa, pb], roots: alloc::vec![Loc::Reg(ret_reg)] }, alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }], 1),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let mut cert = bif_cert();
            cert.contracts = alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term(0)), (MachLoc::Reg(1), term(1))])];
            let mut ar = Arena::new();
            let ok = seg(&mut ar, B_SEND, 0, 1, 1);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[ok], &cert, &two), VALID);
            // Pid and message swapped, or another barrier op: no pair.
            let mut ar2 = Arena::new();
            let swapped = seg(&mut ar2, B_SEND, 1, 0, 1);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[swapped], &cert, &two), CC_SYNC);
            let mut ar3 = Arena::new();
            let other = seg(&mut ar3, B_CALL_BIF, 0, 1, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[other], &cert, &two), CC_SYNC);
            // The send's value is the message: the runtime's result word is not it.
            let mut ar4 = Arena::new();
            let result = seg(&mut ar4, B_SEND, 0, 1, 0);
            assert_eq!(check_mach(&mut ar4, &f, &any_facts(&f), &[result], &cert, &two), CC_END);
        }

        /// `f(x, y) -> {x, y}` (`MakeTuple`), the target allocating it at the heap top r13.
        fn tuple_fn() -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::MakeTuple { dst: ValId(2), elems: alloc::vec![ValId(0), ValId(1)], stack_alloc: false }],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            };
            func(alloc::vec![b0], alloc::vec![ValType::Term, ValType::Term, ValType::Term])
        }

        /// `[h+8] = r0; [h+16] = r1; [h] = header; r13 = h + bump; r0 = h + 2; ret r0`, with the
        /// field writes as listed (`(offset, source register)`).
        fn tuple_seg(ar: &mut Arena, fields: &[(u64, u32)], header: u64, bump: u64) -> Segment {
            tuple_seg_at(ar, 13, fields, header, bump)
        }

        fn tuple_seg_at(ar: &mut Arena, base: u32, fields: &[(u64, u32)], header: u64, bump: u64) -> Segment {
            let h = ar.intern(in_reg(base));
            let mut steps = Vec::new();
            for &(off, r) in fields {
                let k = ar.imm(off);
                let a = ar.add(h, k, false);
                let v = ar.intern(in_reg(r));
                let next = steps.len() as u32 + 1;
                steps.push(st(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: a, width: 8 }, val: v }], next));
            }
            let hv = ar.imm(header);
            let next = steps.len() as u32 + 1;
            steps.push(st(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: h, width: 8 }, val: hv }], next));
            let kb = ar.imm(bump);
            let top = ar.add(h, kb, false);
            let k2 = ar.imm(2);
            let ptr = ar.add(h, k2, false);
            let next = steps.len() as u32 + 1;
            steps.push(st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(13), val: top }, Write { loc: Loc::Reg(0), val: ptr }], next));
            let end = steps.len() as u32;
            steps.push(st(StepKind::End, Vec::new(), NONE));
            let r0 = ar.intern(in_reg(0));
            Segment { steps, ends: alloc::vec![(end, SegEnd::Return { vals: alloc::vec![r0] })] }
        }

        #[test]
        fn alloc_word_is_the_written_tuple() {
            let f = tuple_fn();
            let term = |u| LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) };
            let mut cert = bif_cert();
            cert.contracts = alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term(0)), (MachLoc::Reg(1), term(1))])];
            cert.paths = alloc::vec![px(Vec::new())];
            let abi = |heap_reg| Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg, stack_lo: 0, stack_hi: 0 };
            let hdr = crate::abi::make_header(crate::abi::HDR_TUPLE, 2);
            let check = |fields: &[(u64, u32)], header: u64, bump: u64, heap_reg: u32| {
                let mut ar = Arena::new();
                let seg = tuple_seg(&mut ar, fields, header, bump);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &cert, &abi(heap_reg))
            };
            assert_eq!(check(&[(8, 0), (16, 1)], hdr, 24, 13), VALID);
            // Fields in another order of writes: still the same object.
            assert_eq!(check(&[(16, 1), (8, 0)], hdr, 24, 13), VALID);
            // Fields swapped, a wrong header, a field missing or written twice, the heap top not
            // past the object, no heap register: no word for the tuple.
            assert_eq!(check(&[(8, 1), (16, 0)], hdr, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0), (16, 1)], hdr + 64, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0)], hdr, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0), (16, 1), (16, 1)], hdr, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0), (16, 1)], hdr, 16, 13), CC_END);
            assert_eq!(check(&[(8, 0), (16, 1)], hdr, 24, NONE), CC_END);
            // Built at another register's address (not the heap top), the heap top then moved
            // past it: not a fresh object.
            let mut ar = Arena::new();
            let seg = tuple_seg_at(&mut ar, 5, &[(8, 0), (16, 1)], hdr, 24);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &cert, &abi(13)), CC_END);
        }

        /// `and t, r0, 3; cmp t, 2; jne L; mov h, [r0-2]; and h, 60; cmp h, sub; jne L; ret r0;
        /// L: ud2`.
        fn boxed_test_seg(ar: &mut Arena, sub: u64) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let k3 = ar.imm(3);
            let t = ar.intern(Node::And(r0, k3));
            let two = ar.imm(2);
            let c1 = ar.intern(Node::Sub(t, two));
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.intern(Node::Add(r0, km2));
            let h = ar.intern(in_mem(ha, 8));
            let k60 = ar.imm(60);
            let hs = ar.intern(Node::And(h, k60));
            let sw = ar.imm(sub);
            let c2 = ar.intern(Node::Sub(hs, sw));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 6 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 3),
                    st(StepKind::Branch { cond: eq, then_step: 4, else_step: 5 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(4, SegEnd::Return { vals: alloc::vec![r0] }), (5, SegEnd::Unreachable), (6, SegEnd::Unreachable)],
            }
        }

        fn boxed_test_cert() -> Cert {
            use crate::certfmt::WordPremise;
            let d = |step: u32, count: u32| Decision::FromTgtWord { step, rule: W_TYPE_SET, first: 0, count };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let with_pre = |d: Decision| {
                let mut p = px(alloc::vec![d]);
                p.word_premises = alloc::vec![WordPremise::TgtLit { step: 1, polarity: true }];
                p
            };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(alloc::vec![0, 0], 0, 1), path(alloc::vec![0, 1], 1, 2), path(alloc::vec![1], 1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![with_pre(d(3, 1)), with_pre(d(3, 1)), px(alloc::vec![d(1, 0)])],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn type_set_decides_boxed_type_tests() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = atom_test_fn(crate::ssa::TypeTest::Tuple);
            let mut ar = Arena::new();
            let seg = boxed_test_seg(&mut ar, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &boxed_test_cert(), &one), VALID);
            let g = atom_test_fn(crate::ssa::TypeTest::Map);
            let mut ar2 = Arena::new();
            let seg2 = boxed_test_seg(&mut ar2, crate::abi::HDR_MAP);
            assert_eq!(check_mach(&mut ar2, &g, &any_facts(&g), &[seg2], &boxed_test_cert(), &one), VALID);
            // The map subtag does not decide `is_tuple`.
            let mut ar3 = Arena::new();
            let seg3 = boxed_test_seg(&mut ar3, crate::abi::HDR_MAP);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[seg3], &boxed_test_cert(), &one), CC_DECIDE);
            // Without the boxed-tag premise the subtag decides nothing.
            let mut ar4 = Arena::new();
            let seg4 = boxed_test_seg(&mut ar4, crate::abi::HDR_TUPLE);
            let mut c4 = boxed_test_cert();
            c4.paths[0].word_premises = Vec::new();
            c4.paths[0].decisions = alloc::vec![Decision::FromTgtWord { step: 3, rule: W_TYPE_SET, first: 0, count: 0 }];
            assert_eq!(check_mach(&mut ar4, &f, &any_facts(&f), &[seg4], &c4, &one), CC_DECIDE);
            // `is_function` (subtags FUN, EXPORT): one subtag compare decides true, but false
            // needs every subtag of the set ruled out.
            let fu = atom_test_fn(crate::ssa::TypeTest::Function);
            let mut ar6 = Arena::new();
            let seg6 = boxed_test_seg(&mut ar6, crate::abi::HDR_FUN);
            assert_eq!(check_mach(&mut ar6, &fu, &any_facts(&fu), &[seg6], &boxed_test_cert(), &one), CC_DECIDE);
            // `is_binary` true needs the bit-size test after a heap-binary subtag.
            let h = atom_test_fn(crate::ssa::TypeTest::Binary);
            let mut ar5 = Arena::new();
            let seg5 = boxed_test_seg(&mut ar5, crate::abi::HDR_HEAP_BIN);
            assert_eq!(check_mach(&mut ar5, &h, &any_facts(&h), &[seg5], &boxed_test_cert(), &one), CC_DECIDE);
        }

        /// A certificate's cut facts are not trusted: any non-empty `inv.facts` is refused, so an
        /// unverified `SmallInt` fact never becomes a path literal (`start_facts`).
        #[test]
        fn cut_facts_are_refused() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = atom_test_fn(crate::ssa::TypeTest::Tuple);
            let mut ar = Arena::new();
            let seg = boxed_test_seg(&mut ar, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &boxed_test_cert(), &one), VALID);
            let mut c = boxed_test_cert();
            c.cut.inv[0].facts = alloc::vec![(0, crate::witness::ValFact::SmallInt { lo: 0, hi: 1 })];
            let mut ar2 = Arena::new();
            let seg2 = boxed_test_seg(&mut ar2, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &c, &one), CC_FORMAT);
            // An `inv` list of the wrong length is refused, not indexed out of range.
            let mut c3 = boxed_test_cert();
            c3.cut.inv = Vec::new();
            let mut ar3 = Arena::new();
            let seg3 = boxed_test_seg(&mut ar3, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[seg3], &c3, &one), CC_FORMAT);
        }

        /// `check_segment` refuses a `Gc` / barrier root or kept location `Reg(NONE)` (the
        /// producer's out-of-range callee-saved index), fail-closed.
        #[test]
        fn segment_refuses_reg_none_roots() {
            use crate::opt_verify::seg::check_segment;
            let ar = Arena::new();
            let gc = |roots: Vec<Loc>, kept: Vec<Loc>| Segment {
                steps: alloc::vec![st(StepKind::Gc { sp: 0, roots, kept, room: 0 }, Vec::new(), 1), st(StepKind::End, Vec::new(), NONE)],
                ends: alloc::vec![(1, SegEnd::Unreachable)],
            };
            assert!(check_segment(&ar, &gc(alloc::vec![Loc::Reg(3)], alloc::vec![Loc::Reg(5)])));
            assert!(!check_segment(&ar, &gc(alloc::vec![Loc::Reg(NONE)], Vec::new())));
            assert!(!check_segment(&ar, &gc(Vec::new(), alloc::vec![Loc::Reg(NONE)])));
            let bar = |roots: Vec<Loc>| Segment {
                steps: alloc::vec![st(StepKind::Barrier { op: 0, imm: Vec::new(), args: Vec::new(), roots }, Vec::new(), 1), st(StepKind::End, Vec::new(), NONE)],
                ends: alloc::vec![(1, SegEnd::Unreachable)],
            };
            assert!(check_segment(&ar, &bar(alloc::vec![Loc::Reg(3)])));
            assert!(!check_segment(&ar, &bar(alloc::vec![Loc::Reg(NONE)])));
        }

        /// The src walk starts at the start cut's src block: a certificate whose src path starts
        /// at another block (or stutters at another block) is refused, not walked from there.
        #[test]
        fn src_walk_starts_at_the_start_cut() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = atom_test_fn(crate::ssa::TypeTest::Tuple);
            let mut ar = Arena::new();
            let seg = boxed_test_seg(&mut ar, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &boxed_test_cert(), &one), VALID);
            // A forged start: the src path begins at block 1 (the `then` block), not block 0.
            let mut c = boxed_test_cert();
            c.cut.paths[0].f_blocks = alloc::vec![1];
            c.cut.paths[0].f_arms = alloc::vec![0];
            let mut ar2 = Arena::new();
            let seg2 = boxed_test_seg(&mut ar2, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &c, &one), CC_FORMAT);
            // A forged stutter: no src block walked, but the path claims to end at block 1.
            let mut c3 = boxed_test_cert();
            c3.cut.paths[0].f_blocks = Vec::new();
            c3.cut.paths[0].f_arms = Vec::new();
            c3.cut.paths[0].end = PathEnd::Block(1);
            let mut ar3 = Arena::new();
            let seg3 = boxed_test_seg(&mut ar3, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[seg3], &c3, &one), CC_FORMAT);
        }

        /// `W_TYPE_SET` reads the header subtag only from a header load of the literal's own
        /// epoch: a load taken before a collection (an older epoch) is about the old copy.
        #[test]
        fn type_set_refuses_an_old_epoch_header_load() {
            let mut ar = Arena::new();
            let w = ar.val(0);
            let m2 = ar.imm((-2i64) as u64);
            let a = ar.intern(Node::Add(w, m2));
            let mask = ar.imm(crate::abi::HDR_SUBTAG_MASK);
            let tup = ar.imm(crate::abi::HDR_TUPLE);
            let h1 = ar.intern(Node::Load(a, 1));
            let p1 = ar.alu(crate::mach::AluOp::And, h1, mask);
            let cur = ar.intern(Node::SetCC(cond_code(Cond::Eq), p1, tup));
            let h0 = ar.intern(Node::Load(a, 0));
            let p0 = ar.alu(crate::mach::AluOp::And, h0, mask);
            let old = ar.intern(Node::SetCC(cond_code(Cond::Eq), p0, tup));
            assert!(header_subtag_of(&mut ar, cur, w, 1).is_some());
            assert!(header_subtag_of(&mut ar, old, w, 1).is_none());
        }

        /// A word of epoch `ep` at `[w + off]`.
        fn bin_load(ar: &mut Arena, w: u32, off: i64, ep: u32) -> u32 {
            let k = ar.imm(off as u64);
            let a = ar.alu(crate::mach::AluOp::Add, w, k);
            ar.intern(Node::Load(a, ep))
        }

        /// The literals the target's `is_binary` / `is_bitstring` chain takes about `w`
        /// (`mach::type_guard::binary`), each read in epoch `ep`, `None` when not taken: `boxed`
        /// (`w & 3 == 2`), header subtag compares `(sub, equal)`, `flag_clear`
        /// (`([w + 14] >> 62) & 1 == 0`), `whole` (`[w + 6] & 7 == 0`).
        fn bin_lits(ar: &mut Arena, w: u32, ep: u32, boxed: Option<bool>, hdr: &[(u64, bool)], flag_clear: Option<bool>, whole: Option<bool>) -> Lits {
            use crate::mach::{AluOp, ShiftOp};
            let eq = cond_code(Cond::Eq);
            let mut l = Lits::new();
            if let Some(b) = boxed {
                let k3 = ar.imm(3);
                let t = ar.alu(AluOp::And, w, k3);
                let two = ar.imm(2);
                l.push(ar.intern(Node::SetCC(eq, t, two)), b);
            }
            let mut i = 0;
            while i < hdr.len() {
                let h = bin_load(ar, w, -2, ep);
                let m = ar.imm(crate::abi::HDR_SUBTAG_MASK);
                let hs = ar.alu(AluOp::And, h, m);
                let sv = ar.imm(hdr[i].0);
                l.push(ar.intern(Node::SetCC(eq, hs, sv)), hdr[i].1);
                i += 1;
            }
            let zero = ar.imm(0);
            if let Some(c) = flag_clear {
                let o = bin_load(ar, w, 14, ep);
                let sh = ar.shift(ShiftOp::Shr, o, 62);
                let one = ar.imm(1);
                let f = ar.alu(AluOp::And, sh, one);
                l.push(ar.intern(Node::SetCC(eq, f, zero)), c);
            }
            if let Some(c) = whole {
                let z = bin_load(ar, w, 6, ep);
                let seven = ar.imm(7);
                let b = ar.alu(AluOp::And, z, seven);
                l.push(ar.intern(Node::SetCC(eq, b, zero)), c);
            }
            l
        }

        /// R3 D5: `is_binary` (8) / `is_bitstring` (9) from the target's binary chain, one
        /// case per header subtag, and the refusals.
        #[test]
        fn binary_rule_decides_each_subtag() {
            use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUB_BIN, HDR_TUPLE};
            let (b, s) = (8u16, 9u16);
            let mut ar = Arena::new();
            let w = ar.val(0);
            let rf = (HDR_REFC_BIN, true);
            let (nrf, nhp, nsb) = ((HDR_REFC_BIN, false), (HDR_HEAP_BIN, false), (HDR_SUB_BIN, false));
            // REFC: a binary (and a bitstring), no size test.
            let l = bin_lits(&mut ar, w, 1, Some(true), &[rf], None, None);
            assert!(type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, false, 1));
            // HEAP: a bitstring; a binary iff the bit size is whole bytes.
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, (HDR_HEAP_BIN, true)], None, None);
            assert!(type_set_rule(&mut ar, &l, s, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, (HDR_HEAP_BIN, true)], None, Some(true));
            assert!(type_set_rule(&mut ar, &l, b, w, true, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, (HDR_HEAP_BIN, true)], None, Some(false));
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, s, w, false, 1));
            // SUB: flag clear and whole bytes is a binary; flag set is neither.
            let sb = [nrf, nhp, (HDR_SUB_BIN, true)];
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, Some(true), Some(true));
            assert!(type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, true, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, Some(false), None);
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, false, 1));
            assert!(!type_set_rule(&mut ar, &l, s, w, true, 1));
            // SUB with odd bits is not a binary, flag or not; it is a bitstring only with the flag
            // literal: without it, bitstring true is refused.
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, None, Some(false));
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, None, None);
            assert!(!type_set_rule(&mut ar, &l, s, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            // Any other subtag: neither; it must be ruled out against all three.
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, nhp, nsb], None, None);
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, false, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, nhp], None, None);
            assert!(!type_set_rule(&mut ar, &l, s, w, false, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[(HDR_TUPLE, true)], None, None);
            assert!(!type_set_rule(&mut ar, &l, s, w, false, 1));
            // Not boxed: neither.
            let l = bin_lits(&mut ar, w, 1, Some(false), &[], None, None);
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, false, 1));
            // No boxed literal: a REFC subtag decides nothing.
            let l = bin_lits(&mut ar, w, 1, None, &[rf], None, None);
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, s, w, true, 1));
        }

        /// R3 D5: every word the binary rule reads (header, flag, bit size) is a load of the
        /// decision's own epoch.
        #[test]
        fn binary_rule_refuses_other_epoch_loads() {
            use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUB_BIN};
            let mut ar = Arena::new();
            let w = ar.val(0);
            let sb = [(HDR_REFC_BIN, false), (HDR_HEAP_BIN, false), (HDR_SUB_BIN, true)];
            // All in epoch 1: decided in epoch 1, not in epoch 2.
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, Some(true), Some(true));
            assert!(type_set_rule(&mut ar, &l, 8, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, 8, w, true, 2));
            // Header of epoch 1, flag / size of epoch 0.
            let mut l = bin_lits(&mut ar, w, 1, Some(true), &sb, None, None);
            let old = bin_lits(&mut ar, w, 0, None, &[], Some(true), Some(true));
            let mut i = 0;
            while i < old.v.len() {
                l.push(old.v[i].0, old.v[i].1);
                i += 1;
            }
            assert!(!type_set_rule(&mut ar, &l, 8, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, 9, w, true, 1));
            // Flag / size of epoch 1, header of epoch 0.
            let mut l = bin_lits(&mut ar, w, 0, Some(true), &sb, None, None);
            let cur = bin_lits(&mut ar, w, 1, None, &[], Some(true), Some(true));
            let mut i = 0;
            while i < cur.v.len() {
                l.push(cur.v[i].0, cur.v[i].1);
                i += 1;
            }
            assert!(!type_set_rule(&mut ar, &l, 8, w, true, 1));
        }

        fn tuple_test_fn(op: crate::ssa::PrimOp) -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(1)], op, args: alloc::vec![ValId(0)], fail: None }],
                term: SsaTerm::Branch { cond: ValId(1), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable };
            func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Bool])
        }

        /// `cmp [r0 - 2], k` (`shr` by 6 first when `shifted`); `je ret; ud2`.
        fn arity_seg(ar: &mut Arena, k: u64, shifted: bool) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.intern(Node::Add(r0, km2));
            let h0 = ar.intern(in_mem(ha, 8));
            let h = if shifted { ar.intern(Node::Shift(shift_code(crate::mach::ShiftOp::Shr), h0, 6)) } else { h0 };
            let kk = ar.imm(k);
            let c = ar.intern(Node::Sub(h, kk));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Unreachable)],
            }
        }

        fn arity_cert() -> Cert {
            let d = Decision::FromTgtWord { step: 1, rule: W_HDR_ARITY, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn header_word_decides_test_arity() {
            use crate::abi::{make_header, HDR_MAP, HDR_TUPLE};
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = tuple_test_fn(crate::ssa::PrimOp::TestArity(2));
            let check = |k: u64, shifted: bool| {
                let mut ar = Arena::new();
                let seg = arity_seg(&mut ar, k, shifted);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &arity_cert(), &one)
            };
            assert_eq!(check(make_header(HDR_TUPLE, 2), false), VALID);
            assert_eq!(check(2, true), VALID);
            // Another arity, another subtag, or the unshifted header against the bare arity.
            assert_eq!(check(make_header(HDR_TUPLE, 3), false), CC_DECIDE);
            assert_eq!(check(make_header(HDR_MAP, 2), false), CC_DECIDE);
            assert_eq!(check(2, false), CC_DECIDE);
            assert_eq!(check(make_header(HDR_TUPLE, 2), true), CC_DECIDE);
        }

        /// `IsTaggedTuple`: `r0 & 3 == 2`, `[r0 - 2] == hdr`, `[r0 + 6] == atom`, each `jne ud2`.
        fn tagged_seg(ar: &mut Arena, hdr: u64, atom: u64) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let k3 = ar.imm(3);
            let t = ar.intern(Node::And(r0, k3));
            let two = ar.imm(2);
            let c1 = ar.intern(Node::Sub(t, two));
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.intern(Node::Add(r0, km2));
            let h = ar.intern(in_mem(ha, 8));
            let kh = ar.imm(hdr);
            let c2 = ar.intern(Node::Sub(h, kh));
            let k6 = ar.imm(6);
            let fa = ar.intern(Node::Add(r0, k6));
            let fw = ar.intern(in_mem(fa, 8));
            let ka = ar.imm(atom);
            let c3 = ar.intern(Node::Sub(fw, ka));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 9 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 3),
                    st(StepKind::Branch { cond: eq, then_step: 4, else_step: 8 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c3 }], 5),
                    st(StepKind::Branch { cond: eq, then_step: 6, else_step: 7 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![
                    (6, SegEnd::Return { vals: alloc::vec![r0] }),
                    (7, SegEnd::Unreachable),
                    (8, SegEnd::Unreachable),
                    (9, SegEnd::Unreachable),
                ],
            }
        }

        fn tagged_cert(premises: u32) -> Cert {
            use crate::certfmt::WordPremise;
            let d = |step: u32, count: u32| Decision::FromTgtWord { step, rule: W_HDR_ARITY, first: 0, count };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let pre = |d: Decision, n: u32| {
                let mut p = px(alloc::vec![d]);
                let all = [WordPremise::TgtLit { step: 1, polarity: true }, WordPremise::TgtLit { step: 3, polarity: true }];
                p.word_premises = all[..n as usize].to_vec();
                p
            };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![
                        path(alloc::vec![0, 0, 0], 0, 1),
                        path(alloc::vec![0, 0, 1], 1, 2),
                        path(alloc::vec![0, 1], 1, 2),
                        path(alloc::vec![1], 1, 2),
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![pre(d(5, premises), premises), pre(d(5, 2), 2), pre(d(3, 1), 1), px(alloc::vec![d(1, 0)])],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn header_and_field_decide_tagged_tuples() {
            use crate::abi::{encode_atom, make_header, HDR_TUPLE};
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = tuple_test_fn(crate::ssa::PrimOp::IsTaggedTuple { arity: 3, tag_atom: 7 });
            let check = |hdr: u64, atom: u64, premises: u32| {
                let mut ar = Arena::new();
                let seg = tagged_seg(&mut ar, hdr, atom);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &tagged_cert(premises), &one)
            };
            let (h3, a7) = (make_header(HDR_TUPLE, 3), encode_atom(7));
            assert_eq!(check(h3, a7, 2), VALID);
            // True needs both premises: boxed and the header.
            assert_eq!(check(h3, a7, 1), CC_DECIDE);
            // Another arity or another tag atom decides nothing.
            assert_eq!(check(make_header(HDR_TUPLE, 2), a7, 2), CC_DECIDE);
            assert_eq!(check(h3, encode_atom(8), 2), CC_DECIDE);
        }

        /// `is_list`: `cmp r0, NIL; je yes; t = r0 & 3; cmp t, 1; je yes; ud2`.
        fn list_test_seg(ar: &mut Arena) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let nil = ar.imm(crate::abi::TERM_NIL);
            let c1 = ar.intern(Node::Sub(r0, nil));
            let k3 = ar.imm(3);
            let t = ar.intern(Node::And(r0, k3));
            let one = ar.imm(1);
            let c2 = ar.intern(Node::Sub(t, one));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 5, else_step: 2 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 3),
                    st(StepKind::Branch { cond: eq, then_step: 4, else_step: 6 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![
                    (4, SegEnd::Return { vals: alloc::vec![r0] }),
                    (5, SegEnd::Return { vals: alloc::vec![r0] }),
                    (6, SegEnd::Unreachable),
                ],
            }
        }

        fn list_cert(premises: bool) -> Cert {
            use crate::certfmt::WordPremise;
            let d = |step: u32, count: u32| Decision::FromTgtWord { step, rule: W_TYPE_SET, first: 0, count };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let with_pre = |d: Decision| {
                let mut p = px(alloc::vec![d]);
                if premises {
                    p.word_premises = alloc::vec![WordPremise::TgtLit { step: 1, polarity: false }];
                }
                p
            };
            let n = if premises { 1 } else { 0 };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(alloc::vec![0], 0, 1), path(alloc::vec![1, 0], 0, 1), path(alloc::vec![1, 1], 1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)])],
                paths: alloc::vec![px(alloc::vec![d(1, 0)]), with_pre(d(3, n)), with_pre(d(3, n))],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn type_set_decides_lists_by_either_test() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let f = atom_test_fn(crate::ssa::TypeTest::List);
            let mut ar = Arena::new();
            let seg = list_test_seg(&mut ar);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &list_cert(true), &one), VALID);
            // False needs both tests ruled out: without the `!= NIL` premise it is not decided.
            let mut ar2 = Arena::new();
            let seg2 = list_test_seg(&mut ar2);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &list_cert(false), &one), CC_DECIDE);
            // `is_nonempty_list` is not true on the `== NIL` arm.
            let g = atom_test_fn(crate::ssa::TypeTest::NonEmptyList);
            let mut ar3 = Arena::new();
            let seg3 = list_test_seg(&mut ar3);
            assert_eq!(check_mach(&mut ar3, &g, &any_facts(&g), &[seg3], &list_cert(true), &one), CC_DECIDE);
        }

        #[test]
        fn type_set_decides_immediate_type_tests() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0 };
            let mut ar = Arena::new();
            let seg = atom_test_seg(&mut ar);
            let f = atom_test_fn(crate::ssa::TypeTest::Atom);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &atom_cert(), &one), VALID);
            // `is_pid` has boxed forms (external pids): a failed tag test does not decide false.
            let g = atom_test_fn(crate::ssa::TypeTest::Pid);
            assert_eq!(check_mach(&mut ar, &g, &any_facts(&g), &[seg], &atom_cert(), &one), CC_DECIDE);
        }

        /// The decision rules' guards (mutation-test coverage, RC 2026-12-16): operations out of
        /// a rule's range, missing operands, the literal-pool shortcut of `=:=`, the bounds of
        /// `W_HDR_ARITY`, negated literals, constant decisions and `W_TERM_ADD`'s operation.
        #[test]
        fn rule_guards() {
            use crate::abi::{encode_atom, make_header, HDR_TUPLE};
            let mut ar = Arena::new();
            let eqc = cond_code(Cond::Eq);
            let (wa, wb) = (ar.val(1), ar.val(2));
            let same = ar.intern(Node::SetCC(eqc, wa, wb));
            // `>=` (code 5) is no equality op: the equal-words literal decides nothing about it.
            for op in [OP_CMP + 4, OP_CMP + 5, OP_CMP + 6, OP_CMP - 1] {
                assert!(!term_eq_fast_rule(&mut ar, op, wa, wb, same, true, false), "op {op}");
                assert!(!term_eq_fast_rule(&mut ar, op, wa, wb, same, true, true), "op {op}");
            }
            assert!(term_eq_fast_rule(&mut ar, OP_CMP, wa, wb, same, true, true));
            assert!(!term_eq_fast_rule(&mut ar, OP_CMP, wa, NONE, same, true, true));
            // `=:=` of a literal-pool term: different only by a literal that the other word is an
            // immediate, not by the literal-pool word alone.
            let lp = ar.intern(Node::Literal(3));
            let three = ar.imm(3);
            let tb = ar.alu(AluOp::And, wb, three);
            let ta = ar.alu(AluOp::And, wa, three);
            let imm_b = ar.intern(Node::SetCC(eqc, tb, three));
            let imm_a = ar.intern(Node::SetCC(eqc, ta, three));
            let other = ar.intern(Node::SetCC(eqc, wa, three));
            assert!(term_eq_fast_rule(&mut ar, OP_CMP, lp, wb, imm_b, true, false));
            assert!(term_eq_fast_rule(&mut ar, OP_CMP, wa, lp, imm_a, true, false));
            assert!(!term_eq_fast_rule(&mut ar, OP_CMP, lp, wb, other, true, false));
            assert!(!term_eq_fast_rule(&mut ar, OP_CMP, wa, lp, other, true, false));
            assert!(!term_eq_fast_rule(&mut ar, OP_CMP, lp, wb, imm_a, true, false));
            assert!(!term_eq_fast_rule(&mut ar, OP_CMP + 2, lp, wb, imm_b, true, false));
            // `term_cmp_rule`: compare ops 0..=5 only.
            let tc = ar.intern(Node::Opaque(OPQ_TERM_CMP, wa, wb));
            let z = ar.imm(0);
            let tz = ar.intern(Node::SetCC(eqc, tc, z));
            assert!(term_cmp_rule(&mut ar, OP_CMP + 2, wa, wb, tz, true, true, 0));
            assert!(!term_cmp_rule(&mut ar, OP_CMP + 6, wa, wb, tz, true, true, 0));
            assert!(!term_cmp_rule(&mut ar, OP_CMP + 6, wa, wb, tz, true, false, 0));
            assert!(!term_cmp_rule(&mut ar, OP_CMP + 2, wa, NONE, tz, true, true, 0));
            // `lit_says`: a missing operand says nothing, whatever the literal (here node 0,
            // the id a refused intern returns); a negated literal is the complementary compare.
            let mut a0 = Arena::new();
            let x0 = a0.val(1);
            let n0 = a0.intern(Node::SetCC(eqc, x0, x0));
            assert!(!lit_says(&mut a0, 0, true, eqc, NONE, x0, true));
            assert!(!lit_says(&mut a0, 0, true, eqc, x0, NONE, true));
            assert!(lit_says(&mut a0, n0, true, eqc, x0, x0, true));
            let ltc = cond_code(Cond::Lt);
            let ne = ar.intern(Node::SetCC(cond_code(Cond::Ne), wa, wb));
            let ge = ar.intern(Node::SetCC(cond_code(Cond::Ge), wa, wb));
            assert!(!lit_says(&mut ar, ne, false, ltc, wa, wb, true));
            assert!(!lit_says(&mut ar, ne, true, ltc, wa, wb, false));
            assert!(lit_says(&mut ar, ge, false, ltc, wa, wb, true));
            assert!(lit_says(&mut ar, ne, false, eqc, wa, wb, true));
            assert_eq!(negate(cond_code(Cond::Lt)), cond_code(Cond::Ge));
            assert_eq!(negate(cond_code(Cond::Ult)), cond_code(Cond::Uge));
            assert_eq!(negate(cond_code(Cond::Gt)), cond_code(Cond::Le));
            // `says_ne`: `Ne` true or `Eq` false, either operand order, those two words only.
            let mut l = Lits::new();
            l.push(ne, true);
            assert!(says_ne(&ar, &l, wa, wb) && says_ne(&ar, &l, wb, wa));
            assert!(!says_ne(&ar, &l, wa, wa) && !says_ne(&ar, &l, wb, wb));
            let wc = ar.val(3);
            assert!(!says_ne(&ar, &l, wa, wc) && !says_ne(&ar, &l, wc, wb));
            let mut l2 = Lits::new();
            l2.push(same, false);
            assert!(says_ne(&ar, &l2, wb, wa));
            let mut l3 = Lits::new();
            l3.push(same, true);
            l3.push(ne, false);
            assert!(!says_ne(&ar, &l3, wa, wb));
            // `W_HDR_ARITY`: `TestArity` sizes outside `0 .. 2^30`, `IsTaggedTuple` arity 0 or
            // past 2^24, refused even with a matching header literal.
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.add(wa, km2, false);
            let hw = ar.intern(Node::Load(ha, 0));
            let k6 = ar.imm(6);
            let fa = ar.add(wa, k6, false);
            let fw = ar.intern(Node::Load(fa, 0));
            let lit = |ar: &mut Arena, x: u32, k: u64| {
                let kn = ar.imm(k);
                ar.intern(Node::SetCC(eqc, x, kn))
            };
            let int = |ar: &mut Arena, n: i64| ar.intern(Node::Int(n));
            let none = Lits::new();
            for n in [-1i64, 0x4000_0000] {
                let p = int(&mut ar, n);
                let lh = lit(&mut ar, hw, make_header(HDR_TUPLE, n as u64));
                assert!(!hdr_arity_rule(&mut ar, &none, OP_TEST_ARITY, wa, p, true, lh, true, 0), "{n}");
                assert!(!hdr_arity_rule(&mut ar, &none, OP_TEST_ARITY, wa, p, false, lh, false, 0), "{n}");
            }
            let p_ok = int(&mut ar, 0x3FFF_FFFF);
            let l_ok = lit(&mut ar, hw, make_header(HDR_TUPLE, 0x3FFF_FFFF));
            assert!(hdr_arity_rule(&mut ar, &none, OP_TEST_ARITY, wa, p_ok, true, l_ok, true, 0));
            let k3 = ar.imm(3);
            let tag = ar.alu(AluOp::And, wa, k3);
            let bxk = ar.imm(2);
            let tag_lit = ar.intern(Node::SetCC(eqc, tag, bxk));
            for (arity, atom) in [(0u64, 7u64), (0x100_0000, 7), (2, 0x100_0000)] {
                let p = int(&mut ar, ((arity << 32) | atom) as i64);
                let lh = lit(&mut ar, hw, make_header(HDR_TUPLE, arity));
                let lf = lit(&mut ar, fw, encode_atom((atom & 0xFF_FFFF) as u32));
                let mut pre = Lits::new();
                pre.push(tag_lit, true);
                pre.push(lh, true);
                assert!(!hdr_arity_rule(&mut ar, &pre, OP_IS_TAGGED_TUPLE, wa, p, true, lf, true, 0), "{arity} {atom}");
                assert!(!hdr_arity_rule(&mut ar, &pre, OP_IS_TAGGED_TUPLE, wa, p, false, lh, false, 0), "{arity} {atom}");
            }
            // `W_TERM_ADD` decides `Fails(ADD_TERM / SUB_TERM)` only, not `Fails(ADD_I64)`.
            let ps = test_p(Lits::new());
            let f15 = ar.imm(15);
            let sa = ar.alu(AluOp::And, wa, f15);
            let sb = ar.alu(AluOp::And, wb, f15);
            let la = ar.intern(Node::SetCC(eqc, sa, f15));
            let lb = ar.intern(Node::SetCC(eqc, sb, f15));
            let b15 = ar.add(wb, f15, true);
            let sum = ar.intern(Node::Add(wa, b15));
            let kn = ar.imm(cond_code(Cond::NoOvf) as u64);
            let nov = ar.intern(Node::Opaque(OPQ_FLAGS_COND, kn, sum));
            let mut pre = Lits::new();
            pre.push(la, true);
            pre.push(lb, true);
            pre.push(nov, true);
            let mut w = 0u64;
            for (op, ok) in [(OP_ADD_TERM, true), (OP_ADD_I64, false), (OP_SUB_I64, false)] {
                let cnd = ar.intern(Node::Fails(op, wa, wb));
                assert_eq!(word_rule(&mut ar, &ps, &pre, crate::certcheck_word::W_TERM_ADD, cnd, false, nov, true, 0, &mut w), ok, "op {op}");
            }
            // A constant decision: the constant's own value only.
            let t = ar.intern(Node::BoolC(true));
            let px0 = px(Vec::new());
            assert!(justifies(&mut ar, &ps, &px0, Decision::Const, t, true, &mut w));
            assert!(!justifies(&mut ar, &ps, &px0, Decision::Const, t, false, &mut w));
            assert!(!justifies(&mut ar, &ps, &px0, Decision::Const, wa, true, &mut w));
        }

        fn test_p(lits: Lits) -> P {
            P {
                env: Vec::new(),
                readable: Vec::new(),
                lits,
                lit_at: Vec::new(),
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 0,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                bar_res: Vec::new(),
                decided: Vec::new(),
                facts: Vec::new(),
            }
        }
    }
}

/// State helpers pinned (mutation-test coverage, RC 2026-12-16): the register file's sorted
/// search, read leaves, narrow reads and writes, object sizes, raw flags shapes, and the memo of
/// `subst` over a wide DAG.
#[cfg(test)]
mod state_tests {
    use super::*;

    #[test]
    fn register_file_is_a_sorted_map() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let order = [9u32, 3, 15, 0, 7, 12, 1, 14, 5, 11, 2, 13, 4, 10, 6, 8];
        for &r in &order {
            let v = ar.imm(100 + r as u64);
            reg_set(&mut st, r, v);
        }
        for &r in &order {
            let v = reg_get(&mut ar, &mut st, r);
            assert_eq!(ar.imm_of(v), Some(100 + r as u64), "r{r}");
        }
        // Overwrite: still one entry per register, the latest value.
        for &r in &order {
            let v = ar.imm(200 + r as u64);
            reg_set(&mut st, r, v);
        }
        assert_eq!(st.regs.len(), order.len());
        for w in st.regs.windows(2) {
            assert!(w[0].0 < w[1].0);
        }
        for &r in &order {
            let v = reg_get(&mut ar, &mut st, r);
            assert_eq!(ar.imm_of(v), Some(200 + r as u64), "r{r}");
        }
        // An unbound register: a fresh node, the same on the second read.
        let a = reg_get(&mut ar, &mut st, 40);
        let b = reg_get(&mut ar, &mut st, 40);
        assert_eq!(a, b);
        assert!(matches!(ar.get(a), Node::Fresh(_)));
        assert_eq!(find_reg(&st.regs, 7), 7);
        assert_eq!(find_reg(&st.regs, 39), 16);
    }

    #[test]
    fn read_leaves() {
        let mut ar = Arena::new();
        let a = ar.imm(64);
        assert_eq!(leaf(in_reg(5)), Some(Leaf::Reg(5)));
        assert_eq!(leaf(in_flags()), Some(Leaf::Flags));
        assert_eq!(leaf(in_mem(a, 8)), Some(Leaf::Mem(a, 8)));
        assert_eq!(leaf(in_mem(a, 1)), Some(Leaf::Mem(a, 1)));
        assert_eq!(leaf(Node::Opaque(OPQ_IN_MEM + 255, a, NONE)), Some(Leaf::Mem(a, 255)));
        assert_eq!(leaf(Node::Opaque(OPQ_IN_MEM + 256, a, NONE)), None);
        assert_eq!(leaf(Node::Opaque(OPQ_IN_MEM + 8, a, a)), None);
        assert_eq!(leaf(Node::Opaque(OPQ_IN_REG + IN_REG_LIMIT, NONE, NONE)), None);
        assert_eq!(leaf(Node::Opaque(OPQ_IN_REG + 3, a, NONE)), None);
        assert_eq!(leaf(Node::Opaque(OPQ_IN_REG + 3, NONE, a)), None);
        assert_eq!(leaf(Node::Opaque(OPQ_IN_FLAGS, a, NONE)), None);
        assert_eq!(leaf(Node::Opaque(OPQ_IN_MEM - 1, a, NONE)), None);
        assert_eq!(leaf(Node::Add(a, a)), None);
    }

    #[test]
    fn narrow_reads_and_writes() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        st.epoch = 3;
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm((-8i64) as u64);
        let a = ar.add(sp, k, false);
        let e = ar.imm(3);
        let n4 = ar.intern(Node::Opaque(OPQ_LOAD_NARROW + 4, a, e));
        assert_eq!(mem_read(&mut ar, &st, a, 4), n4);
        let n8 = ar.intern(Node::Load(a, 3));
        assert_eq!(mem_read(&mut ar, &st, a, 8), n8);
        // A word written at the same address (another node, same base and offset) is read back.
        let v = ar.imm(77);
        st.mem.push((a, 8, v));
        let k2 = ar.imm((-8i64) as u64);
        let a2 = ar.intern(Node::Add(sp, k2));
        assert_eq!(mem_read(&mut ar, &st, a2, 8), v);
        // A narrow write: refused, and `narrow_mem` says so.
        assert!(narrow_mem(&Write { loc: Loc::Mem { addr: a, width: 4 }, val: v }));
        assert!(!narrow_mem(&Write { loc: Loc::Mem { addr: a, width: 8 }, val: v }));
        assert!(!narrow_mem(&Write { loc: Loc::Reg(0), val: v }));
        let mut st2 = MState::new();
        assert!(!apply_writes(&mut ar, &mut st2, &[Write { loc: Loc::Mem { addr: a, width: 4 }, val: v }]));
        assert!(apply_writes(&mut ar, &mut st2, &[Write { loc: Loc::Mem { addr: a, width: 8 }, val: v }]));
        // A write whose address, or whose value, reads memory a write in between may alias
        // (`NONE`) is refused, whatever the other one resolves to: a write to an unknown address
        // is never applied and forgotten.
        let mut st3 = MState::new();
        let (x1, x2) = (ar.val(1), ar.val(2));
        reg_set(&mut st3, 1, x1);
        reg_set(&mut st3, 2, x2);
        st3.mem.push((x1, 8, v));
        let r1 = ar.intern(in_reg(1));
        let r2 = ar.intern(in_reg(2));
        let at_r2 = ar.intern(in_mem(r2, 8));
        assert_eq!(subst(&mut ar, &mut st3, at_r2), NONE);
        let mut s4 = st3.clone();
        assert!(!apply_writes(&mut ar, &mut s4, &[Write { loc: Loc::Mem { addr: at_r2, width: 8 }, val: r1 }]));
        let mut s5 = st3.clone();
        assert!(!apply_writes(&mut ar, &mut s5, &[Write { loc: Loc::Mem { addr: r1, width: 8 }, val: at_r2 }]));
        let mut s6 = st3.clone();
        assert!(!apply_writes(&mut ar, &mut s6, &[Write { loc: Loc::Reg(3), val: at_r2 }]));
        let mut s7 = st3.clone();
        assert!(apply_writes(&mut ar, &mut s7, &[Write { loc: Loc::Mem { addr: r1, width: 8 }, val: r2 }]));
    }

    #[test]
    fn object_sizes_take_the_largest_known() {
        assert_eq!(size_of_obj(&[(4, 3), (5, 9), (4, 2)], 4), 3);
        assert_eq!(size_of_obj(&[(4, 3), (5, 9)], 5), 9);
        assert_eq!(size_of_obj(&[(5, 9)], 4), 1);
        assert_eq!(size_of_obj(&[(4, 1)], 4), 1);
        assert_eq!(size_of_obj(&[], 4), 1);
    }

    /// Flags writes keep their raw `Sub` / `Add` shape (operands substituted, in order).
    #[test]
    fn flags_keep_their_raw_shape() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let (x, y) = (ar.fresh(), ar.fresh());
        reg_set(&mut st, 0, x);
        reg_set(&mut st, 1, y);
        let (r0, r1) = (ar.intern(in_reg(0)), ar.intern(in_reg(1)));
        let k = ar.imm(5);
        for (sub, a, b) in [(false, r1, r0), (true, r1, r0), (false, r0, k)] {
            let n = if sub { ar.intern(Node::Sub(a, b)) } else { ar.intern(Node::Add(a, b)) };
            assert!(apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Flags, val: n }]));
            let (sa, sb) = (if a == r0 { x } else if a == r1 { y } else { a }, if b == r0 { x } else if b == r1 { y } else { b });
            let want = if sub { Node::Sub(sa, sb) } else { Node::Add(sa, sb) };
            assert_eq!(ar.get(st.flags), want);
        }
    }

    /// `subst` over a DAG wider than a few nodes: every leaf replaced, shared nodes once.
    #[test]
    fn subst_over_a_wide_dag() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let mut want = ar.imm(0);
        let mut tree = ar.imm(0);
        let mut vals = Vec::new();
        for r in 0..24u32 {
            let v = ar.fresh();
            vals.push(v);
            reg_set(&mut st, r, v);
        }
        for r in 0..24u32 {
            let l = ar.intern(in_reg(r));
            let sh = ar.intern(Node::Xor(l, l));
            tree = ar.intern(Node::Or(tree, sh));
            let t = ar.intern(Node::Mul(l, l));
            tree = ar.intern(Node::And(tree, t));
            let v = vals[r as usize];
            let ws = ar.alu(crate::mach::AluOp::Xor, v, v);
            want = ar.alu(crate::mach::AluOp::Or, want, ws);
            let wt = ar.alu(crate::mach::AluOp::Mul, v, v);
            want = ar.alu(crate::mach::AluOp::And, want, wt);
        }
        let got = subst(&mut ar, &mut st, tree);
        assert_ne!(got, NONE);
        assert_eq!(got, want);
    }
}
