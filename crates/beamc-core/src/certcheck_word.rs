//! Word expansion of the small checker's SSA → Mach side (`wexpand`, P1; V2 12-11 20:24).
//!
//! `wexpand(ar, lits, n, epoch, work)` maps a value-layer node `n` (built by `instr_sym` over
//! `Node::Val` leaves) to the machine word that represents it, bottom-up, one fixed row per node
//! kind (`W_*`, numbered as the prototype's `R_*` rules, B3's L2 table). A row whose premises are
//! not **members** of the path's literal set `lits` does not apply and the expansion fails
//! (`NONE`): fail-closed, nothing is skipped and nothing is searched. Every node visited is
//! charged to `work` (the checker's `MAX_WORK_FACTOR` budget).
//!
//! Leaves: `Val(u)` is its own word (`Node::Val` denotes the value's representation in the
//! current heap: a term word for `Term`, the raw bits for `I64` / `F64`, 0/1 for `Bool`).
//!
//! | row | node | word | premises |
//! |---|---|---|---|
//! | `W_CONST` (7) | `Int c` (fixnum) / `AtomC a` / `NilC` / `I64C` / `BoolC` / `F64C` | `(c << 4) \| 15` / `(a << 6) \| 0x0B` / `0x1B` / bits / 0, 1 / bits | `Int`: `-2^59 <= c < 2^59` |
//! | `W_CONST` (7) | `LitC n` (a literal-pool term) | `Literal n` (`beamc_lit_n`, the literal's tagged word) | — |
//! | `W_I64_ARITH` | `ADD_I64[_WRAP]`, `SUB_I64[_WRAP]` | `a ± b` | checked forms: their no-failure literal (the row ran) |
//! | `W_TERM_ADD` (1) | `ADD_TERM a b` | `a + b - 15` | `small a`, `small b`, `¬ovf(a + (b - 15))` |
//! | `W_TERM_SUB` (2) | `SUB_TERM a b` | `a - (b - 15)` | `small a`, `small b`, `¬ovf(a - (b - 15))` |
//! | `W_I64_CMP` (6) | `EQ_I64` / `LT_I64` | `SetCC(Eq / Lt, a, b)` | — |
//! | `W_TUPLE_GET` (3) | `TUPLE_GET t i` | `Load(t + 8(i + 1) - 2, e)` | (the row's guard decided on the path) |
//! | `W_CONS_GET` (4) | `CONS_HEAD l` / `CONS_TAIL l` | `Load(l - 1, e)` / `Load(l + 7, e)` | (as above) |
//! | `W_UNBOX` (18) | `UNBOX_I64 x` | `x >>ₐ 4` | `small x` |
//! | `W_BOX_SMALL` (16) | `BOX_I64 x` | `(x << 4) \| 15` | `x` constant in range, or `(x << 4) >>ₐ 4 = x` literal |
//!
//! `small x` (`W_SMALL_TAG_AND`, 0): `x` a constant with tag 15, or a literal
//! `SetCC(Eq, And(x, 15), 15)` / `SetCC(Eq, And(And(x, y), 15), 15)` (either operand) holds.

#![allow(clippy::collapsible_if, clippy::collapsible_else_if, clippy::single_match, clippy::match_like_matches_macro, clippy::manual_range_contains)]

use crate::abi::{TAG_ATOM, TERM_NIL};
use crate::mach::{AluOp, Cond, ShiftOp};
use crate::ssa_sym::ssa::{
    OP_ADD_I64, OP_ADD_I64_WRAP, OP_ADD_TERM, OP_BOX_I64, OP_CONS_HEAD, OP_CONS_TAIL, OP_EQ_I64,
    OP_LT_I64, OP_MUL_I64, OP_MUL_I64_WRAP, OP_MUL_TERM, OP_SUB_I64, OP_SUB_I64_WRAP, OP_SUB_TERM,
    OP_TUPLE_GET, OP_UNBOX_I64,
};
use crate::ssa_sym::sym::{cond_code, Arena, Node, NONE};
use alloc::vec::Vec;

pub const W_SMALL_TAG_AND: u16 = 0;
pub const W_TERM_ADD: u16 = 1;
pub const W_TERM_SUB: u16 = 2;
pub const W_TUPLE_GET: u16 = 3;
pub const W_CONS_GET: u16 = 4;
pub const W_I64_CMP: u16 = 6;
pub const W_CONST: u16 = 7;
/// `=:=` / `=/=` against an immediate word is word equality (prototype `R_EXACT_EQ`).
pub const W_EXACT_EQ_IMM: u16 = 11;
/// Term `<` of two smalls is the signed word order (prototype `R_TERM_ORDER`).
pub const W_TERM_ORDER: u16 = 20;
pub const W_BOX_SMALL: u16 = 16;
pub const W_UNBOX: u16 = 18;
/// Not in the prototype's table: `ADD/SUB_I64` words are the machine sum (L1 `add` rows).
pub const W_I64_ARITH: u16 = 23;
/// Tuple arity tests (`TestArity`, `IsTaggedTuple`, and `is_tuple` decided by an exact
/// header): the header word `[w - 2]` equals `make_header(HDR_TUPLE, n)`.
pub const W_HDR_ARITY: u16 = 26;
/// A type test from its representation table (`certcheck_mach::type_shape`): immediate tag
/// tests and the boxed header subtags of the type. (Replaces the earlier `W_TAG_BITS` (9) and
/// `W_HDR_SUBTAG` (25), which are retired: a decision naming them is refused.)
pub const W_TYPE_SET: u16 = 27;
/// A term comparison `Cmp(c)(a, b)` decided on `beamrt_bif_cmp`'s result: the literal is the
/// sign test of `TermCmp(exact, wa, wb, e)` against 0 (`<`: `Lt`; `>=`: not `Lt`; `==` / `=:=`:
/// `Eq`; `/=` / `=/=`: not `Eq`), `exact` set for `=:=` / `=/=` (R-RT-BifCmp).
pub const W_TERM_CMP: u16 = 28;
/// The decided condition is the target literal itself (same interned node, same polarity): a
/// BIF call's exception check `SetCC(Eq, r, THE_NON_VALUE)` on its barrier result word (U1).
pub const W_LIT_SAME: u16 = 29;
/// A boolean `Val(dst)` produced by a `B_PRIM` barrier whose opcode (`imm[0]`) is an admitted
/// `PrimResult::Query` primitive: the barrier leaves `0` for `false` and `1` for `true` in
/// `Val(dst)`, so a target comparison of `Val(dst)` against `0` or `1` decides `cond`.
pub const W_PRIM_BOOL: u16 = 30;
/// Inline `is_function(fun, arity)` fast path: premises say `fun` is a boxed `HDR_FUN` closure
/// (and `arity`, if dynamic, is a small integer), and the literal compares the 4-byte entry arity
/// at `[Load(fun + 6, ep) + 24]` against `arity >> SMALL_SHIFT` (or its constant small value).
pub const W_FUN_ARITY: u16 = 31;

/// Bound on the nodes one expansion visits.
const MAX_EXPAND: usize = 4096;

/// The path's known literals: `(node, polarity)`, the node a resolved tgt branch condition
/// (`SetCC` / an opaque flags condition) or a failure predicate.
pub struct Lits {
    pub v: Vec<(u32, bool)>,
}

impl Lits {
    pub fn new() -> Lits {
        Lits { v: Vec::new() }
    }
    pub fn push(&mut self, n: u32, pol: bool) {
        self.v.push((n, pol));
    }
    pub fn has(&self, n: u32, pol: bool) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < self.v.len() {
            if self.v[i].0 == n && self.v[i].1 == pol {
                found = true;
            }
            i += 1;
        }
        found
    }
}

impl Default for Lits {
    fn default() -> Self {
        Lits::new()
    }
}

fn eq_lit(ar: &mut Arena, lits: &Lits, a: u32, b: u32) -> bool {
    if a == NONE || b == NONE {
        return false;
    }
    let c = cond_code(Cond::Eq);
    let ne = cond_code(Cond::Ne);
    let x = ar.intern(Node::SetCC(c, a, b));
    let y = ar.intern(Node::SetCC(c, b, a));
    let nx = ar.intern(Node::SetCC(ne, a, b));
    let ny = ar.intern(Node::SetCC(ne, b, a));
    lits.has(x, true) || lits.has(y, true) || lits.has(nx, false) || lits.has(ny, false)
}

/// `small x` (`W_SMALL_TAG_AND`): a constant with tag 15, or a tag test literal on `x` alone or
/// on `x & y`.
/// Some literal of `lits` says `p == q` holds (`SetCC(Eq, p, q)` true or `SetCC(Ne, p, q)`
/// false, either operand order).
pub fn says_eq(ar: &Arena, lits: &Lits, p: u32, q: u32) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < lits.v.len() && !found {
        let (n, pol) = lits.v[i];
        if let Node::SetCC(c, a, b) = ar.get(n) {
            let holds_eq = (c == cond_code(Cond::Eq) && pol) || (c == cond_code(Cond::Ne) && !pol);
            found = holds_eq && ((a == p && b == q) || (a == q && b == p));
        }
        i += 1;
    }
    found
}

pub fn is_small(ar: &mut Arena, lits: &Lits, x: u32) -> bool {
    if let Some(c) = ar.imm_of(x) {
        return c & 0xF == 0xF;
    }
    let f = ar.imm(15);
    let mut found = false;
    let mut i = 0;
    while i < lits.v.len() && !found {
        let (n, pol) = lits.v[i];
        if let Node::SetCC(c, p, q) = ar.get(n) {
            let holds_eq = (c == cond_code(Cond::Eq) && pol) || (c == cond_code(Cond::Ne) && !pol);
            if holds_eq && (p == f || q == f) {
                let t = if q == f { p } else { q };
                if let Node::And(r, s) = ar.get(t) {
                    let tested = if s == f {
                        r
                    } else if r == f {
                        s
                    } else {
                        NONE
                    };
                    if tested == x {
                        found = true;
                    } else if tested != NONE {
                        if let Node::And(u, w) = ar.get(tested) {
                            if u == x || w == x {
                                found = true;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    found
}

/// `¬ovf` of the machine sum `a + b` (`neg`: `a - b`): an `Add` flags literal for `+`, a
/// compare literal for `-`, with condition `NoOvf` holding (or `Ovf` not holding).
pub fn no_ovf(ar: &mut Arena, lits: &Lits, a: u32, b: u32, neg: bool) -> bool {
    let no = cond_code(Cond::NoOvf) as u64;
    let ov = cond_code(Cond::Ovf) as u64;
    if neg {
        let n1 = ar.intern(Node::SetCC(no as u8, a, b));
        let n2 = ar.intern(Node::SetCC(ov as u8, a, b));
        lits.has(n1, true) || lits.has(n2, false)
    } else {
        let s1 = ar.intern(Node::Add(a, b));
        let s2 = ar.intern(Node::Add(b, a));
        let kn = ar.imm(no);
        let ko = ar.imm(ov);
        let mut ok = false;
        let sums = [s1, s2];
        let mut i = 0;
        while i < 2 {
            let p = ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, kn, sums[i]));
            let q = ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, ko, sums[i]));
            if lits.has(p, true) || lits.has(q, false) {
                ok = true;
            }
            i += 1;
        }
        ok
    }
}

/// `¬ovf` of the machine signed product `a * b`: a `Mul` flags literal with condition `MulOvf`
/// not holding.
pub fn no_ovf_mul(ar: &mut Arena, lits: &Lits, a: u32, b: u32) -> bool {
    let km = ar.imm(cond_code(Cond::MulOvf) as u64);
    let m1 = ar.intern(Node::Mul(a, b));
    let m2 = ar.intern(Node::Mul(b, a));
    let p1 = ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, km, m1));
    let p2 = ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, km, m2));
    lits.has(p1, false) || lits.has(p2, false)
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
    insert_pair(memo, i, (x, r));
}

/// `v.insert(i, x)` (`i <= v.len()`, panics otherwise), written as a push and a shift: the Aeneas
/// model of `Vec::insert` requires `i < len` and so refuses the insertion at the end that every
/// first `memo_put` / new register makes (it would make the checkers' extracted models fail
/// where the Rust succeeds).
pub(crate) fn insert_pair(v: &mut Vec<(u32, u32)>, i: usize, x: (u32, u32)) {
    v.push(x);
    let mut k = v.len() - 1;
    while k > i {
        let prev = v[k - 1];
        v[k] = prev;
        k -= 1;
    }
    v[i] = x;
}

/// Value operands of a value node that expand first (`Op` operands; a `TUPLE_GET` index stays a
/// value-level `Int`).
fn kids(ar: &Arena, n: u32) -> [u32; 2] {
    match ar.get(n) {
        Node::Op(op, a, b) => {
            if op == OP_TUPLE_GET {
                [a, NONE]
            } else {
                [a, b]
            }
        }
        _ => [NONE, NONE],
    }
}

/// The word of `n` with expanded operands (`memo`); `NONE` when no row applies.
fn row(ar: &mut Arena, lits: &Lits, alive: &[u32], memo: &[(u32, u32)], n: u32, epoch: u32) -> u32 {
    match ar.get(n) {
        // A leaf is its own word only while it is alive in `epoch` (`alive`, WORD-ALIVE): a
        // value the epoch's collections did not keep has no word in it (fail-closed).
        Node::Val(_) => alive_leaf(alive, n),
        // A barrier's result (`Arena::fresh`, shared by the paired src row and tgt barrier) is
        // a leaf like `Val`: the value and the word the call left in its result location.
        Node::Fresh(_) => alive_leaf(alive, n),
        Node::Int(c) => {
            if c >= -(1i64 << 59) && c < (1i64 << 59) {
                ar.imm(((c as u64) << 4) | 0xF)
            } else {
                NONE
            }
        }
        Node::AtomC(a) => ar.imm(((a as u64) << 6) | TAG_ATOM),
        Node::NilC => ar.imm(TERM_NIL),
        Node::I64C(c) => ar.imm(c as u64),
        Node::BoolC(b) => ar.imm(if b { 1 } else { 0 }),
        Node::F64C(b) => ar.imm(b),
        // A literal-pool term's word is its symbol `beamc_lit_n`: Mach materialises a pointer
        // literal by `LeaSym Literal(n)`, and the symbol is defined only for pointer literals,
        // at the object's place plus its primary tag (`encode::emit_data_tables` literal symbols,
        // `encode/verify/lits.rs` `object`: tag `offset % 8`). Immediate literals are emitted
        // as immediates, never as `Literal(n)`, so they match nothing (fail closed).
        Node::LitC(n) => ar.intern(Node::Literal(n)),
        Node::Op(op, a0, b0) => {
            let a = if a0 == NONE { NONE } else { memo_get(memo, a0) };
            let b = if b0 == NONE || op == OP_TUPLE_GET { NONE } else { memo_get(memo, b0) };
            if op == OP_ADD_I64 || op == OP_ADD_I64_WRAP {
                ar.add(a, b, false)
            } else if op == OP_SUB_I64 || op == OP_SUB_I64_WRAP {
                ar.add(a, b, true)
            } else if op == OP_MUL_I64 || op == OP_MUL_I64_WRAP {
                ar.alu(AluOp::Mul, a, b)
            } else if op == OP_ADD_TERM || op == OP_SUB_TERM || op == OP_MUL_TERM {
                let f = ar.imm(15);
                let b15 = ar.add(b, f, true);
                if !(is_small(ar, lits, a) && is_small(ar, lits, b)) {
                    NONE
                } else if op == OP_ADD_TERM {
                    if no_ovf(ar, lits, a, b15, false) {
                        ar.add(a, b15, false)
                    } else {
                        NONE
                    }
                } else if op == OP_SUB_TERM {
                    if no_ovf(ar, lits, a, b15, true) {
                        ar.add(a, b15, true)
                    } else {
                        NONE
                    }
                } else {
                    let a4 = ar.shift(ShiftOp::Sar, a, 4);
                    if no_ovf_mul(ar, lits, a4, b15) {
                        let p = ar.alu(AluOp::Mul, a4, b15);
                        ar.alu(AluOp::Or, p, f)
                    } else {
                        NONE
                    }
                }
            } else if op == OP_EQ_I64 || op == OP_LT_I64 {
                let c = if op == OP_EQ_I64 { Cond::Eq } else { Cond::Lt };
                ar.intern(Node::SetCC(cond_code(c), a, b))
            } else if op == OP_TUPLE_GET {
                match ar.get(b0) {
                    Node::Int(i) => {
                        if i >= 0 {
                            let d = ar.imm((8 * (i as u64 + 1)).wrapping_sub(2));
                            let addr = ar.add(a, d, false);
                            ar.intern(Node::Load(addr, epoch))
                        } else {
                            NONE
                        }
                    }
                    _ => NONE,
                }
            } else if op == OP_CONS_HEAD || op == OP_CONS_TAIL {
                let d = if op == OP_CONS_HEAD { 1u64.wrapping_neg() } else { 7 };
                let dd = ar.imm(d);
                let addr = ar.add(a, dd, false);
                ar.intern(Node::Load(addr, epoch))
            } else if op == OP_UNBOX_I64 {
                if is_small(ar, lits, a) {
                    ar.shift(ShiftOp::Sar, a, 4)
                } else {
                    NONE
                }
            } else if op == OP_BOX_I64 {
                let shl = ar.shift(ShiftOp::Shl, a, 4);
                let back = ar.shift(ShiftOp::Sar, shl, 4);
                let fits = match ar.imm_of(a) {
                    Some(c) => (c as i64) >= -(1i64 << 59) && (c as i64) < (1i64 << 59),
                    None => false,
                };
                if fits || eq_lit(ar, lits, back, a) {
                    let f = ar.imm(15);
                    ar.alu(AluOp::Or, shl, f)
                } else {
                    NONE
                }
            } else {
                NONE
            }
        }
        _ => NONE,
    }
}

/// `n` if the leaf `n` is in `alive` (linear scan), else `NONE`.
pub fn alive_leaf(alive: &[u32], n: u32) -> u32 {
    let mut found = false;
    let mut i = 0;
    while i < alive.len() && !found {
        found = alive[i] == n;
        i += 1;
    }
    if found {
        n
    } else {
        NONE
    }
}

/// The machine word representing value node `n` on this path (memory reads in epoch `epoch`),
/// or `NONE` (fail-closed). `alive`: the `Val` / `Fresh` leaves alive in `epoch` (WORD-ALIVE);
/// a leaf outside it has no word. Charges one unit of `work` per node visited.
pub fn wexpand(ar: &mut Arena, lits: &Lits, alive: &[u32], n: u32, epoch: u32, work: &mut u64) -> u32 {
    wexpand_from(ar, lits, alive, &[], n, epoch, work)
}

/// `wexpand` where the value nodes of `seed` (`(node, word)`, sorted by node) already have a
/// word in `epoch`: the names a collection gave them (`certcheck_mach`'s `moved_words`).
pub fn wexpand_from(ar: &mut Arena, lits: &Lits, alive: &[u32], seed: &[(u32, u32)], n: u32, epoch: u32, work: &mut u64) -> u32 {
    if n == NONE {
        return NONE;
    }
    let mut memo: Vec<(u32, u32)> = seed.to_vec();
    let mut stack: Vec<u32> = Vec::new();
    stack.push(n);
    let mut len = 1usize;
    let mut bad = false;
    let mut visits = 0usize;
    while len > 0 && !bad {
        let top = stack[len - 1];
        visits += 1;
        *work += 1;
        if visits > MAX_EXPAND {
            bad = true;
        } else if memo_get(&memo, top) != NONE {
            len -= 1;
        } else {
            let ks = kids(ar, top);
            let mut pending = false;
            let mut k = 0;
            while k < 2 {
                let c = ks[k];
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
                let r = row(ar, lits, alive, &memo, top, epoch);
                if r == NONE {
                    bad = true;
                } else {
                    memo_put(&mut memo, top, r);
                    len -= 1;
                }
            }
        }
    }
    if bad || ar.overflow {
        NONE
    } else {
        memo_get(&memo, n)
    }
}


// ---- shared with `certcheck_mach` / `certcheck_derive` ----

/// `(exact, a, b, epoch, writes)` of a resolved term comparison `n`, if it is one.
pub fn term_cmp_of(n: Node) -> Option<(u32, u32, u32, u32, u32)> {
    match n {
        Node::Opaque(k, a, b) => {
            if k >= crate::certcheck_mach::OPQ_TERM_CMP && k - crate::certcheck_mach::OPQ_TERM_CMP < 2 * crate::certcheck_mach::TERM_CMP_EPOCHS * crate::certcheck_mach::TERM_CMP_WRITES {
                let x = k - crate::certcheck_mach::OPQ_TERM_CMP;
                let y = x / 2;
                Some((x % 2, a, b, y / crate::certcheck_mach::TERM_CMP_WRITES, y % crate::certcheck_mach::TERM_CMP_WRITES))
            } else {
                None
            }
        }
        _ => None,
    }
}


fn contains_u32(xs: &[u32], x: u32) -> bool {
    let mut b = false;
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == x {
            b = true;
        }
        i += 1;
    }
    b
}

/// A row of `type_shape`: the immediate tests and the boxed subtags.
pub type TypeShape = (&'static [(u64, u64)], &'static [u64]);

/// **The type representation table** (`W_TYPE_SET`), one row per `type_test_code`: the
/// immediate tag tests `(mask, imm)` (`w & mask == imm`; `mask = u64::MAX`: `w == imm`) any of
/// which makes the value of the type, and the header subtags `S` of its boxed forms (`w`
/// boxed and `[w - 2] & HDR_SUBTAG_MASK ∈ S`). A value is of the type iff one immediate test
/// holds or it is boxed with a subtag in `S`. Shared with the Lean side (`typeShape`).
/// `Binary` / `Bitstring` (the match-context flag and bit size) are not in the table.
pub fn type_shape(code: u16) -> Option<TypeShape> {
    use crate::abi::*;
    // `false` and `true` differ in bit `IMMED2_SHIFT` only (atom ids 0 and 1). The bit is the
    // literal `0x40` (a constant shift extracts as a panicking shift), pinned by the asserts.
    const BOOLEAN_TEST: (u64, u64) = (!0x40, encode_atom(ATOM_FALSE));
    const _: () = assert!(1u64 << IMMED2_SHIFT == 0x40);
    const _: () = assert!(encode_atom(ATOM_TRUE) == encode_atom(ATOM_FALSE) | 0x40);
    match code {
        0 => Some((&[(TAG_SMALL_MASK, TAG_SMALL)], &[HDR_BIGNUM_POS, HDR_BIGNUM_NEG])),
        1 => Some((&[], &[HDR_FLOAT])),
        2 => Some((&[(TAG_SMALL_MASK, TAG_SMALL)], &[HDR_BIGNUM_POS, HDR_BIGNUM_NEG, HDR_FLOAT])),
        3 => Some((&[(TAG_IMMED2_MASK, TAG_ATOM)], &[])),
        4 => Some((&[(TAG_IMMED2_MASK, TAG_PID)], &[HDR_EXT_PID])),
        5 => Some((&[], &[HDR_REF, HDR_EXT_REF, HDR_RESOURCE_BIN])),
        6 => Some((&[(TAG_IMMED2_MASK, TAG_PORT)], &[HDR_EXT_PORT])),
        7 => Some((&[(u64::MAX, TERM_NIL)], &[])),
        10 => Some((&[(u64::MAX, TERM_NIL), (TAG_PRIMARY_MASK, TAG_PRIMARY_LIST)], &[])),
        11 => Some((&[(TAG_PRIMARY_MASK, TAG_PRIMARY_LIST)], &[])),
        12 => Some((&[], &[HDR_TUPLE])),
        13 => Some((&[], &[HDR_MAP])),
        14 => Some((&[], &[HDR_FUN, HDR_EXPORT])),
        // `false` / `true` (atom ids 0 and 1: their words differ only in bit `IMMED2_SHIFT`).
        15 => Some((&[BOOLEAN_TEST], &[])),
        16 => Some((&[], &[HDR_NATIVE_RECORD])),
        _ => None,
    }
}

/// Most nodes `value_leaves_kept` visits on either side (more: refused, fail-closed).
const LEAF_WALK_MAX: usize = 4096;

/// Do the words `wa` / `wb` still read every SSA value (`Val`) that the value operands `a` /
/// `b` read? Both sides are walked iteratively (work lists with dedup, bounded by
/// `LEAF_WALK_MAX`); `NONE` operands are skipped.
pub fn value_leaves_kept(ar: &Arena, a: u32, b: u32, wa: u32, wb: u32) -> bool {
    let mut vals: Vec<u32> = Vec::new();
    let mut words: Vec<u32> = Vec::new();
    let ok1 = collect_nodes(ar, a, b, true, &mut vals);
    let ok2 = collect_nodes(ar, wa, wb, false, &mut words);
    if !ok1 || !ok2 {
        return false;
    }
    let mut all = true;
    let mut i = 0;
    while i < vals.len() {
        if is_val_leaf(ar, vals[i]) && !contains_u32(&words, vals[i]) {
            all = false;
        }
        i += 1;
    }
    all
}

/// Is `n` a `Val` node?
fn is_val_leaf(ar: &Arena, n: u32) -> bool {
    match ar.get(n) {
        Node::Val(_) => true,
        _ => false,
    }
}

/// The nodes reachable from `r1` / `r2` (each skipped when `NONE`) through operand edges; with
/// `values`, through value operations only (`Op` / `Fails`), else through every word node's
/// operands. False when more than `LEAF_WALK_MAX` nodes are reached.
pub fn collect_nodes(ar: &Arena, r1: u32, r2: u32, values: bool, out: &mut Vec<u32>) -> bool {
    node_list(ar, out, r1);
    node_list(ar, out, r2);
    let mut ok = true;
    let mut i = 0;
    while i < out.len() && ok {
        if out.len() > LEAF_WALK_MAX {
            ok = false;
        } else {
            push_operands(ar, out[i], values, out);
        }
        i += 1;
    }
    ok
}

/// Append `n` to `out` unless it is `NONE`, out of range or already listed.
fn node_list(ar: &Arena, out: &mut Vec<u32>, n: u32) {
    if n != NONE && (n as usize) < ar.nodes.len() && !contains_u32(out, n) {
        out.push(n);
    }
}

/// Append the node operands of `n` (value operations only when `values`).
fn push_operands(ar: &Arena, n: u32, values: bool, out: &mut Vec<u32>) {
    if values {
        push_value_operands(ar, n, out);
    } else {
        push_word_operands(ar, n, out);
    }
}

/// The operands of a value operation (`Op` / `Fails`).
fn push_value_operands(ar: &Arena, n: u32, out: &mut Vec<u32>) {
    if let Node::Op(_, a, b) | Node::Fails(_, a, b) = ar.get(n) {
        node_list(ar, out, a);
        node_list(ar, out, b);
    }
}

/// The node operands of any node (value operations and word operations).
fn push_word_operands(ar: &Arena, n: u32, out: &mut Vec<u32>) {
    match ar.get(n) {
        // A value node (`Op` / `Fails`) is a leaf on the word side (Lean `Live.Kid` stops at
        // it): its operands are not read by the word.
        Node::Op(_, _, _) | Node::Fails(_, _, _) => {}
        Node::SetCC(_, a, b) | Node::Opaque(_, a, b) => {
            node_list(ar, out, a);
            node_list(ar, out, b);
        }
        Node::Add(a, b) | Node::Sub(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) | Node::Mul(a, b) => {
            node_list(ar, out, a);
            node_list(ar, out, b);
        }
        Node::Shift(_, a, _) | Node::Load(a, _) => node_list(ar, out, a),
        _ => {}
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    /// Every `Val` / `Fresh` leaf of the arena alive (the rows' own tests).
    fn wx(ar: &mut Arena, lits: &Lits, n: u32, epoch: u32, work: &mut u64) -> u32 {
        let mut all: Vec<u32> = Vec::new();
        let mut i = 0u32;
        while (i as usize) < ar.nodes.len() {
            match ar.get(i) {
                Node::Val(_) | Node::Fresh(_) => all.push(i),
                _ => {}
            }
            i += 1;
        }
        wexpand(ar, lits, &all, n, epoch, work)
    }

    /// WORD-ALIVE: a `Val` / `Fresh` leaf outside the epoch's alive set has no word, and so has
    /// every node reading it; alive leaves are unaffected.
    #[test]
    fn dead_leaves_have_no_word() {
        let mut ar = Arena::new();
        let mut w = 0u64;
        let lits = Lits::new();
        let live = ar.val(1);
        let dead = ar.val(2);
        let res = ar.fresh();
        let alive = alloc::vec![live, res];
        assert_eq!(wexpand(&mut ar, &lits, &alive, live, 1, &mut w), live);
        assert_eq!(wexpand(&mut ar, &lits, &alive, res, 1, &mut w), res);
        assert_eq!(wexpand(&mut ar, &lits, &alive, dead, 1, &mut w), NONE);
        let gone = ar.fresh();
        assert_eq!(wexpand(&mut ar, &lits, &alive, gone, 1, &mut w), NONE);
        // Through a value operation: `CONS_HEAD dead` reads the dead word.
        let hd = op(&mut ar, OP_CONS_HEAD, dead, NONE);
        assert_eq!(wexpand(&mut ar, &lits, &alive, hd, 1, &mut w), NONE);
        let hl = op(&mut ar, OP_CONS_HEAD, live, NONE);
        let m1 = ar.imm(1u64.wrapping_neg());
        let addr = ar.add(live, m1, false);
        let want = ar.intern(Node::Load(addr, 1));
        assert_eq!(wexpand(&mut ar, &lits, &alive, hl, 1, &mut w), want);
        // Nothing alive: no leaf has a word.
        assert_eq!(wexpand(&mut ar, &lits, &[], live, 0, &mut w), NONE);
    }

    fn op(ar: &mut Arena, o: u16, a: u32, b: u32) -> u32 {
        ar.intern(Node::Op(o, a, b))
    }

    fn small_lit(ar: &mut Arena, lits: &mut Lits, x: u32) {
        let f = ar.imm(15);
        let t = ar.alu(AluOp::And, x, f);
        let c = ar.intern(Node::SetCC(cond_code(Cond::Eq), t, f));
        lits.push(c, true);
    }

    #[test]
    fn term_add_needs_small_and_no_overflow() {
        let mut ar = Arena::new();
        let a = ar.val(1);
        let b = ar.val(2);
        let n = op(&mut ar, OP_ADD_TERM, a, b);
        let mut lits = Lits::new();
        let mut w = 0u64;
        assert_eq!(wx(&mut ar, &lits, n, 0, &mut w), NONE);
        small_lit(&mut ar, &mut lits, a);
        small_lit(&mut ar, &mut lits, b);
        assert_eq!(wx(&mut ar, &lits, n, 0, &mut w), NONE);
        let f = ar.imm(15);
        let b15 = ar.add(b, f, true);
        let sum = ar.intern(Node::Add(a, b15));
        let kn = ar.imm(cond_code(Cond::NoOvf) as u64);
        let l = ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, kn, sum));
        lits.push(l, true);
        let want = ar.add(a, b15, false);
        assert_eq!(wx(&mut ar, &lits, n, 0, &mut w), want);
        assert!(w > 0);
    }

    #[test]
    fn term_mul_needs_small_and_no_overflow() {
        let mut ar = Arena::new();
        let a = ar.val(1);
        let b = ar.val(2);
        let n = op(&mut ar, OP_MUL_TERM, a, b);
        let mut lits = Lits::new();
        let mut w = 0u64;
        assert_eq!(wx(&mut ar, &lits, n, 0, &mut w), NONE);
        small_lit(&mut ar, &mut lits, a);
        small_lit(&mut ar, &mut lits, b);
        assert_eq!(wx(&mut ar, &lits, n, 0, &mut w), NONE);
        let f = ar.imm(15);
        let b15 = ar.add(b, f, true);
        let a4 = ar.shift(ShiftOp::Sar, a, 4);
        let prod = ar.intern(Node::Mul(a4, b15));
        let km = ar.imm(cond_code(Cond::MulOvf) as u64);
        let l = ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, km, prod));
        lits.push(l, false);
        let p = ar.alu(AluOp::Mul, a4, b15);
        let want = ar.alu(AluOp::Or, p, f);
        assert_eq!(wx(&mut ar, &lits, n, 0, &mut w), want);
        assert!(w > 0);
    }

    #[test]
    fn constants_loads_and_unknown_nodes() {
        let mut ar = Arena::new();
        let mut w = 0u64;
        let lits = Lits::new();
        let c = ar.intern(Node::Int(3));
        assert_eq!(wx(&mut ar, &lits, c, 0, &mut w), ar.imm((3 << 4) | 15));
        let t = ar.val(4);
        let i1 = ar.intern(Node::Int(1));
        let g = op(&mut ar, OP_TUPLE_GET, t, i1);
        let d = ar.imm(14);
        let addr = ar.add(t, d, false);
        let want = ar.intern(Node::Load(addr, 2));
        assert_eq!(wx(&mut ar, &lits, g, 2, &mut w), want);
        // A barrier result is a leaf: its own word.
        let x = ar.fresh();
        assert_eq!(wx(&mut ar, &lits, x, 0, &mut w), x);
        let big = ar.intern(Node::Int(1i64 << 60));
        assert_eq!(wx(&mut ar, &lits, big, 0, &mut w), NONE);
        let lit = ar.intern(Node::LitC(5));
        let sym = ar.intern(Node::Literal(5));
        assert_eq!(wx(&mut ar, &lits, lit, 0, &mut w), sym);
    }

    #[test]
    fn unbox_and_box_rows() {
        let mut ar = Arena::new();
        let mut w = 0u64;
        let mut lits = Lits::new();
        let x = ar.val(1);
        let u = op(&mut ar, OP_UNBOX_I64, x, NONE);
        assert_eq!(wx(&mut ar, &lits, u, 0, &mut w), NONE);
        small_lit(&mut ar, &mut lits, x);
        assert_eq!(wx(&mut ar, &lits, u, 0, &mut w), ar.shift(ShiftOp::Sar, x, 4));
        let y = ar.val(2);
        let bx = op(&mut ar, OP_BOX_I64, y, NONE);
        assert_eq!(wx(&mut ar, &lits, bx, 0, &mut w), NONE);
        let shl = ar.shift(ShiftOp::Shl, y, 4);
        let back = ar.shift(ShiftOp::Sar, shl, 4);
        let l = ar.intern(Node::SetCC(cond_code(Cond::Eq), back, y));
        lits.push(l, true);
        let f = ar.imm(15);
        let want = ar.alu(AluOp::Or, shl, f);
        assert_eq!(wx(&mut ar, &lits, bx, 0, &mut w), want);
    }
}
