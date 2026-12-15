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
    OP_LT_I64, OP_SUB_I64, OP_SUB_I64_WRAP, OP_SUB_TERM, OP_TUPLE_GET, OP_UNBOX_I64,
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
fn row(ar: &mut Arena, lits: &Lits, memo: &[(u32, u32)], n: u32, epoch: u32) -> u32 {
    match ar.get(n) {
        Node::Val(_) => n,
        // A barrier's result (`Arena::fresh`, shared by the paired src row and tgt barrier) is
        // a leaf like `Val`: the value and the word the call left in its result location.
        Node::Fresh(_) => n,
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
            } else if op == OP_ADD_TERM || op == OP_SUB_TERM {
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
                } else {
                    if no_ovf(ar, lits, a, b15, true) {
                        ar.add(a, b15, true)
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

/// The machine word representing value node `n` on this path (memory reads in epoch `epoch`),
/// or `NONE` (fail-closed). Charges one unit of `work` per node visited.
pub fn wexpand(ar: &mut Arena, lits: &Lits, n: u32, epoch: u32, work: &mut u64) -> u32 {
    if n == NONE {
        return NONE;
    }
    let mut memo: Vec<(u32, u32)> = Vec::new();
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
                let r = row(ar, lits, &memo, top, epoch);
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

#[cfg(test)]
mod tests {
    use super::*;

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
        assert_eq!(wexpand(&mut ar, &lits, n, 0, &mut w), NONE);
        small_lit(&mut ar, &mut lits, a);
        small_lit(&mut ar, &mut lits, b);
        assert_eq!(wexpand(&mut ar, &lits, n, 0, &mut w), NONE);
        let f = ar.imm(15);
        let b15 = ar.add(b, f, true);
        let sum = ar.intern(Node::Add(a, b15));
        let kn = ar.imm(cond_code(Cond::NoOvf) as u64);
        let l = ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, kn, sum));
        lits.push(l, true);
        let want = ar.add(a, b15, false);
        assert_eq!(wexpand(&mut ar, &lits, n, 0, &mut w), want);
        assert!(w > 0);
    }

    #[test]
    fn constants_loads_and_unknown_nodes() {
        let mut ar = Arena::new();
        let mut w = 0u64;
        let lits = Lits::new();
        let c = ar.intern(Node::Int(3));
        assert_eq!(wexpand(&mut ar, &lits, c, 0, &mut w), ar.imm((3 << 4) | 15));
        let t = ar.val(4);
        let i1 = ar.intern(Node::Int(1));
        let g = op(&mut ar, OP_TUPLE_GET, t, i1);
        let d = ar.imm(14);
        let addr = ar.add(t, d, false);
        let want = ar.intern(Node::Load(addr, 2));
        assert_eq!(wexpand(&mut ar, &lits, g, 2, &mut w), want);
        // A barrier result is a leaf: its own word.
        let x = ar.fresh();
        assert_eq!(wexpand(&mut ar, &lits, x, 0, &mut w), x);
        let big = ar.intern(Node::Int(1i64 << 60));
        assert_eq!(wexpand(&mut ar, &lits, big, 0, &mut w), NONE);
        let lit = ar.intern(Node::LitC(5));
        let sym = ar.intern(Node::Literal(5));
        assert_eq!(wexpand(&mut ar, &lits, lit, 0, &mut w), sym);
    }

    #[test]
    fn unbox_and_box_rows() {
        let mut ar = Arena::new();
        let mut w = 0u64;
        let mut lits = Lits::new();
        let x = ar.val(1);
        let u = op(&mut ar, OP_UNBOX_I64, x, NONE);
        assert_eq!(wexpand(&mut ar, &lits, u, 0, &mut w), NONE);
        small_lit(&mut ar, &mut lits, x);
        assert_eq!(wexpand(&mut ar, &lits, u, 0, &mut w), ar.shift(ShiftOp::Sar, x, 4));
        let y = ar.val(2);
        let bx = op(&mut ar, OP_BOX_I64, y, NONE);
        assert_eq!(wexpand(&mut ar, &lits, bx, 0, &mut w), NONE);
        let shl = ar.shift(ShiftOp::Shl, y, 4);
        let back = ar.shift(ShiftOp::Sar, shl, 4);
        let l = ar.intern(Node::SetCC(cond_code(Cond::Eq), back, y));
        lits.push(l, true);
        let f = ar.imm(15);
        let want = ar.alu(AluOp::Or, shl, f);
        assert_eq!(wexpand(&mut ar, &lits, bx, 0, &mut w), want);
    }
}
