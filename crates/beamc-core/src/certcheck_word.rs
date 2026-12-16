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

/// Every `wexpand` row, premise and helper pinned (mutation-test coverage, RC 2026-12-16).
#[cfg(test)]
mod row_tests {
    use super::*;

    fn op(ar: &mut Arena, o: u16, a: u32, b: u32) -> u32 {
        ar.intern(Node::Op(o, a, b))
    }

    fn ex(ar: &mut Arena, lits: &Lits, n: u32) -> u32 {
        let mut w = 0u64;
        wexpand(ar, lits, n, 3, &mut w)
    }

    fn setcc(ar: &mut Arena, c: Cond, a: u32, b: u32) -> u32 {
        ar.intern(Node::SetCC(cond_code(c), a, b))
    }

    #[test]
    fn constant_rows() {
        let mut ar = Arena::new();
        let l = Lits::new();
        let cases: [(Node, Option<u64>); 14] = [
            (Node::Int(0), Some(15)),
            (Node::Int(-1), Some(u64::MAX)),
            (Node::Int((1 << 59) - 1), Some((((1u64 << 59) - 1) << 4) | 15)),
            (Node::Int(1 << 59), None),
            (Node::Int(-(1 << 59)), Some(((-(1i64 << 59)) as u64) << 4 | 15)),
            (Node::Int(-(1 << 59) - 1), None),
            (Node::AtomC(5), Some((5 << 6) | 0x0B)),
            (Node::AtomC(0), Some(0x0B)),
            (Node::NilC, Some(0x1B)),
            (Node::I64C(-7), Some(-7i64 as u64)),
            (Node::BoolC(true), Some(1)),
            (Node::BoolC(false), Some(0)),
            (Node::F64C(0x4000_0000_0000_0000), Some(0x4000_0000_0000_0000)),
            (Node::Int(i64::MIN), None),
        ];
        for (n, want) in cases {
            let x = ar.intern(n);
            let got = ex(&mut ar, &l, x);
            match want {
                Some(w) => assert_eq!(ar.imm_of(got), Some(w), "{n:?}"),
                None => assert_eq!(got, NONE, "{n:?}"),
            }
        }
        // A value leaf, a barrier result: their own word. Other word nodes: no row.
        let v = ar.val(3);
        assert_eq!(ex(&mut ar, &l, v), v);
        let i = ar.imm(5);
        assert_eq!(ex(&mut ar, &l, i), NONE);
        let fl = ar.intern(Node::FloatC(1));
        assert_eq!(ex(&mut ar, &l, fl), NONE);
        assert_eq!(ex(&mut ar, &l, NONE), NONE);
    }

    #[test]
    fn arithmetic_compare_and_load_rows() {
        let mut ar = Arena::new();
        let l = Lits::new();
        let (a, b) = (ar.val(1), ar.val(2));
        for o in [OP_ADD_I64, OP_ADD_I64_WRAP] {
            let n = op(&mut ar, o, a, b);
            let want = ar.add(a, b, false);
            assert_eq!(ex(&mut ar, &l, n), want);
        }
        for o in [OP_SUB_I64, OP_SUB_I64_WRAP] {
            let n = op(&mut ar, o, a, b);
            let want = ar.add(a, b, true);
            assert_eq!(ex(&mut ar, &l, n), want);
        }
        let eq = op(&mut ar, OP_EQ_I64, a, b);
        let want = setcc(&mut ar, Cond::Eq, a, b);
        assert_eq!(ex(&mut ar, &l, eq), want);
        let lt = op(&mut ar, OP_LT_I64, a, b);
        let want = setcc(&mut ar, Cond::Lt, a, b);
        assert_eq!(ex(&mut ar, &l, lt), want);
        // Tuple element i: `t + 8(i + 1) - 2`; a negative or non-constant index: no row.
        for i in [0i64, 1, 5] {
            let k = ar.intern(Node::Int(i));
            let g = op(&mut ar, OP_TUPLE_GET, a, k);
            let d = ar.imm(8 * (i as u64 + 1) - 2);
            let addr = ar.add(a, d, false);
            let want = ar.intern(Node::Load(addr, 3));
            assert_eq!(ex(&mut ar, &l, g), want, "{i}");
        }
        let m1 = ar.intern(Node::Int(-1));
        let g = op(&mut ar, OP_TUPLE_GET, a, m1);
        assert_eq!(ex(&mut ar, &l, g), NONE);
        let g2 = op(&mut ar, OP_TUPLE_GET, a, b);
        assert_eq!(ex(&mut ar, &l, g2), NONE);
        let h = op(&mut ar, OP_CONS_HEAD, a, NONE);
        let m = ar.imm(u64::MAX);
        let ha = ar.add(a, m, false);
        let want = ar.intern(Node::Load(ha, 3));
        assert_eq!(ex(&mut ar, &l, h), want);
        let t = op(&mut ar, OP_CONS_TAIL, a, NONE);
        let s = ar.imm(7);
        let ta = ar.add(a, s, false);
        let want = ar.intern(Node::Load(ta, 3));
        assert_eq!(ex(&mut ar, &l, t), want);
        // An operation without a row.
        let other = op(&mut ar, 0x7FFF, a, b);
        assert_eq!(ex(&mut ar, &l, other), NONE);
    }

    #[test]
    fn term_arith_premises() {
        for sub in [false, true] {
            let mut ar = Arena::new();
            let (a, b) = (ar.val(1), ar.val(2));
            let n = op(&mut ar, if sub { OP_SUB_TERM } else { OP_ADD_TERM }, a, b);
            let f = ar.imm(15);
            let b15 = ar.add(b, f, true);
            let tag_a = ar.alu(AluOp::And, a, f);
            let tag_b = ar.alu(AluOp::And, b, f);
            let sa = setcc(&mut ar, Cond::Eq, tag_a, f);
            let sb = setcc(&mut ar, Cond::Eq, tag_b, f);
            let no_ovf_lit = if sub {
                setcc(&mut ar, Cond::NoOvf, a, b15)
            } else {
                let sum = ar.intern(Node::Add(a, b15));
                let kn = ar.imm(cond_code(Cond::NoOvf) as u64);
                ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, kn, sum))
            };
            let want = ar.add(a, b15, sub);
            let mut all = Lits::new();
            all.push(sa, true);
            all.push(sb, true);
            all.push(no_ovf_lit, true);
            assert_eq!(ex(&mut ar, &all, n), want, "sub {sub}");
            // Each premise missing, or with the wrong polarity: no row.
            for drop in 0..3 {
                let mut l = Lits::new();
                for (k, &(x, p)) in all.v.iter().enumerate() {
                    l.push(x, if k == drop { !p } else { p });
                }
                assert_eq!(ex(&mut ar, &l, n), NONE, "sub {sub} drop {drop}");
            }
            // `Ovf` not holding is `NoOvf`.
            let ovf = if sub {
                setcc(&mut ar, Cond::Ovf, a, b15)
            } else {
                let sum = ar.intern(Node::Add(b15, a));
                let ko = ar.imm(cond_code(Cond::Ovf) as u64);
                ar.intern(Node::Opaque(crate::certcheck_mach::OPQ_FLAGS_COND, ko, sum))
            };
            let mut l2 = Lits::new();
            l2.push(sa, true);
            l2.push(sb, true);
            l2.push(ovf, false);
            assert_eq!(ex(&mut ar, &l2, n), want, "sub {sub} ovf");
            let mut l3 = Lits::new();
            l3.push(sa, true);
            l3.push(sb, true);
            l3.push(ovf, true);
            assert_eq!(ex(&mut ar, &l3, n), NONE, "sub {sub} ovf holds");
        }
    }

    #[test]
    fn small_tag_forms() {
        let mut ar = Arena::new();
        let (x, y) = (ar.val(1), ar.val(2));
        let f = ar.imm(15);
        let e = ar.imm(14);
        let k15 = ar.imm(0x2F);
        let k14 = ar.imm(0x2E);
        assert!(is_small(&mut ar, &Lits::new(), k15));
        assert!(!is_small(&mut ar, &Lits::new(), k14));
        assert!(!is_small(&mut ar, &Lits::new(), x));
        let xf = ar.intern(Node::And(x, f));
        let fx = ar.intern(Node::And(f, x));
        let xy = ar.intern(Node::And(x, y));
        let yx = ar.intern(Node::And(y, x));
        let xyf = ar.intern(Node::And(xy, f));
        let fyx = ar.intern(Node::And(f, yx));
        let xe = ar.intern(Node::And(x, e));
        let yf = ar.intern(Node::And(y, f));
        let one = |ar: &mut Arena, c: Cond, p: u32, q: u32, pol: bool| {
            let n = ar.intern(Node::SetCC(cond_code(c), p, q));
            let mut l = Lits::new();
            l.push(n, pol);
            l
        };
        let yes = [(Cond::Eq, xf, f, true), (Cond::Eq, f, xf, true), (Cond::Eq, fx, f, true), (Cond::Ne, xf, f, false), (Cond::Ne, f, fx, false), (Cond::Eq, xyf, f, true), (Cond::Eq, f, fyx, true)];
        for (c, p, q, pol) in yes {
            let l = one(&mut ar, c, p, q, pol);
            assert!(is_small(&mut ar, &l, x), "{c:?} {p} {q} {pol}");
        }
        let no = [(Cond::Eq, xf, f, false), (Cond::Ne, xf, f, true), (Cond::Lt, xf, f, true), (Cond::Eq, xe, e, true), (Cond::Eq, yf, f, true), (Cond::Eq, xf, e, true), (Cond::Eq, x, f, true), (Cond::Eq, xy, f, true)];
        for (c, p, q, pol) in no {
            let l = one(&mut ar, c, p, q, pol);
            assert!(!is_small(&mut ar, &l, x), "{c:?} {p} {q} {pol}");
        }
        // A non-compare literal is skipped, a later one still found.
        let mut l = Lits::new();
        l.push(x, true);
        let s = setcc(&mut ar, Cond::Eq, xf, f);
        l.push(s, true);
        assert!(is_small(&mut ar, &l, x));
    }

    #[test]
    fn equality_literals() {
        let mut ar = Arena::new();
        let (p, q, z) = (ar.val(1), ar.val(2), ar.val(3));
        for (c, a, b, pol, holds) in [
            (Cond::Eq, p, q, true, true),
            (Cond::Eq, q, p, true, true),
            (Cond::Ne, p, q, false, true),
            (Cond::Ne, q, p, false, true),
            (Cond::Eq, p, q, false, false),
            (Cond::Ne, p, q, true, false),
            (Cond::Lt, p, q, true, false),
            (Cond::Eq, p, z, true, false),
            (Cond::Eq, z, q, true, false),
            // Each operand pair matched as a whole: `q == z` / `z == p` say nothing of `p == q`.
            (Cond::Eq, q, z, true, false),
            (Cond::Eq, z, p, true, false),
        ] {
            let n = setcc(&mut ar, c, a, b);
            let mut l = Lits::new();
            l.push(z, true);
            l.push(n, pol);
            assert_eq!(says_eq(&ar, &l, p, q), holds, "{c:?} {a} {b} {pol}");
            assert_eq!(eq_lit(&mut ar, &l, p, q), holds, "{c:?} {a} {b} {pol}");
        }
        let l = Lits::new();
        assert!(!eq_lit(&mut ar, &l, NONE, q));
        assert!(!eq_lit(&mut ar, &l, p, NONE));
        // `BOX_I64`: its range literal in each of the four forms.
        let bx = op(&mut ar, OP_BOX_I64, p, NONE);
        let shl = ar.shift(ShiftOp::Shl, p, 4);
        let back = ar.shift(ShiftOp::Sar, shl, 4);
        let f = ar.imm(15);
        let want = ar.alu(AluOp::Or, shl, f);
        for (c, a, b, pol) in [(Cond::Eq, back, p, true), (Cond::Eq, p, back, true), (Cond::Ne, back, p, false), (Cond::Ne, p, back, false)] {
            let n = setcc(&mut ar, c, a, b);
            let mut l = Lits::new();
            l.push(n, pol);
            assert_eq!(ex(&mut ar, &l, bx), want);
            let mut l2 = Lits::new();
            l2.push(n, !pol);
            assert_eq!(ex(&mut ar, &l2, bx), NONE);
        }
        // A constant operand in range boxes without a literal; out of range it does not.
        for (c, ok) in [(5i64, true), (-(1 << 59), true), ((1 << 59) - 1, true), (1 << 59, false), (-(1 << 59) - 1, false)] {
            let k = ar.intern(Node::I64C(c));
            let n = op(&mut ar, OP_BOX_I64, k, NONE);
            let got = ex(&mut ar, &Lits::new(), n);
            if ok {
                assert_eq!(ar.imm_of(got), Some(((c as u64) << 4) | 15), "{c}");
            } else {
                assert_eq!(got, NONE, "{c}");
            }
        }
    }

    /// Shared operands are expanded once (the memo), the work charged per visit, and a
    /// overflowed arena expands nothing.
    #[test]
    fn shared_operands_work_and_overflow() {
        let mut ar = Arena::new();
        let l = Lits::new();
        let mut leaves = Vec::new();
        for i in 0..6 {
            leaves.push(ar.val(i));
        }
        // A balanced sum over the leaves, every level used twice.
        let mut level: Vec<u32> = leaves.clone();
        while level.len() > 1 {
            let mut next = Vec::new();
            for c in level.chunks(2) {
                let b = if c.len() > 1 { c[1] } else { c[0] };
                next.push(op(&mut ar, OP_ADD_I64_WRAP, c[0], b));
            }
            level = next;
        }
        let top = level[0];
        let twice = op(&mut ar, OP_SUB_I64_WRAP, top, top);
        let mut w1 = 0u64;
        let s = wexpand(&mut ar, &l, top, 0, &mut w1);
        assert_ne!(s, NONE);
        assert!(w1 > 6 && w1 < 64, "{w1}");
        let mut w = 0u64;
        let got = wexpand(&mut ar, &l, twice, 0, &mut w);
        let want = ar.add(s, s, true);
        assert_eq!(got, want);
        assert_eq!(ar.imm_of(got), Some(0));
        let mut w2 = 5u64;
        let v = ar.val(0);
        assert_eq!(wexpand(&mut ar, &l, v, 0, &mut w2), v);
        assert_eq!(w2, 6);
        // Too large an expansion: refused.
        let mut chain = ar.val(100);
        for _ in 0..5000 {
            let one = ar.intern(Node::I64C(1));
            chain = op(&mut ar, OP_ADD_I64_WRAP, chain, one);
        }
        let mut w3 = 0u64;
        assert_eq!(wexpand(&mut ar, &l, chain, 0, &mut w3), NONE);
        assert!(w3 >= 4096);
        // An overflowed arena: nothing.
        let mut bad = Arena::new();
        let x = bad.val(1);
        bad.overflow = true;
        assert!(bad.overflow);
        let mut w4 = 0u64;
        assert_eq!(wexpand(&mut bad, &l, x, 0, &mut w4), NONE);
    }

    #[test]
    fn term_cmp_decoding() {
        use crate::certcheck_mach::{OPQ_TERM_CMP, TERM_CMP_EPOCHS, TERM_CMP_WRITES};
        for (exact, e, n) in [(0u32, 0u32, 0u32), (1, 0, 0), (1, 3, 7), (0, TERM_CMP_EPOCHS - 1, TERM_CMP_WRITES - 1), (1, 2, TERM_CMP_WRITES - 1)] {
            let k = OPQ_TERM_CMP + 2 * (e * TERM_CMP_WRITES + n) + exact;
            assert_eq!(term_cmp_of(Node::Opaque(k, 4, 5)), Some((exact, 4, 5, e, n)), "{exact} {e} {n}");
        }
        let past = OPQ_TERM_CMP + 2 * TERM_CMP_EPOCHS * TERM_CMP_WRITES;
        assert_eq!(term_cmp_of(Node::Opaque(past, 4, 5)), None);
        assert_eq!(term_cmp_of(Node::Opaque(OPQ_TERM_CMP - 1, 4, 5)), None);
        assert_eq!(term_cmp_of(Node::Add(4, 5)), None);
    }

    #[test]
    fn type_table_rows() {
        use crate::abi::*;
        for code in 0..20u16 {
            let known = matches!(code, 0..=7 | 10..=16);
            assert_eq!(type_shape(code).is_some(), known, "code {code}");
        }
        let (imm, hdr) = type_shape(15).unwrap();
        assert_eq!(imm, &[(!0x40u64, encode_atom(ATOM_FALSE))]);
        assert!(hdr.is_empty());
        assert_eq!(type_shape(12).unwrap().1, &[HDR_TUPLE]);
        assert_eq!(type_shape(7).unwrap().0, &[(u64::MAX, TERM_NIL)]);
        assert_eq!(type_shape(0).unwrap().0, &[(TAG_SMALL_MASK, TAG_SMALL)]);
    }

    /// The words must still read every value leaf the value operands read.
    #[test]
    fn value_leaves() {
        let mut ar = Arena::new();
        let (a, b, c) = (ar.val(1), ar.val(2), ar.val(3));
        let ab = op(&mut ar, OP_ADD_I64, a, b);
        let fa = ar.intern(Node::Fails(OP_ADD_I64, a, c));
        let wab = ar.add(a, b, false);
        let wa = ar.alu(AluOp::And, a, a);
        let f = ar.imm(15);
        let w_and = ar.alu(AluOp::And, a, f);
        let shb = ar.shift(ShiftOp::Shl, b, 4);
        let ldc = ar.intern(Node::Load(c, 0));
        let cc = setcc(&mut ar, Cond::Eq, a, c);
        let opq = ar.intern(Node::Opaque(9, b, c));
        assert!(value_leaves_kept(&ar, ab, NONE, wab, NONE));
        assert!(value_leaves_kept(&ar, NONE, ab, NONE, wab));
        assert!(!value_leaves_kept(&ar, ab, NONE, wa, NONE));
        assert!(value_leaves_kept(&ar, ab, NONE, w_and, shb));
        assert!(value_leaves_kept(&ar, fa, NONE, ldc, w_and));
        assert!(!value_leaves_kept(&ar, fa, NONE, ldc, NONE));
        assert!(value_leaves_kept(&ar, fa, ab, cc, shb));
        assert!(value_leaves_kept(&ar, fa, ab, opq, w_and));
        assert!(!value_leaves_kept(&ar, fa, ab, opq, NONE));
        // A value node on the word side is a leaf there: its operands are not read.
        assert!(!value_leaves_kept(&ar, ab, NONE, ab, NONE));
        // Out-of-range ids are skipped, not read.
        assert!(value_leaves_kept(&ar, 999_999, NONE, NONE, NONE));
        let mut out = Vec::new();
        assert!(collect_nodes(&ar, ab, ab, true, &mut out));
        assert_eq!(out.len(), 3);
    }
}
