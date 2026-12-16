//! **DERIVE replay** (rule 9 by derivation from a fact set; `proofs/BeamcProofs/RouteB/Checker/
//! RULES.md`, section "DERIVE").
//!
//! `derive_replay(ar, g, steps, work)` replays a certificate's derivation over the fact set `Γ`
//! (`Gamma`) and returns what it concluded (`St`): value facts `(cond, b)`, or `⊥`. The caller
//! accepts a src decision `cond = holds` iff the result holds `(cond, holds)` or `⊥`.
//!
//! **The boundary is the signature**: this module sees the arena, `Γ` and the steps; no segment,
//! no target state, no path position, no program. A row (one arm of the closed `match` in
//! `apply_step`) can only speak about words, values and their representation. Enabling a row
//! is adding an arm, and `derive_sound` (Lean, on the extracted function) has to cover it.
//! `scripts/check-derive-boundary.py` checks that this module imports no segment, Mach or walk
//! type.
//!
//! Layers: word facts are about `ρ_e` of `Γ.epoch` (the decision's `ep`); value facts are
//! epoch-free. The word domain (per node: known-zero bits, known-one bits, a signed and an
//! unsigned interval, excluded points) is rebuilt for every derivation and never outlives it.
#![allow(clippy::collapsible_if, clippy::collapsible_else_if, clippy::too_many_arguments, clippy::needless_range_loop, clippy::manual_range_contains, clippy::needless_bool, clippy::if_same_then_else, clippy::bool_comparison)] // needless_bool / if_same_then_else: literal-bool branches are the shape Aeneas extracts as `Bool`, not `Prop`.

use crate::certcheck_word::{is_small, no_ovf, wexpand, Lits};
use crate::ssa_sym::ssa::{OP_ADD_I64, OP_ADD_TERM, OP_CMP, OP_EQ_I64, OP_IS_TAGGED_TUPLE, OP_LT_I64, OP_SUB_I64, OP_SUB_TERM, OP_TEST_ARITY, OP_TYPE_TEST, OP_UNBOX_I64};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use alloc::vec::Vec;

// Condition codes of `Node::SetCC` (`ssa_sym::sym::cond_code`; pinned by the tests).
const C_EQ: u8 = 0;
const C_NE: u8 = 1;
const C_LT: u8 = 2;
const C_LE: u8 = 3;
const C_GT: u8 = 4;
const C_GE: u8 = 5;
const C_ULT: u8 = 6;
const C_ULE: u8 = 7;
const C_UGT: u8 = 8;
const C_UGE: u8 = 9;
// Shift codes of `Node::Shift` (`ssa_sym::sym::shift_code`).
const SH_SHL: u8 = 0;
const SH_SAR: u8 = 1;
const SH_SHR: u8 = 2;

// ---- row ids (the closed `match` of `apply_step`) ----
/// W: seed the domain from literal `a` of `Γ.lits` (`SetCC` backward).
pub const AX_LIT: u16 = 1;
/// W: `AX_LIT` for every literal of `Γ.lits` (the epoch's literals), in order.
pub const AX_SEED: u16 = 5;
/// W + R: the domain's own propagation: forward and backward transfer over the word nodes
/// reachable from `Γ.lits` and from the goal's operand words, to a fixed point (bounded: at most
/// `SAT_ROUNDS_PER_NODE` rounds per node, else refused), then the inverse bridging rows
/// (`AX_TYPE_INV`, `AX_HDR_INV`) for every true value fact.
pub const AX_SATURATE: u16 = 6;
const SAT_ROUNDS_PER_NODE: usize = 130;
/// W: forward / backward transfer through word node `a` (its kind picks the operation).
pub const AX_W_FWD: u16 = 2;
pub const AX_W_BWD: u16 = 3;
/// R: literal-pool word `a` (`Literal n`) has the primary tag `Γ.lit_kinds` gives `n`.
pub const AX_LIT_TAG: u16 = 4;
/// R: type test `a` (`Op(OP_TYPE_TEST + code, v)`) is `k`; `b` / `c` / `d`: the header,
/// match-context offset and size loads of `v`'s word (or `NONE`).
pub const AX_TYPE: u16 = 10;
/// R: a true value fact `a` (`Γ.vals` or concluded) about a type test seeds `v`'s word (tag,
/// header subtag on load `b`).
pub const AX_TYPE_INV: u16 = 11;
/// R: `IS_TAGGED_TUPLE` / `TEST_ARITY` `a` is `k`; `b`: header load, `c`: field-0 load.
pub const AX_HDR: u16 = 12;
/// R: a true `IS_TAGGED_TUPLE` / `TEST_ARITY` fact `a` seeds boxed, the header (`b`), field 0 (`c`).
pub const AX_HDR_INV: u16 = 13;
/// R: Term compares `a` (`Op(OP_CMP + c, x, y)`) is `k`, by: equal words (`AX_WEQ`), an
/// immediate and different words (`AX_IMM_NE`), different primary tags (`AX_TAG_NE`), two
/// immediates and different words for `==` (`AX_IMM_ARITH`), two smalls and the signed word
/// order (`AX_SMALL_ORD`), a resolved runtime compare `b` (`AX_TERMCMP`).
pub const AX_WEQ: u16 = 20;
pub const AX_IMM_NE: u16 = 21;
pub const AX_TAG_NE: u16 = 22;
pub const AX_IMM_ARITH: u16 = 23;
pub const AX_SMALL_ORD: u16 = 24;
pub const AX_TERMCMP: u16 = 25;
/// R: a src primitive with a Bool result or a `Fails` form (`a`) is `k`.
pub const AX_PRIM: u16 = 30;

/// The fact set of one derivation.
pub struct Gamma {
    /// The decision's epoch (`lit_ep_of`).
    pub epoch: u32,
    /// Word layer: the path's literals of `epoch` (also `wexpand`'s premises).
    pub lits: Lits,
    /// Value layer: `(cond node, value)`: decided src conditions and verified type facts.
    pub vals: Vec<(u32, bool)>,
    /// Literal-pool kinds: `(n, primary tag of literal n's value)`; a value-layer fact the
    /// caller computes from the literal table.
    pub lit_kinds: Vec<(u32, u64)>,
    /// `Val` nodes not live in `epoch` (barrier results born after it): a word of one of them
    /// is not a word of `epoch`, so a row reading it does not apply.
    pub unborn: Vec<u32>,
    /// The decision's own condition (a row's `a == NONE` names it).
    pub goal: u32,
}

/// A derivation step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub row: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
    pub k: u64,
}

/// The word domain of one node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dom {
    /// Bits known to be 0 / known to be 1.
    pub z: u64,
    pub o: u64,
    pub slo: i64,
    pub shi: i64,
    pub ulo: u64,
    pub uhi: u64,
}

pub fn top() -> Dom {
    Dom { z: 0, o: 0, slo: i64::MIN, shi: i64::MAX, ulo: 0, uhi: u64::MAX }
}

fn exact(k: u64) -> Dom {
    Dom { z: !k, o: k, slo: k as i64, shi: k as i64, ulo: k, uhi: k }
}

/// The replay state: per-node domains, excluded points, relational word facts, value facts.
pub struct St {
    pub doms: Vec<(u32, Dom)>,
    pub ex: Vec<(u32, u64)>,
    /// `(cond code, x, y)`: `cond(ρ x, ρ y)` holds (from literals between two non-constants).
    pub rel: Vec<(u8, u32, u32)>,
    pub vals: Vec<(u32, bool)>,
    pub bottom: bool,
    /// A step did not apply (wrong node kind, missing premise): the derivation is refused.
    pub bad: bool,
}

/// Replay `steps` over `g`. `work` is charged one per step and per domain update.
pub fn derive_replay(ar: &mut Arena, g: &Gamma, steps: &[Step], work: &mut u64) -> St {
    derive_replay_range(ar, g, steps, 0, steps.len(), work)
}

/// `derive_replay` over `steps[first .. end]` (`end <= steps.len()`, else refused).
pub fn derive_replay_range(ar: &mut Arena, g: &Gamma, steps: &[Step], first: usize, end: usize, work: &mut u64) -> St {
    let mut st = St { doms: Vec::new(), ex: Vec::new(), rel: Vec::new(), vals: Vec::new(), bottom: false, bad: false };
    let mut i = 0;
    while i < g.vals.len() {
        st.vals.push(g.vals[i]);
        i += 1;
    }
    if end > steps.len() || first > end {
        st.bad = true;
    }
    // Every node id the checker reads is one of the arena's (the goal, and each step's
    // arguments in `apply_step`): a certificate never makes the replay index past the arena.
    if g.goal != NONE && !ar.has(g.goal) {
        st.bad = true;
    }
    let mut s = first;
    while s < end && !st.bad && !st.bottom && !ar.overflow {
        *work = work.saturating_add(1);
        apply_step(ar, g, &mut st, steps[s], work);
        s += 1;
    }
    if ar.overflow {
        st.bad = true;
    }
    st
}

/// Does the replay justify `cond = holds`?
pub fn concludes(st: &St, cond: u32, holds: bool) -> bool {
    if st.bad {
        return false;
    }
    if st.bottom {
        return true;
    }
    has_val(&st.vals, cond, holds)
}

fn has_val(v: &[(u32, bool)], cond: u32, b: bool) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < v.len() && !found {
        found = v[i].0 == cond && v[i].1 == b;
        i += 1;
    }
    found
}

/// `NONE` (absent) or a node of the arena.
fn opt_node(ar: &Arena, n: u32) -> bool {
    n == NONE || ar.has(n)
}

/// One step: the closed `match` on the row id.
fn apply_step(ar: &mut Arena, g: &Gamma, st: &mut St, s0: Step, work: &mut u64) {
    let s = Step { row: s0.row, a: if s0.a == NONE { g.goal } else { s0.a }, b: s0.b, c: s0.c, d: s0.d, k: s0.k };
    // `AX_SEED` / `AX_SATURATE` take no argument; every other row reads `a` (the goal when
    // absent), and `b` / `c` / `d` when given. An id outside the arena is refused.
    let needs_a = s.row != AX_SEED && s.row != AX_SATURATE;
    if (needs_a && (s.a == NONE || !ar.has(s.a))) || !opt_node(ar, s.b) || !opt_node(ar, s.c) || !opt_node(ar, s.d) {
        st.bad = true;
        return;
    }
    match s.row {
        AX_SEED => row_seed(ar, g, st),
        AX_SATURATE => row_saturate(ar, g, st, work),
        AX_LIT => row_lit(ar, g, st, s.a),
        AX_W_FWD => row_w_fwd(ar, st, s.a),
        AX_W_BWD => row_w_bwd(ar, st, s.a),
        AX_LIT_TAG => row_lit_tag(ar, g, st, s.a),
        AX_TYPE => row_type(ar, g, st, s, work),
        AX_TYPE_INV => row_type_inv(ar, g, st, s, work),
        AX_HDR => row_hdr(ar, g, st, s, work),
        AX_HDR_INV => row_hdr_inv(ar, g, st, s, work),
        AX_WEQ | AX_IMM_NE | AX_TAG_NE | AX_IMM_ARITH | AX_SMALL_ORD | AX_TERMCMP => row_cmp(ar, g, st, s, work),
        AX_PRIM => row_prim(ar, g, st, s, work),
        _ => st.bad = true,
    }
}

// ---------------------------------------------------------------------------------------------
// The word domain
// ---------------------------------------------------------------------------------------------

/// Node `n`, or `Fresh(NONE)` (a word nothing is known about) for an id outside the arena:
/// `NONE` operands (`Op(_, v, NONE)`, absent hints) are read, never indexed.
fn node_in(ar: &Arena, n: u32) -> Node {
    if ar.has(n) {
        ar.get(n)
    } else {
        Node::Fresh(NONE)
    }
}

/// `imm_of` over `node_in`.
fn imm_in(ar: &Arena, n: u32) -> Option<u64> {
    match node_in(ar, n) {
        Node::Imm(c) => Some(c),
        _ => None,
    }
}

/// The domain of `n` (a constant is exact; an unknown node is top). An id outside the arena
/// (`NONE`, an absent operand) knows nothing: top, never indexed.
pub fn dom_of(ar: &Arena, st: &St, n: u32) -> Dom {
    if !ar.has(n) {
        return top();
    }
    match imm_in(ar, n) {
        Some(k) => exact(k),
        None => {
            let mut d = top();
            let mut i = 0;
            while i < st.doms.len() {
                if st.doms[i].0 == n {
                    d = st.doms[i].1;
                }
                i += 1;
            }
            d
        }
    }
}

fn is_excluded(st: &St, n: u32, k: u64) -> bool {
    let mut f = false;
    let mut i = 0;
    while i < st.ex.len() && !f {
        f = st.ex[i].0 == n && st.ex[i].1 == k;
        i += 1;
    }
    f
}

/// Meet `d` into `n`'s domain, then reduce; an empty result is `⊥`.
fn meet(ar: &Arena, st: &mut St, n: u32, d: Dom) {
    if n == NONE || !ar.has(n) {
        st.bad = true;
        return;
    }
    let old = dom_of(ar, st, n);
    let mut m = Dom {
        z: old.z | d.z,
        o: old.o | d.o,
        slo: if old.slo > d.slo { old.slo } else { d.slo },
        shi: if old.shi < d.shi { old.shi } else { d.shi },
        ulo: if old.ulo > d.ulo { old.ulo } else { d.ulo },
        uhi: if old.uhi < d.uhi { old.uhi } else { d.uhi },
    };
    m = reduce(st, n, m);
    if dom_empty(m) {
        st.bottom = true;
    }
    set_dom(st, n, m);
}

fn set_dom(st: &mut St, n: u32, d: Dom) {
    let mut found = false;
    let mut i = 0;
    while i < st.doms.len() {
        if st.doms[i].0 == n {
            st.doms[i].1 = d;
            found = true;
        }
        i += 1;
    }
    if !found {
        st.doms.push((n, d));
    }
}

fn dom_empty(d: Dom) -> bool {
    d.z & d.o != 0 || d.slo > d.shi || d.ulo > d.uhi
}

/// The reduction between the components (bounded: one pass of each, then excluded points at
/// the interval ends, at most `ex.len()` moves each way).
fn reduce(st: &St, n: u32, d0: Dom) -> Dom {
    let mut d = d0;
    // Known bits bound the unsigned interval: `o <= x <= !z`.
    if d.ulo < d.o {
        d.ulo = d.o;
    }
    if d.uhi > !d.z {
        d.uhi = !d.z;
    }
    // The sign bit known: the signed interval is one half.
    let sign: u64 = 0x8000_0000_0000_0000;
    if d.z & sign != 0 && d.slo < 0 {
        d.slo = 0;
    }
    if d.o & sign != 0 && d.shi > -1 {
        d.shi = -1;
    }
    // Both intervals on the non-negative half: they agree.
    if d.slo >= 0 {
        if d.ulo < d.slo as u64 {
            d.ulo = d.slo as u64;
        }
        if d.uhi > d.shi as u64 {
            d.uhi = d.shi as u64;
        }
        if d.uhi <= 0x7FFF_FFFF_FFFF_FFFF && d.shi > d.uhi as i64 {
            d.shi = d.uhi as i64;
        }
        if d.ulo <= 0x7FFF_FFFF_FFFF_FFFF && d.slo < d.ulo as i64 {
            d.slo = d.ulo as i64;
        }
    }
    // Excluded points at the ends move the ends inward.
    let mut moves = 0;
    let mut moved = true;
    while moved && moves <= st.ex.len() {
        moved = false;
        if d.slo < d.shi && is_excluded(st, n, d.slo as u64) {
            d.slo += 1;
            moved = true;
        }
        if d.slo < d.shi && is_excluded(st, n, d.shi as u64) {
            d.shi -= 1;
            moved = true;
        }
        if d.ulo < d.uhi && is_excluded(st, n, d.ulo) {
            d.ulo += 1;
            moved = true;
        }
        if d.ulo < d.uhi && is_excluded(st, n, d.uhi) {
            d.uhi -= 1;
            moved = true;
        }
        moves += 1;
    }
    // A single point left that is excluded: empty.
    if d.slo == d.shi && is_excluded(st, n, d.slo as u64) {
        d.slo = 1;
        d.shi = 0;
    }
    // A single point: every bit known.
    if d.slo == d.shi && !dom_empty(d) {
        let k = d.slo as u64;
        d.o |= k;
        d.z |= !k;
    }
    d
}

/// `x` is exactly `k` (every bit known).
fn known(d: Dom) -> Option<u64> {
    if d.z | d.o == u64::MAX && d.z & d.o == 0 {
        Some(d.o)
    } else {
        None
    }
}

/// `x & m == v` is known true.
fn mask_is(d: Dom, m: u64, v: u64) -> bool {
    (d.z | d.o) & m == m && d.o & m == v & m
}

/// `x & m == v` is known false.
fn mask_not(d: Dom, m: u64, v: u64) -> bool {
    (d.o & m & !v) != 0 || (d.z & m & v) != 0
}

/// `x == k` known false.
fn word_ne(st: &St, n: u32, d: Dom, k: u64) -> bool {
    mask_not(d, u64::MAX, k) || (k as i64) < d.slo || (k as i64) > d.shi || k < d.ulo || k > d.uhi || is_excluded(st, n, k)
}

/// Constrain `x` (domain of node `n`) by `x c k`.
fn constrain(ar: &Arena, st: &mut St, n: u32, c: u8, k: u64) {
    let ks = k as i64;
    let mut d = top();
    if c == C_EQ {
        d = exact(k);
    } else if c == C_NE {
        st.ex.push((n, k));
    } else if c == C_LT {
        if ks == i64::MIN {
            st.bottom = true;
        } else {
            d.shi = ks - 1;
        }
    } else if c == C_LE {
        d.shi = ks;
    } else if c == C_GT {
        if ks == i64::MAX {
            st.bottom = true;
        } else {
            d.slo = ks + 1;
        }
    } else if c == C_GE {
        d.slo = ks;
    } else if c == C_ULT {
        if k == 0 {
            st.bottom = true;
        } else {
            d.uhi = k - 1;
        }
    } else if c == C_ULE {
        d.uhi = k;
    } else if c == C_UGT {
        if k == u64::MAX {
            st.bottom = true;
        } else {
            d.ulo = k + 1;
        }
    } else if c == C_UGE {
        d.ulo = k;
    } else {
        // Other conditions (overflow, float) say nothing in this domain.
        return;
    }
    meet(ar, st, n, d);
}

fn negate(c: u8) -> u8 {
    if c == C_EQ {
        C_NE
    } else if c == C_NE {
        C_EQ
    } else if c == C_LT {
        C_GE
    } else if c == C_GE {
        C_LT
    } else if c == C_LE {
        C_GT
    } else if c == C_GT {
        C_LE
    } else if c == C_ULT {
        C_UGE
    } else if c == C_UGE {
        C_ULT
    } else if c == C_ULE {
        C_UGT
    } else if c == C_UGT {
        C_ULE
    } else {
        255
    }
}

/// `x c y` ⇔ `y (swap c) x`.
fn swap(c: u8) -> u8 {
    if c == C_LT {
        C_GT
    } else if c == C_GT {
        C_LT
    } else if c == C_LE {
        C_GE
    } else if c == C_GE {
        C_LE
    } else if c == C_ULT {
        C_UGT
    } else if c == C_UGT {
        C_ULT
    } else if c == C_ULE {
        C_UGE
    } else if c == C_UGE {
        C_ULE
    } else {
        c
    }
}

/// `AX_LIT`: literal `i` of `Γ.lits`, `ρ(SetCC(c, x, y)) = boolWord pol`.
fn row_lit(ar: &Arena, g: &Gamma, st: &mut St, i: u32) {
    if (i as usize) >= g.lits.v.len() {
        st.bad = true;
        return;
    }
    let (n, pol) = g.lits.v[i as usize];
    let (c0, x, y) = match node_in(ar, n) {
        Node::SetCC(c, x, y) => (c, x, y),
        _ => {
            st.bad = true;
            return;
        }
    };
    let c = if pol { c0 } else { negate(c0) };
    if c == 255 {
        st.bad = true;
        return;
    }
    // Codes past `C_UGE` (`Ovf` / `NoOvf` / `MulOvf` / `Unord` / `Ord`) are no word order:
    // such a literal adds nothing (as `constrain` ignores them), in particular never ⊥.
    if c > C_UGE {
        return;
    }
    match (imm_in(ar, x), imm_in(ar, y)) {
        (Some(kx), Some(ky)) => {
            if !const_cond(c, kx, ky) {
                st.bottom = true;
            }
        }
        (None, Some(k)) => constrain(ar, st, x, c, k),
        (Some(k), None) => constrain(ar, st, y, swap(c), k),
        (None, None) => st.rel.push((c, x, y)),
    }
}

fn const_cond(c: u8, a: u64, b: u64) -> bool {
    let (sa, sb) = (a as i64, b as i64);
    if c == C_EQ {
        a == b
    } else if c == C_NE {
        a != b
    } else if c == C_LT {
        sa < sb
    } else if c == C_LE {
        sa <= sb
    } else if c == C_GT {
        sa > sb
    } else if c == C_GE {
        sa >= sb
    } else if c == C_ULT {
        a < b
    } else if c == C_ULE {
        a <= b
    } else if c == C_UGT {
        a > b
    } else if c == C_UGE {
        a >= b
    } else {
        // Not a word order (`row_lit` returns before): never a contradiction.
        true
    }
}

/// Signed `a + b` of two intervals, or the full interval on a possible overflow.
fn sadd(alo: i64, ahi: i64, blo: i64, bhi: i64) -> (i64, i64) {
    let lo_ok = !((blo < 0 && alo < i64::MIN - blo) || (blo > 0 && alo > i64::MAX - blo));
    let hi_ok = !((bhi < 0 && ahi < i64::MIN - bhi) || (bhi > 0 && ahi > i64::MAX - bhi));
    if lo_ok && hi_ok {
        (alo + blo, ahi + bhi)
    } else {
        (i64::MIN, i64::MAX)
    }
}

fn uadd(alo: u64, ahi: u64, blo: u64, bhi: u64) -> (u64, u64) {
    if ahi > u64::MAX - bhi {
        (0, u64::MAX)
    } else {
        (alo + blo, ahi + bhi)
    }
}

/// `AX_W_FWD`: the domain of node `n` from its operands'.
fn row_w_fwd(ar: &Arena, st: &mut St, n: u32) {
    let mut d = top();
    match node_in(ar, n) {
        Node::And(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            d.z = x.z | y.z;
            d.o = x.o & y.o;
        }
        Node::Or(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            d.o = x.o | y.o;
            d.z = x.z & y.z;
        }
        Node::Xor(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            let kn = (x.z | x.o) & (y.z | y.o);
            d.o = ((x.o & y.z) | (x.z & y.o)) & kn;
            d.z = kn & !d.o;
        }
        Node::Add(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            let (lo, hi) = sadd(x.slo, x.shi, y.slo, y.shi);
            d.slo = lo;
            d.shi = hi;
            let (ul, uh) = uadd(x.ulo, x.uhi, y.ulo, y.uhi);
            d.ulo = ul;
            d.uhi = uh;
        }
        Node::Sub(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            // a - b = a + (-b): negating `[blo, bhi]` overflows only at `i64::MIN`.
            if y.slo != i64::MIN {
                let (lo, hi) = sadd(x.slo, x.shi, -y.shi, -y.slo);
                d.slo = lo;
                d.shi = hi;
            }
            if x.ulo >= y.uhi {
                d.ulo = x.ulo - y.uhi;
                d.uhi = x.uhi - y.ulo;
            }
        }
        Node::Shift(s, a, k) => {
            let x = dom_of(ar, st, a);
            let k = (k % 64) as u32;
            if s == SH_SHL {
                d.o = x.o << k;
                d.z = (x.z << k) | low_mask(k);
            } else if s == SH_SHR {
                d.o = x.o >> k;
                d.z = (x.z >> k) | !(u64::MAX >> k);
                d.ulo = x.ulo >> k;
                d.uhi = x.uhi >> k;
            } else if s == SH_SAR {
                d.o = ((x.o as i64) >> k) as u64;
                d.z = ((x.z as i64) >> k) as u64;
                d.slo = x.slo >> k;
                d.shi = x.shi >> k;
            } else {
                st.bad = true;
                return;
            }
        }
        _ => {
            st.bad = true;
            return;
        }
    }
    meet(ar, st, n, d);
}

/// The `k` low bits set (`k < 64`).
fn low_mask(k: u32) -> u64 {
    if k == 0 {
        0
    } else {
        u64::MAX >> (64 - k)
    }
}

/// `AX_W_BWD`: operands' domains from node `n`'s.
fn row_w_bwd(ar: &Arena, st: &mut St, n: u32) {
    let r = dom_of(ar, st, n);
    match node_in(ar, n) {
        Node::And(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            // A 1 of the result is a 1 of both; a 0 of the result with a known 1 of the other
            // operand is a 0.
            let mut da = top();
            da.o = r.o;
            da.z = r.z & y.o;
            let mut db = top();
            db.o = r.o;
            db.z = r.z & x.o;
            if imm_in(ar, a).is_none() {
                meet(ar, st, a, da);
            }
            if imm_in(ar, b).is_none() {
                meet(ar, st, b, db);
            }
        }
        Node::Or(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            let mut da = top();
            da.z = r.z;
            da.o = r.o & y.z;
            let mut db = top();
            db.z = r.z;
            db.o = r.o & x.z;
            if imm_in(ar, a).is_none() {
                meet(ar, st, a, da);
            }
            if imm_in(ar, b).is_none() {
                meet(ar, st, b, db);
            }
        }
        Node::Xor(a, b) => {
            let (x, y) = (dom_of(ar, st, a), dom_of(ar, st, b));
            // a = r ^ b on the bits both are known.
            let kr = r.z | r.o;
            let ka = kr & (y.z | y.o);
            let oa = ((r.o & y.z) | (r.z & y.o)) & ka;
            let kb = kr & (x.z | x.o);
            let ob = ((r.o & x.z) | (r.z & x.o)) & kb;
            let mut da = top();
            da.o = oa;
            da.z = ka & !oa;
            let mut db = top();
            db.o = ob;
            db.z = kb & !ob;
            if imm_in(ar, a).is_none() {
                meet(ar, st, a, da);
            }
            if imm_in(ar, b).is_none() {
                meet(ar, st, b, db);
            }
        }
        Node::Add(a, b) => {
            // One constant operand: the other is `r - k` (signed, no wrap).
            match (imm_in(ar, a), imm_in(ar, b)) {
                (None, Some(k)) => {
                    let ks = k as i64;
                    if ks != i64::MIN {
                        let (lo, hi) = sadd(r.slo, r.shi, -ks, -ks);
                        let mut d = top();
                        d.slo = lo;
                        d.shi = hi;
                        meet(ar, st, a, d);
                    }
                }
                (Some(k), None) => {
                    let ks = k as i64;
                    if ks != i64::MIN {
                        let (lo, hi) = sadd(r.slo, r.shi, -ks, -ks);
                        let mut d = top();
                        d.slo = lo;
                        d.shi = hi;
                        meet(ar, st, b, d);
                    }
                }
                _ => {}
            }
        }
        Node::Sub(a, b) => {
            // `r = a - k`: `a = r + k`.
            if let (None, Some(k)) = (imm_in(ar, a), imm_in(ar, b)) {
                let ks = k as i64;
                let (lo, hi) = sadd(r.slo, r.shi, ks, ks);
                let mut d = top();
                d.slo = lo;
                d.shi = hi;
                meet(ar, st, a, d);
            }
        }
        Node::Shift(s, a, k) => {
            let k = (k % 64) as u32;
            let mut d = top();
            if s == SH_SHL {
                // Bit i of a is bit i + k of r (for i < 64 - k).
                d.o = r.o >> k;
                d.z = (r.z >> k) & low_mask(64 - k);
            } else if s == SH_SHR || s == SH_SAR {
                // Bit i of a is bit i - k of r (for i >= k, below the sign copies).
                let keep = if s == SH_SHR { u64::MAX >> k } else { u64::MAX >> k >> 1 };
                d.o = (r.o & keep) << k;
                d.z = (r.z & keep) << k;
            } else {
                st.bad = true;
                return;
            }
            if imm_in(ar, a).is_none() {
                meet(ar, st, a, d);
            }
        }
        _ => st.bad = true,
    }
}

/// `AX_LIT_TAG`: `Literal n`'s primary tag, from `Γ.lit_kinds`.
fn row_lit_tag(ar: &Arena, g: &Gamma, st: &mut St, w: u32) {
    let n = match node_in(ar, w) {
        Node::Literal(n) => n,
        _ => {
            st.bad = true;
            return;
        }
    };
    let mut tag: u64 = 4;
    let mut i = 0;
    while i < g.lit_kinds.len() {
        if g.lit_kinds[i].0 == n {
            tag = g.lit_kinds[i].1;
        }
        i += 1;
    }
    // LIT-NONIMM: list (1) or boxed (2) only.
    if tag != 1 && tag != 2 {
        st.bad = true;
        return;
    }
    let mut d = top();
    d.o = tag;
    d.z = 3 & !tag;
    meet(ar, st, w, d);
}

// ---------------------------------------------------------------------------------------------
// Bridging rows
// ---------------------------------------------------------------------------------------------

/// The word of value operand `v` in `Γ.epoch` (`wexpand`), keeping every value leaf
/// (`NONE`: no word, the step does not apply).
fn word(ar: &mut Arena, g: &Gamma, v: u32, work: &mut u64) -> u32 {
    if v == NONE {
        return NONE;
    }
    let w = wexpand(ar, &g.lits, v, g.epoch, work);
    if w == NONE || !crate::certcheck_word::value_leaves_kept(ar, v, NONE, w, NONE) || unborn_leaf(ar, g, v) {
        NONE
    } else {
        w
    }
}

fn listed(xs: &[u32], x: u32) -> bool {
    let mut f = false;
    let mut i = 0;
    while i < xs.len() && !f {
        f = xs[i] == x;
        i += 1;
    }
    f
}

/// Does value node `v` read a `Val` leaf of `Γ.unborn` (through value operations)?
fn unborn_leaf(ar: &Arena, g: &Gamma, v: u32) -> bool {
    let mut todo: Vec<u32> = Vec::new();
    todo.push(v);
    let mut hit = false;
    let mut i = 0;
    while i < todo.len() && !hit && i < 4096 {
        let n = todo[i];
        match node_in(ar, n) {
            Node::Val(_) => {
                let mut j = 0;
                while j < g.unborn.len() {
                    if g.unborn[j] == n {
                        hit = true;
                    }
                    j += 1;
                }
            }
            Node::Op(_, a, b) | Node::Fails(_, a, b) => {
                if a != NONE && !listed(&todo, a) {
                    todo.push(a);
                }
                if b != NONE && !listed(&todo, b) {
                    todo.push(b);
                }
            }
            _ => {}
        }
        i += 1;
    }
    // Too many nodes to tell: treated as reading one (fail-closed).
    hit || i >= 4096
}

/// `x` is the word `[w + off]` read in `Γ.epoch`.
fn load_at(ar: &Arena, g: &Gamma, x: u32, w: u32, off: i64) -> bool {
    if x == NONE {
        return false;
    }
    match node_in(ar, x) {
        Node::Load(a, e) => e == g.epoch && base_off(ar, a) == (w, off),
        _ => false,
    }
}

fn base_off(ar: &Arena, addr: u32) -> (u32, i64) {
    match node_in(ar, addr) {
        Node::Add(b, k) => match node_in(ar, k) {
            Node::Imm(c) => (b, c as i64),
            _ => (addr, 0),
        },
        Node::Sub(b, k) => match node_in(ar, k) {
            Node::Imm(c) => (b, (c as i64).wrapping_neg()),
            _ => (addr, 0),
        },
        _ => (addr, 0),
    }
}

/// The memory word `[w + off]` of `Γ.epoch` a row reads: `hint` when it is that load, else (a
/// `NONE` argument) the first such load among the subterms of `Γ.lits` (`NONE`: none).
fn pick(ar: &Arena, g: &Gamma, hint: u32, w: u32, off: i64) -> u32 {
    if hint != NONE {
        return if load_at(ar, g, hint, w, off) { hint } else { NONE };
    }
    let mut todo: Vec<u32> = Vec::new();
    lit_operands(ar, g, &mut todo);
    let mut found = NONE;
    let mut i = 0;
    while i < todo.len() && found == NONE && i < WALK_MAX {
        let n = todo[i];
        if load_at(ar, g, n, w, off) {
            found = n;
        } else {
            push_word_kids(ar, n, &mut todo);
        }
        i += 1;
    }
    found
}

/// The resolved term comparison `TermCmp(_, wa, wb, Γ.epoch, _)` among the subterms of `Γ.lits`.
fn find_term_cmp(ar: &Arena, g: &Gamma, wa: u32, wb: u32) -> u32 {
    let mut todo: Vec<u32> = Vec::new();
    lit_operands(ar, g, &mut todo);
    let mut found = NONE;
    let mut i = 0;
    while i < todo.len() && found == NONE && i < WALK_MAX {
        let n = todo[i];
        let hit = match crate::certcheck_word::term_cmp_of(node_in(ar, n)) {
            Some((_, a, b, y, _)) => a == wa && b == wb && y == g.epoch,
            None => false,
        };
        if hit {
            found = n;
        } else {
            push_word_kids(ar, n, &mut todo);
        }
        i += 1;
    }
    found
}

/// Most nodes a search over the literals' subterms visits.
const WALK_MAX: usize = 4096;

/// The operands of every literal of `Γ.lits`.
fn lit_operands(ar: &Arena, g: &Gamma, out: &mut Vec<u32>) {
    let mut i = 0;
    while i < g.lits.v.len() {
        if let Node::SetCC(_, a, b) = node_in(ar, g.lits.v[i].0) {
            list_push(out, a);
            list_push(out, b);
        }
        i += 1;
    }
}

fn list_push(out: &mut Vec<u32>, n: u32) {
    if n != NONE && !listed(out, n) {
        out.push(n);
    }
}

/// The operands of a word node (not through value nodes).
fn push_word_kids(ar: &Arena, n: u32, out: &mut Vec<u32>) {
    match node_in(ar, n) {
        Node::Add(a, b) | Node::Sub(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) | Node::Mul(a, b) | Node::SetCC(_, a, b) => {
            list_push(out, a);
            list_push(out, b);
        }
        Node::Shift(_, a, _) | Node::Load(a, _) => list_push(out, a),
        _ => {}
    }
}

/// `AX_SEED`: `AX_LIT` for every literal of `Γ.lits`.
fn row_seed(ar: &Arena, g: &Gamma, st: &mut St) {
    let mut i = 0;
    while i < g.lits.v.len() && !st.bad && !st.bottom {
        row_lit(ar, g, st, i as u32);
        i += 1;
    }
}

/// Is `n` a word operation with a transfer rule?
fn has_transfer(ar: &Arena, n: u32) -> bool {
    match node_in(ar, n) {
        Node::And(_, _) | Node::Or(_, _) | Node::Xor(_, _) | Node::Add(_, _) | Node::Sub(_, _) => true,
        Node::Shift(s, _, _) => s == SH_SHL || s == SH_SHR || s == SH_SAR,
        _ => false,
    }
}

/// Are the two domain lists equal, entry by entry (no generic `PartialEq` on the tuple list:
/// the extraction has no model for it)?
fn doms_equal(a: &[(u32, Dom)], b: &[(u32, Dom)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut eq = true;
    let mut i = 0;
    while i < a.len() && eq {
        let (x, y) = (a[i].1, b[i].1);
        eq = a[i].0 == b[i].0 && x.z == y.z && x.o == y.o && x.slo == y.slo && x.shi == y.shi && x.ulo == y.ulo && x.uhi == y.uhi;
        i += 1;
    }
    eq
}

/// `AX_SATURATE`: the domain's propagation over the fixed node set (the literals' word subterms
/// and the goal's operand words and their word subterms), to a fixed point within
/// `SAT_ROUNDS_PER_NODE * |nodes|` rounds (else refused), then `AX_TYPE_INV` / `AX_HDR_INV` for
/// every true value fact. Each transfer is charged to `work`.
fn row_saturate(ar: &mut Arena, g: &Gamma, st: &mut St, work: &mut u64) {
    let mut nodes: Vec<u32> = Vec::new();
    lit_operands(ar, g, &mut nodes);
    if g.goal != NONE {
        let (x, y) = match node_in(ar, g.goal) {
            Node::Op(_, x, y) | Node::Fails(_, x, y) => (x, y),
            _ => (NONE, NONE),
        };
        let wx = word(ar, g, x, work);
        let wy = word(ar, g, y, work);
        list_push(&mut nodes, wx);
        list_push(&mut nodes, wy);
    }
    let mut i = 0;
    while i < nodes.len() && i < WALK_MAX {
        let n = nodes[i];
        push_word_kids(ar, n, &mut nodes);
        i += 1;
    }
    let limit: u64 = (SAT_ROUNDS_PER_NODE as u64).saturating_mul(nodes.len() as u64).saturating_add(1);
    let mut rounds: u64 = 0;
    let mut changed = true;
    while changed && rounds < limit && !st.bad && !st.bottom {
        let before = st.doms.clone();
        let ex_before = st.ex.len();
        let mut j = 0;
        while j < nodes.len() && !st.bad && !st.bottom {
            if has_transfer(ar, nodes[j]) {
                *work = work.saturating_add(2);
                row_w_fwd(ar, st, nodes[j]);
                row_w_bwd(ar, st, nodes[j]);
            }
            j += 1;
        }
        changed = !doms_equal(&st.doms, &before) || st.ex.len() != ex_before;
        rounds += 1;
    }
    if changed && !st.bottom {
        // No fixed point within the bound: refused (fail-closed).
        st.bad = true;
        return;
    }
    // Inverse bridging for every true value fact (a fact a row cannot use is skipped).
    let mut v = 0;
    while v < st.vals.len() && !st.bad && !st.bottom {
        let (c, b) = st.vals[v];
        if b {
            let s = Step { row: AX_TYPE_INV, a: c, b: NONE, c: NONE, d: NONE, k: 0 };
            let was = st.bad;
            match node_in(ar, c) {
                Node::Op(op, _, _) if op >= OP_TYPE_TEST && op < OP_TYPE_TEST + 100 => row_type_inv(ar, g, st, s, work),
                Node::Op(op, _, _) if op == OP_IS_TAGGED_TUPLE || op == OP_TEST_ARITY => row_hdr_inv(ar, g, st, Step { row: AX_HDR_INV, a: c, b: NONE, c: NONE, d: NONE, k: 0 }, work),
                _ => {}
            }
            if st.bad && !was {
                st.bad = false;
            }
        }
        v += 1;
    }
}

/// A value fact `(cond, b)` concluded; contradicting a known one is `⊥`.
fn conclude(st: &mut St, cond: u32, b: bool) {
    if has_val(&st.vals, cond, !b) {
        st.bottom = true;
    }
    st.vals.push((cond, b));
}

/// `type_shape` (`certcheck_mach`'s table, codes other than 8 / 9).
fn shape(code: u16) -> Option<crate::certcheck_word::TypeShape> {
    crate::certcheck_word::type_shape(code)
}

/// `AX_TYPE`: type test `s.a` is `s.k != 0`.
fn row_type(ar: &mut Arena, g: &Gamma, st: &mut St, s: Step, work: &mut u64) {
    use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUBTAG_MASK, HDR_SUB_BIN};
    let (op, v) = match node_in(ar, s.a) {
        Node::Op(op, v, b) if b == NONE => (op, v),
        _ => {
            st.bad = true;
            return;
        }
    };
    if op < OP_TYPE_TEST || op >= OP_TYPE_TEST + 100 {
        st.bad = true;
        return;
    }
    let code = op - OP_TYPE_TEST;
    let holds = s.k != 0;
    let w = word(ar, g, v, work);
    if w == NONE {
        st.bad = true;
        return;
    }
    let dw = dom_of(ar, st, w);
    let boxed = mask_is(dw, 3, 2);
    let not_boxed = mask_not(dw, 3, 2);
    let hb = pick(ar, g, s.b, w, -2);
    let hdr_ok = hb != NONE;
    let dh = if hdr_ok { dom_of(ar, st, hb) } else { top() };
    let ok = if code == 8 || code == 9 {
        // `is_binary` / `is_bitstring` (D5).
        let fc = pick(ar, g, s.c, w, 14);
        let sd = pick(ar, g, s.d, w, 6);
        let flag_ok = fc != NONE;
        let size_ok = sd != NONE;
        let df = if flag_ok { dom_of(ar, st, fc) } else { top() };
        let ds = if size_ok { dom_of(ar, st, sd) } else { top() };
        let m = HDR_SUBTAG_MASK;
        let refc = hdr_ok && mask_is(dh, m, HDR_REFC_BIN);
        let heap = hdr_ok && mask_is(dh, m, HDR_HEAP_BIN);
        let sub = hdr_ok && mask_is(dh, m, HDR_SUB_BIN);
        let other = hdr_ok && mask_not(dh, m, HDR_REFC_BIN) && mask_not(dh, m, HDR_HEAP_BIN) && mask_not(dh, m, HDR_SUB_BIN);
        let flag_clear = flag_ok && mask_is(df, 1u64 << 62, 0);
        let flag_set = flag_ok && mask_is(df, 1u64 << 62, 1u64 << 62);
        let whole = size_ok && mask_is(ds, 7, 0);
        let odd = size_ok && mask_not(ds, 7, 0);
        let not_bits = not_boxed || (boxed && (other || (sub && flag_set)));
        if holds {
            if code == 8 {
                boxed && (refc || (heap && whole) || (sub && flag_clear && whole))
            } else {
                boxed && (refc || heap || (sub && flag_clear))
            }
        } else if code == 8 {
            not_bits || (boxed && (heap || sub) && odd)
        } else {
            not_bits
        }
    } else {
        let (imms, subs) = match shape(code) {
            Some(x) => x,
            None => {
                st.bad = true;
                return;
            }
        };
        let mut any_true = false;
        let mut all_false = true;
        let mut j = 0;
        while j < imms.len() {
            if mask_is(dw, imms[j].0, imms[j].1) {
                any_true = true;
            }
            if !mask_not(dw, imms[j].0, imms[j].1) {
                all_false = false;
            }
            j += 1;
        }
        let mut sub_in = false;
        let mut sub_none = hdr_ok;
        let mut t = 0;
        while t < subs.len() {
            if hdr_ok && mask_is(dh, HDR_SUBTAG_MASK, subs[t]) {
                sub_in = true;
            }
            if !(hdr_ok && mask_not(dh, HDR_SUBTAG_MASK, subs[t])) {
                sub_none = false;
            }
            t += 1;
        }
        if holds {
            any_true || (boxed && sub_in)
        } else {
            all_false && (subs.is_empty() || not_boxed || (boxed && sub_none))
        }
    };
    if ok {
        conclude(st, s.a, holds);
    } else {
        st.bad = true;
    }
}

/// `AX_TYPE_INV`: a true type-test fact `s.a` seeds its word: the immediate test when the type
/// has exactly one and no boxed form; boxed and the subtag (on header load `s.b`) when it has
/// exactly one boxed subtag and no immediate form.
fn row_type_inv(ar: &mut Arena, g: &Gamma, st: &mut St, s: Step, work: &mut u64) {
    use crate::abi::HDR_SUBTAG_MASK;
    if !has_val(&st.vals, s.a, true) {
        st.bad = true;
        return;
    }
    let (op, v) = match node_in(ar, s.a) {
        Node::Op(op, v, b) if b == NONE => (op, v),
        _ => {
            st.bad = true;
            return;
        }
    };
    if op < OP_TYPE_TEST || op >= OP_TYPE_TEST + 100 {
        st.bad = true;
        return;
    }
    let (imms, subs) = match shape(op - OP_TYPE_TEST) {
        Some(x) => x,
        None => {
            st.bad = true;
            return;
        }
    };
    let w = word(ar, g, v, work);
    if w == NONE {
        st.bad = true;
        return;
    }
    if imms.len() == 1 && subs.is_empty() {
        let mut d = top();
        d.o = imms[0].1 & imms[0].0;
        d.z = imms[0].0 & !imms[0].1;
        meet(ar, st, w, d);
    } else if imms.is_empty() && subs.len() == 1 {
        let mut d = top();
        d.o = 2;
        d.z = 1;
        meet(ar, st, w, d);
        let hb = pick(ar, g, s.b, w, -2);
        if hb != NONE {
            let mut h = top();
            h.o = subs[0] & HDR_SUBTAG_MASK;
            h.z = HDR_SUBTAG_MASK & !subs[0];
            meet(ar, st, hb, h);
        }
    } else {
        st.bad = true;
    }
}

/// `AX_HDR`: `IS_TAGGED_TUPLE(v, arity, atom)` / `TEST_ARITY(v, n)` (`s.a`) is `s.k != 0`, from
/// the header load `s.b` and the field-0 load `s.c`.
fn row_hdr(ar: &mut Arena, g: &Gamma, st: &mut St, s: Step, work: &mut u64) {
    use crate::abi::{encode_atom, make_header, HDR_TUPLE};
    let (op, v, p) = match node_in(ar, s.a) {
        Node::Op(op, v, p) => (op, v, p),
        _ => {
            st.bad = true;
            return;
        }
    };
    let holds = s.k != 0;
    let w = word(ar, g, v, work);
    let hb = if w == NONE { NONE } else { pick(ar, g, s.b, w, -2) };
    if hb == NONE {
        st.bad = true;
        return;
    }
    let dw = dom_of(ar, st, w);
    let dh = dom_of(ar, st, hb);
    let ok = if op == OP_IS_TAGGED_TUPLE {
        let pk = match node_in(ar, p) {
            Node::Int(x) => x as u64,
            _ => {
                st.bad = true;
                return;
            }
        };
        let (arity, atom) = (pk >> 32, pk & 0xFFFF_FFFF);
        if arity == 0 || arity >= 0x100_0000 || atom >= 0x100_0000 {
            st.bad = true;
            return;
        }
        let hdr = make_header(HDR_TUPLE, arity);
        let at = encode_atom(atom as u32);
        let fc = pick(ar, g, s.c, w, 6);
        let f_ok = fc != NONE;
        let df = if f_ok { dom_of(ar, st, fc) } else { top() };
        let h_is = known(dh) == Some(hdr);
        let h_not = word_ne(st, hb, dh, hdr);
        let f_is = f_ok && known(df) == Some(at);
        let f_not = f_ok && word_ne(st, fc, df, at);
        if holds {
            mask_is(dw, 3, 2) && h_is && f_is
        } else {
            // Not boxed: no tuple. Boxed: the header or field 0 differs. A header that is not
            // `hdr` decides false either way.
            mask_not(dw, 3, 2) || h_not || (h_is && f_not)
        }
    } else if op == OP_TEST_ARITY {
        // On a non-tuple `TestArity` is malformed in the src (`SafeFrom`), as `W_HDR_ARITY`.
        let n = match node_in(ar, p) {
            Node::Int(x) if x >= 0 && x < 0x4000_0000 => x as u64,
            _ => {
                st.bad = true;
                return;
            }
        };
        let hdr = make_header(HDR_TUPLE, n);
        if holds {
            known(dh) == Some(hdr)
        } else {
            word_ne(st, hb, dh, hdr)
        }
    } else {
        false
    };
    if ok {
        conclude(st, s.a, holds);
    } else {
        st.bad = true;
    }
}

/// `AX_HDR_INV`: a true `IS_TAGGED_TUPLE` / `TEST_ARITY` fact seeds the header (`s.b`), and for
/// `IS_TAGGED_TUPLE` boxed and field 0 (`s.c`).
fn row_hdr_inv(ar: &mut Arena, g: &Gamma, st: &mut St, s: Step, work: &mut u64) {
    use crate::abi::{encode_atom, make_header, HDR_TUPLE};
    if !has_val(&st.vals, s.a, true) {
        st.bad = true;
        return;
    }
    let (op, v, p) = match node_in(ar, s.a) {
        Node::Op(op, v, p) => (op, v, p),
        _ => {
            st.bad = true;
            return;
        }
    };
    let w = word(ar, g, v, work);
    let hb = if w == NONE { NONE } else { pick(ar, g, s.b, w, -2) };
    if hb == NONE || p == NONE {
        st.bad = true;
        return;
    }
    let pk = match node_in(ar, p) {
        Node::Int(x) if x >= 0 => x as u64,
        _ => {
            st.bad = true;
            return;
        }
    };
    if op == OP_IS_TAGGED_TUPLE {
        let (arity, atom) = (pk >> 32, pk & 0xFFFF_FFFF);
        if arity == 0 || arity >= 0x100_0000 || atom >= 0x100_0000 {
            st.bad = true;
            return;
        }
        let mut d = top();
        d.o = 2;
        d.z = 1;
        meet(ar, st, w, d);
        meet(ar, st, hb, exact(make_header(HDR_TUPLE, arity)));
        let fc = pick(ar, g, s.c, w, 6);
        if fc != NONE {
            meet(ar, st, fc, exact(encode_atom(atom as u32)));
        }
    } else if op == OP_TEST_ARITY && pk < 0x4000_0000 {
        meet(ar, st, hb, exact(make_header(HDR_TUPLE, pk)));
    } else {
        st.bad = true;
    }
}

/// `x == y` known (same node, an equality literal, or both known and equal).
fn words_eq(ar: &Arena, st: &St, x: u32, y: u32) -> bool {
    if x == y {
        return true;
    }
    if has_rel(st, C_EQ, x, y) {
        return true;
    }
    match (known(dom_of(ar, st, x)), known(dom_of(ar, st, y))) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

/// `x != y` known.
fn words_ne(ar: &Arena, st: &St, x: u32, y: u32) -> bool {
    if has_rel(st, C_NE, x, y) {
        return true;
    }
    let (dx, dy) = (dom_of(ar, st, x), dom_of(ar, st, y));
    match (known(dx), known(dy)) {
        (Some(a), Some(b)) => a != b,
        (None, Some(b)) => word_ne(st, x, dx, b),
        (Some(a), None) => word_ne(st, y, dy, a),
        // Some bit known on both sides and different.
        (None, None) => (dx.o & dy.z) != 0 || (dx.z & dy.o) != 0,
    }
}

fn has_rel(st: &St, c: u8, x: u32, y: u32) -> bool {
    let sc = swap(c);
    let mut f = false;
    let mut i = 0;
    while i < st.rel.len() && !f {
        let (rc, a, b) = st.rel[i];
        f = (rc == c && a == x && b == y) || (rc == sc && a == y && b == x);
        i += 1;
    }
    f
}

/// `AX_WEQ` … `AX_TERMCMP`: Term compare `s.a` (`Op(OP_CMP + c, x, y)`) is `s.k != 0`.
fn row_cmp(ar: &mut Arena, g: &Gamma, st: &mut St, s: Step, work: &mut u64) {
    let (op, x, y) = match node_in(ar, s.a) {
        Node::Op(op, x, y) => (op, x, y),
        _ => {
            st.bad = true;
            return;
        }
    };
    if op < OP_CMP || op > OP_CMP + 5 || y == NONE {
        st.bad = true;
        return;
    }
    let c = op - OP_CMP;
    // Bools below are literal `true` / `false` branches, never a bare comparison bound to a
    // name (Aeneas extracts that as a `Prop`, and a later `if` on it has no `Decidable`).
    let holds = if s.k != 0 { true } else { false };
    let wa = word(ar, g, x, work);
    let wb = word(ar, g, y, work);
    if wa == NONE || wb == NONE || !crate::certcheck_word::value_leaves_kept(ar, x, y, wa, wb) {
        st.bad = true;
        return;
    }
    let (da, db) = (dom_of(ar, st, wa), dom_of(ar, st, wb));
    // `equal`: the decision says the terms are equal (`=:=` / `==` true, `=/=` / `/=` false).
    let eq_op = if c == 0 { true } else if c == 2 { true } else { false };
    let equal = if eq_op == holds { true } else { false };
    let exact_cmp = if c <= 1 { true } else { false };
    let arith_op = if c == 2 { true } else if c == 3 { true } else { false };
    let ok = if s.row == AX_WEQ {
        c <= 3 && equal && words_eq(ar, st, wa, wb)
    } else if s.row == AX_IMM_NE {
        exact_cmp && !equal && words_ne(ar, st, wa, wb) && (mask_is(da, 3, 3) || mask_is(db, 3, 3))
    } else if s.row == AX_TAG_NE {
        // The tag node `w & 3` of each side: its own domain may exclude a tag.
        let three = ar.imm(3);
        let ta = and_node(ar, wa, three);
        let tb = and_node(ar, wb, three);
        let (dta, dtb) = (dom_of(ar, st, ta), dom_of(ar, st, tb));
        let mut differ = false;
        let mut t: u64 = 0;
        while t < 4 {
            let a_is = if mask_is(da, 3, t) { true } else if known(dta) == Some(t) { true } else { false };
            let b_is = if mask_is(db, 3, t) { true } else if known(dtb) == Some(t) { true } else { false };
            let a_not = if mask_not(da, 3, t) { true } else { word_ne(st, ta, dta, t) };
            let b_not = if mask_not(db, 3, t) { true } else { word_ne(st, tb, dtb, t) };
            if (a_is && b_not) || (b_is && a_not) {
                differ = true;
            }
            t += 1;
        }
        exact_cmp && !equal && differ
    } else if s.row == AX_IMM_ARITH {
        arith_op && !equal && words_ne(ar, st, wa, wb) && mask_is(da, 3, 3) && mask_is(db, 3, 3)
    } else if s.row == AX_SMALL_ORD {
        let lt = if c == 4 { true } else { false };
        let ge = if c == 5 { true } else { false };
        let small = if mask_is(da, 15, 15) { mask_is(db, 15, 15) } else { false };
        // `<` holds iff the signed word order says `wa < wb`.
        let want_lt = if lt { holds } else if holds { false } else { true };
        let decided = if want_lt { slt_known(ar, st, wa, wb) } else { sge_known(ar, st, wa, wb) };
        (lt || ge) && small && decided
    } else {
        // `AX_TERMCMP`: the resolved runtime compare `s.b` = `TermCmp(exact, wa, wb, e, n)`,
        // of this epoch, against 0.
        let tb = if s.b == NONE { find_term_cmp(ar, g, wa, wb) } else { s.b };
        let shape = if tb == NONE {
            false
        } else {
            match crate::certcheck_word::term_cmp_of(node_in(ar, tb)) {
                Some((xe, a, b, ye, _)) => {
                    let xe_want = if exact_cmp { 1 } else { 0 };
                    if xe == xe_want && a == wa && b == wb && ye == g.epoch {
                        true
                    } else {
                        false
                    }
                }
                None => false,
            }
        };
        // `tb` is read only once its shape holds (so it is a node of the arena, never `NONE`).
        let dt = if shape { dom_of(ar, st, tb) } else { top() };
        let zero_is = if shape && known(dt) == Some(0) { true } else { false };
        let zero_ne = if shape { word_ne(st, tb, dt, 0) } else { false };
        if !shape {
            false
        } else if c == 4 || c == 5 {
            let lt_true = if dt.shi < 0 { true } else { false };
            let lt_false = if dt.slo >= 0 { true } else { false };
            let want_lt = if c == 4 { holds } else if holds { false } else { true };
            if want_lt {
                lt_true
            } else {
                lt_false
            }
        } else if equal {
            zero_is
        } else {
            zero_ne
        }
    };
    if ok {
        conclude(st, s.a, holds);
    } else {
        st.bad = true;
    }
}

/// `And(x, y)` as `Arena::alu` interns it (operands ordered, constants folded).
fn and_node(ar: &mut Arena, x: u32, y: u32) -> u32 {
    match (imm_in(ar, x), imm_in(ar, y)) {
        (Some(a), Some(b)) => ar.imm(a & b),
        _ => {
            if x == y {
                x
            } else if x <= y {
                ar.intern(Node::And(x, y))
            } else {
                ar.intern(Node::And(y, x))
            }
        }
    }
}

fn slt_known(ar: &Arena, st: &St, a: u32, b: u32) -> bool {
    if has_rel(st, C_LT, a, b) {
        return true;
    }
    let (da, db) = (dom_of(ar, st, a), dom_of(ar, st, b));
    da.shi < db.slo
}

fn sge_known(ar: &Arena, st: &St, a: u32, b: u32) -> bool {
    if a == b || has_rel(st, C_GE, a, b) {
        return true;
    }
    let (da, db) = (dom_of(ar, st, a), dom_of(ar, st, b));
    da.slo >= db.shi
}

/// `AX_PRIM`: src primitive `s.a` with a Bool result or a `Fails` form is `s.k != 0`.
fn row_prim(ar: &mut Arena, g: &Gamma, st: &mut St, s: Step, work: &mut u64) {
    let holds = s.k != 0;
    let ok = match node_in(ar, s.a) {
        Node::Op(op, x, y) if op == OP_EQ_I64 || op == OP_LT_I64 => {
            let wa = word(ar, g, x, work);
            let wb = word(ar, g, y, work);
            if wa == NONE || wb == NONE {
                false
            } else if op == OP_EQ_I64 {
                if holds {
                    words_eq(ar, st, wa, wb)
                } else {
                    words_ne(ar, st, wa, wb)
                }
            } else if holds {
                slt_known(ar, st, wa, wb)
            } else {
                sge_known(ar, st, wa, wb)
            }
        }
        Node::Fails(op, x, y) => {
            if holds {
                // The failing side is not derived here (fail-closed).
                false
            } else if op == OP_UNBOX_I64 {
                let w = word(ar, g, x, work);
                w != NONE && (mask_is(dom_of(ar, st, w), 15, 15) || is_small(ar, &g.lits, w))
            } else if op == OP_ADD_TERM || op == OP_SUB_TERM {
                let wa = word(ar, g, x, work);
                let wb = word(ar, g, y, work);
                if wa == NONE || wb == NONE {
                    false
                } else {
                    let small_a = mask_is(dom_of(ar, st, wa), 15, 15) || is_small(ar, &g.lits, wa);
                    let small_b = mask_is(dom_of(ar, st, wb), 15, 15) || is_small(ar, &g.lits, wb);
                    let fif = ar.imm(15);
                    let b15 = ar.add(wb, fif, true);
                    small_a && small_b && no_ovf(ar, &g.lits, wa, b15, op == OP_SUB_TERM)
                }
            } else if op == OP_ADD_I64 || op == OP_SUB_I64 {
                let wa = word(ar, g, x, work);
                let wb = word(ar, g, y, work);
                wa != NONE && wb != NONE && no_ovf(ar, &g.lits, wa, wb, op == OP_SUB_I64)
            } else {
                false
            }
        }
        _ => false,
    };
    if ok {
        conclude(st, s.a, holds);
    } else {
        st.bad = true;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::{AluOp, Cond, ShiftOp};
    use alloc::format;
    use crate::ssa_sym::sym::{cond_code, shift_code};

    /// `and_node` of two constants is the constant of their bitwise and (not `^` or `|`, which
    /// differ when the low bits differ), and of a constant with itself is that constant.
    #[test]
    fn and_node_of_constants_is_their_and() {
        let mut ar = Arena::new();
        let a = ar.imm(0b1010);
        let b = ar.imm(0b0110);
        let r = and_node(&mut ar, a, b);
        assert_eq!(imm_in(&ar, r), Some(0b0010));
        assert_eq!(r, ar.imm(0b0010));
        let r2 = and_node(&mut ar, b, a);
        assert_eq!(r2, r);
        let m = ar.imm(u64::MAX);
        assert_eq!(and_node(&mut ar, m, a), a);
    }

    #[test]
    fn codes_are_pinned() {
        assert_eq!(cond_code(Cond::Eq), C_EQ);
        assert_eq!(cond_code(Cond::Ne), C_NE);
        assert_eq!(cond_code(Cond::Lt), C_LT);
        assert_eq!(cond_code(Cond::Le), C_LE);
        assert_eq!(cond_code(Cond::Gt), C_GT);
        assert_eq!(cond_code(Cond::Ge), C_GE);
        assert_eq!(cond_code(Cond::Ult), C_ULT);
        assert_eq!(cond_code(Cond::Ule), C_ULE);
        assert_eq!(cond_code(Cond::Ugt), C_UGT);
        assert_eq!(cond_code(Cond::Uge), C_UGE);
        assert_eq!(shift_code(ShiftOp::Shl), SH_SHL);
        assert_eq!(shift_code(ShiftOp::Sar), SH_SAR);
        assert_eq!(shift_code(ShiftOp::Shr), SH_SHR);
    }

    fn gamma(lits: &[(u32, bool)]) -> Gamma {
        let mut l = Lits::new();
        for &(n, p) in lits {
            l.push(n, p);
        }
        Gamma { epoch: 0, lits: l, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal: NONE }
    }

    fn st(row: u16, a: u32, b: u32, c: u32, d: u32, k: u64) -> Step {
        Step { row, a, b, c, d, k }
    }

    fn load(ar: &mut Arena, w: u32, off: i64) -> u32 {
        let k = ar.imm(off as u64);
        let a = ar.add(w, k, false);
        ar.intern(Node::Load(a, 0))
    }

    /// B3's counterexample: a true constant `Ovf` literal (`MAX - (-1)` overflows) is no ⊥, and no
    /// other code past `C_UGE` on constants is either (true polarity: ignored; false: refused).
    #[test]
    fn non_order_constant_literal_is_not_bottom() {
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let mx = ar.imm(0x7FFF_FFFF_FFFF_FFFF);
        let m1 = ar.imm(0xFFFF_FFFF_FFFF_FFFF);
        let codes = [cond_code(Cond::Ovf), cond_code(Cond::NoOvf), cond_code(Cond::MulOvf), cond_code(Cond::Unord), cond_code(Cond::Ord)];
        let v = ar.val(0);
        let goal = ar.intern(Node::Op(OP_CMP, v, mx));
        let mut w = 0u64;
        for &c in codes.iter() {
            assert!(c > C_UGE);
            let lit = ar.intern(Node::SetCC(c, mx, m1));
            for &pol in [true, false].iter() {
                let g = gamma(&[(lit, pol)]);
                let r = derive_replay(&mut ar, &g, &[st(AX_LIT, 0, 0, 0, 0, 0)], &mut w);
                // Never ⊥; a negated non-order code has no `negate` and is refused (`bad`).
                assert!(!r.bottom, "code {} pol {}", c, pol);
                assert!(r.bad != pol, "code {} pol {}", c, pol);
                assert!(!concludes(&r, goal, true) && !concludes(&r, goal, false));
            }
        }
    }

    /// A step whose node ids are outside the arena (or a row needing `a` with no goal) is refused,
    /// never indexed: the oracle's census found `a = NONE` with `goal = NONE` panicking.
    #[test]
    fn foreign_node_ids_are_refused_not_indexed() {
        let mut ar = Arena::new();
        let v = ar.val(0);
        let far = 1_000_000u32;
        let mut w = 0u64;
        let g = gamma(&[]);
        for &r in [AX_LIT, AX_W_FWD, AX_W_BWD, AX_LIT_TAG, AX_TYPE, AX_TYPE_INV, AX_HDR, AX_HDR_INV, AX_WEQ, AX_PRIM].iter() {
            let st0 = derive_replay(&mut ar, &g, &[st(r, NONE, NONE, NONE, NONE, 0)], &mut w);
            assert!(st0.bad && !st0.bottom, "row {} no goal", r);
            let st1 = derive_replay(&mut ar, &g, &[st(r, far, NONE, NONE, NONE, 0)], &mut w);
            assert!(st1.bad, "row {} a out of arena", r);
            let st2 = derive_replay(&mut ar, &g, &[st(r, v, far, NONE, NONE, 0)], &mut w);
            assert!(st2.bad, "row {} b out of arena", r);
        }
        let mut g2 = gamma(&[]);
        g2.goal = far;
        let st3 = derive_replay(&mut ar, &g2, &[st(AX_SATURATE, NONE, NONE, NONE, NONE, 0)], &mut w);
        assert!(st3.bad && !concludes(&st3, far, true));
    }

    /// RC's mutation shapes: `AX_TERMCMP` with no resolved compare (`b = NONE`, none among
    /// `Γ`), and `AX_HDR_INV` on a one-operand true fact (`Op(op, v, NONE)`) whose header load is
    /// in `Γ`: both refused (`bad`), never an arena read at `NONE`.
    #[test]
    fn derive_refuses_missing_operands() {
        let mut ar = Arena::new();
        let x = ar.val(0);
        let y = ar.val(1);
        let cmp = ar.intern(Node::Op(OP_CMP, x, y));
        let mut w = 0u64;
        let g = gamma(&[]);
        for &k in [0u64, 1].iter() {
            let r = derive_replay(&mut ar, &g, &[st(AX_TERMCMP, cmp, NONE, NONE, NONE, k)], &mut w);
            assert!(r.bad && !concludes(&r, cmp, k != 0));
        }
        let v = ar.val(6);
        let h = load(&mut ar, v, -2);
        let hk = ar.imm(0x80);
        let lit = ar.intern(Node::SetCC(C_NE, h, hk));
        for &op in [OP_IS_TAGGED_TUPLE, OP_TEST_ARITY, OP_TYPE_TEST + 3].iter() {
            let c = ar.intern(Node::Op(op, v, NONE));
            let mut g2 = gamma(&[(lit, true)]);
            g2.vals.push((c, true));
            let r = derive_replay(&mut ar, &g2, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_HDR_INV, c, NONE, NONE, NONE, 1)], &mut w);
            assert!(r.bad, "op {}", op);
            let r2 = derive_replay(&mut ar, &g2, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_SATURATE, NONE, NONE, NONE, NONE, 0)], &mut w);
            assert!(!r2.bottom, "op {}", op);
        }
    }

    /// A word node with an absent operand (`NONE`): the transfer reads the operand's domain as
    /// top instead of indexing the arena (the oracle census panicked in `dom_of`).
    #[test]
    fn absent_operand_domain_is_top_not_indexed() {
        let mut ar = Arena::new();
        let n = ar.intern(Node::Shift(SH_SHL, NONE, 3));
        assert!(!ar.overflow);
        let st0 = St { doms: Vec::new(), ex: Vec::new(), rel: Vec::new(), vals: Vec::new(), bottom: false, bad: false };
        let t = dom_of(&ar, &st0, NONE);
        assert!(t.z == 0 && t.o == 0 && t.slo == i64::MIN && t.uhi == u64::MAX);
        let mut w = 0u64;
        let g = gamma(&[]);
        let r = derive_replay(&mut ar, &g, &[st(AX_W_FWD, n, NONE, NONE, NONE, 0), st(AX_W_BWD, n, NONE, NONE, NONE, 0)], &mut w);
        assert!(!r.bottom);
    }

    /// D3: `is_tagged_tuple(v, 2, a)` is false when the header differs, without a boxed literal.
    #[test]
    fn header_ne_decides_tagged_tuple_false() {
        use crate::abi::{make_header, HDR_TUPLE};
        let mut ar = Arena::new();
        let v = ar.val(6);
        let h = load(&mut ar, v, -2);
        let hk = ar.imm(make_header(HDR_TUPLE, 2));
        let lit = ar.intern(Node::SetCC(C_NE, h, hk));
        let p = ar.intern(Node::Int(((2u64 << 32) | 3) as i64));
        let cond = ar.intern(Node::Op(OP_IS_TAGGED_TUPLE, v, p));
        let g = gamma(&[(lit, true)]);
        let mut w = 0u64;
        let r = derive_replay(&mut ar, &g, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_HDR, cond, h, NONE, NONE, 0)], &mut w);
        assert!(concludes(&r, cond, false));
        // True needs boxed and the field: refused here.
        let r2 = derive_replay(&mut ar, &g, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_HDR, cond, h, NONE, NONE, 1)], &mut w);
        assert!(!concludes(&r2, cond, true));
        // A header load of another base is not this word's header.
        let other = ar.val(7);
        let h2 = load(&mut ar, other, -2);
        let r3 = derive_replay(&mut ar, &g, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_HDR, cond, h2, NONE, NONE, 0)], &mut w);
        assert!(r3.bad);
    }

    /// D4: a switch key `V =:= k` decided false by excluded points / an interval, in any order.
    #[test]
    fn word_domain_decides_switch_keys() {
        let mut ar = Arena::new();
        let v = ar.val(0);
        let k1 = ar.imm(1215);
        let k2 = ar.imm(1727);
        let lo = ar.imm(1800);
        let l1 = ar.intern(Node::SetCC(C_EQ, v, k1));
        let l2 = ar.intern(Node::SetCC(C_LT, v, lo));
        let l3 = ar.intern(Node::SetCC(C_EQ, v, k2));
        // V != 1215 (literal false), V >= 1800 (literal `<` false) ⇒ V =:= 107 (word 1727) false.
        let g = gamma(&[(l1, false), (l2, false)]);
        let key = ar.intern(Node::Int(107));
        let cond = ar.intern(Node::Op(OP_CMP, v, key));
        let mut w = 0u64;
        let r = derive_replay(&mut ar, &g, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_LIT, 1, 0, 0, 0, 0), st(AX_IMM_NE, cond, 0, 0, 0, 0)], &mut w);
        assert!(concludes(&r, cond, false), "{:?}", r.doms);
        // V == 1727 ⇒ =:= true.
        let g2 = gamma(&[(l3, true)]);
        let r2 = derive_replay(&mut ar, &g2, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_WEQ, cond, 0, 0, 0, 1)], &mut w);
        assert!(concludes(&r2, cond, true));
        // Contradictory literals: ⊥.
        let g3 = gamma(&[(l3, true), (l2, false)]);
        let r3 = derive_replay(&mut ar, &g3, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_LIT, 1, 0, 0, 0, 0)], &mut w);
        assert!(r3.bottom);
    }

    /// D6: two variables, different words, one immediate ⇒ `=:=` false; `==` needs both.
    #[test]
    fn imm_ne_two_variables() {
        let mut ar = Arena::new();
        let a = ar.val(1);
        let b = ar.val(2);
        let three = ar.imm(3);
        let ta = ar.alu(AluOp::And, a, three);
        let ne = ar.intern(Node::SetCC(C_EQ, a, b));
        let imm = ar.intern(Node::SetCC(C_EQ, ta, three));
        let g = gamma(&[(ne, false), (imm, true)]);
        let eqx = ar.intern(Node::Op(OP_CMP, a, b));
        let eqa = ar.intern(Node::Op(OP_CMP + 2, a, b));
        let seed = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_LIT, 1, 0, 0, 0, 0), st(AX_W_BWD, ta, 0, 0, 0, 0)];
        let mut w = 0u64;
        let mut s1 = seed.to_vec();
        s1.push(st(AX_IMM_NE, eqx, 0, 0, 0, 0));
        assert!(concludes(&derive_replay(&mut ar, &g, &s1, &mut w), eqx, false));
        let mut s2 = seed.to_vec();
        s2.push(st(AX_IMM_ARITH, eqa, 0, 0, 0, 0));
        assert!(!concludes(&derive_replay(&mut ar, &g, &s2, &mut w), eqa, false));
        // Both immediate through `(a & b) & 3 == 3`.
        let ab = ar.alu(AluOp::And, a, b);
        let t = ar.alu(AluOp::And, ab, three);
        let both = ar.intern(Node::SetCC(C_EQ, t, three));
        let g2 = gamma(&[(ne, false), (both, true)]);
        let s3 = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_LIT, 1, 0, 0, 0, 0), st(AX_W_BWD, t, 0, 0, 0, 0), st(AX_W_BWD, ab, 0, 0, 0, 0), st(AX_IMM_ARITH, eqa, 0, 0, 0, 0)];
        assert!(concludes(&derive_replay(&mut ar, &g2, &s3, &mut w), eqa, false));
    }

    /// D7: a non-boxed value is not `=:=` a tuple literal (`AX_LIT_TAG` + `AX_TAG_NE`).
    #[test]
    fn literal_tag_decides_exact_compare() {
        let mut ar = Arena::new();
        let v = ar.val(5);
        let three = ar.imm(3);
        let two = ar.imm(2);
        let t = ar.alu(AluOp::And, v, three);
        let lit = ar.intern(Node::SetCC(C_NE, t, two));
        let lc = ar.intern(Node::LitC(353));
        let cond = ar.intern(Node::Op(OP_CMP, v, lc));
        let lw = ar.intern(Node::Literal(353));
        let mut g = gamma(&[(lit, true)]);
        let mut w = 0u64;
        let steps = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_W_BWD, t, 0, 0, 0, 0), st(AX_LIT_TAG, lw, 0, 0, 0, 0), st(AX_TAG_NE, cond, 0, 0, 0, 0)];
        // Without the literal's kind the tag row does not apply.
        assert!(derive_replay(&mut ar, &g, &steps, &mut w).bad);
        g.lit_kinds.push((353, 2));
        let r = derive_replay(&mut ar, &g, &steps, &mut w);
        // `v & 3 != 2` alone leaves 1 / 3 open, but tag 2 known on the literal: they differ.
        assert!(concludes(&r, cond, false), "{:?} {:?}", r.doms, r.ex);
    }

    /// `AX_TAG_NE` with an immediate constant on one side (an atom, a small, nil: primary tag 3)
    /// and the other side known immediate (`X & 3 == 3`): both tags are 3, so `X =:= ok` is not
    /// decided false, in either operand order. (The constant's tag node is `and_node(w, 3)`.)
    #[test]
    fn tag_ne_refuses_equal_immediate_tags() {
        for k in 0..3 {
            let mut ar = Arena::new();
            let v = ar.val(5);
            let three = ar.imm(3);
            let t = ar.alu(AluOp::And, v, three);
            let lit = ar.intern(Node::SetCC(C_EQ, t, three));
            let c = match k {
                0 => ar.intern(Node::AtomC(7)),
                1 => ar.intern(Node::Int(42)),
                _ => ar.intern(Node::NilC),
            };
            let g = gamma(&[(lit, true)]);
            let mut w = 0u64;
            for &(x, y) in [(v, c), (c, v)].iter() {
                let cond = ar.intern(Node::Op(OP_CMP, x, y));
                let steps = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_W_BWD, t, 0, 0, 0, 0), st(AX_TAG_NE, cond, 0, 0, 0, 0)];
                let r = derive_replay(&mut ar, &g, &steps, &mut w);
                assert!(!concludes(&r, cond, false), "constant {k}: {:?}", r.doms);
            }
        }
    }

    /// D5 through the domain: REFC is a binary; a missing boxed fact decides nothing.
    #[test]
    fn binary_rows() {
        use crate::abi::{HDR_REFC_BIN, HDR_SUBTAG_MASK};
        let mut ar = Arena::new();
        let v = ar.val(3);
        let three = ar.imm(3);
        let two = ar.imm(2);
        let t = ar.alu(AluOp::And, v, three);
        let bx = ar.intern(Node::SetCC(C_EQ, t, two));
        let h = load(&mut ar, v, -2);
        let m = ar.imm(HDR_SUBTAG_MASK);
        let hs = ar.alu(AluOp::And, h, m);
        let rf = ar.imm(HDR_REFC_BIN);
        let hl = ar.intern(Node::SetCC(C_EQ, hs, rf));
        let cond = ar.intern(Node::Op(OP_TYPE_TEST + 8, v, NONE));
        let mut w = 0u64;
        let g = gamma(&[(bx, true), (hl, true)]);
        let steps = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_LIT, 1, 0, 0, 0, 0), st(AX_W_BWD, t, 0, 0, 0, 0), st(AX_W_BWD, hs, 0, 0, 0, 0), st(AX_TYPE, cond, h, NONE, NONE, 1)];
        assert!(concludes(&derive_replay(&mut ar, &g, &steps, &mut w), cond, true));
        let g2 = gamma(&[(hl, true)]);
        let s2 = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_W_BWD, hs, 0, 0, 0, 0), st(AX_TYPE, cond, h, NONE, NONE, 1)];
        assert!(!concludes(&derive_replay(&mut ar, &g2, &s2, &mut w), cond, true));
    }

    /// A decided `is_tuple(v)` seeds boxed and the subtag; then a header compare decides arity.
    #[test]
    fn value_fact_bridges_to_words() {
        use crate::abi::{make_header, HDR_TUPLE};
        let mut ar = Arena::new();
        let v = ar.val(6);
        let h = load(&mut ar, v, -2);
        let f0 = load(&mut ar, v, 6);
        let hk = ar.imm(make_header(HDR_TUPLE, 2));
        let ak = ar.imm(crate::abi::encode_atom(3));
        let l1 = ar.intern(Node::SetCC(C_EQ, h, hk));
        let l2 = ar.intern(Node::SetCC(C_EQ, f0, ak));
        let is_tuple = ar.intern(Node::Op(OP_TYPE_TEST + 12, v, NONE));
        let p = ar.intern(Node::Int(((2u64 << 32) | 3) as i64));
        let cond = ar.intern(Node::Op(OP_IS_TAGGED_TUPLE, v, p));
        let mut g = gamma(&[(l1, true), (l2, true)]);
        let mut w = 0u64;
        let steps = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_LIT, 1, 0, 0, 0, 0), st(AX_TYPE_INV, is_tuple, h, NONE, NONE, 0), st(AX_HDR, cond, h, f0, NONE, 1)];
        // No boxed fact without the value fact.
        assert!(!concludes(&derive_replay(&mut ar, &g, &steps, &mut w), cond, true));
        g.vals.push((is_tuple, true));
        assert!(concludes(&derive_replay(&mut ar, &g, &steps, &mut w), cond, true));
        // An unborn value: no word in this epoch.
        g.unborn.push(v);
        assert!(derive_replay(&mut ar, &g, &steps, &mut w).bad);
    }

    /// `is_tagged_tuple(v, arity, atom)` with the header and field 0 known equal to that arity's
    /// header and that atom, and `v` boxed: true for a real arity and atom; refused for arity 0
    /// (no 0-tuple has a field 0: the source test is false), arity `2^24` and atom `2^24`.
    #[test]
    fn tagged_tuple_arity_and_atom_ranges() {
        use crate::abi::{make_header, HDR_TUPLE};
        let run = |arity: u64, atom: u64| {
            let mut ar = Arena::new();
            let v = ar.val(6);
            let h = load(&mut ar, v, -2);
            let f0 = load(&mut ar, v, 6);
            let hk = ar.imm(make_header(HDR_TUPLE, arity));
            let ak = ar.imm(crate::abi::encode_atom(atom as u32));
            let l1 = ar.intern(Node::SetCC(C_EQ, h, hk));
            let l2 = ar.intern(Node::SetCC(C_EQ, f0, ak));
            let is_tuple = ar.intern(Node::Op(OP_TYPE_TEST + 12, v, NONE));
            let p = ar.intern(Node::Int(((arity << 32) | atom) as i64));
            let cond = ar.intern(Node::Op(OP_IS_TAGGED_TUPLE, v, p));
            let mut g = gamma(&[(l1, true), (l2, true)]);
            g.vals.push((is_tuple, true));
            let mut w = 0u64;
            let steps = [st(AX_LIT, 0, 0, 0, 0, 0), st(AX_LIT, 1, 0, 0, 0, 0), st(AX_TYPE_INV, is_tuple, h, NONE, NONE, 0), st(AX_HDR, cond, h, f0, NONE, 1)];
            let r = derive_replay(&mut ar, &g, &steps, &mut w);
            (concludes(&r, cond, true), r.bad)
        };
        assert_eq!(run(2, 3), (true, false));
        assert_eq!(run(1, 3), (true, false));
        assert_eq!(run(0, 3), (false, true));
        assert_eq!(run(1 << 24, 3), (false, true));
        assert_eq!(run(2, 1 << 24), (false, true));
    }

    /// `test_arity(v, n)` with the header known equal to `n`'s tuple header: true for `n` in
    /// `0 .. 2^30`; refused for a negative `n` and for `n >= 2^30` (no tuple has that arity, and
    /// the header of so large an arity may wrap onto a real one).
    #[test]
    fn test_arity_range() {
        use crate::abi::{make_header, HDR_TUPLE};
        let run = |n: i64| {
            let mut ar = Arena::new();
            let v = ar.val(6);
            let h = load(&mut ar, v, -2);
            let hk = ar.imm(make_header(HDR_TUPLE, n as u64));
            let l1 = ar.intern(Node::SetCC(C_EQ, h, hk));
            let p = ar.intern(Node::Int(n));
            let cond = ar.intern(Node::Op(OP_TEST_ARITY, v, p));
            let g = gamma(&[(l1, true)]);
            let mut w = 0u64;
            let r = derive_replay(&mut ar, &g, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_HDR, cond, h, NONE, NONE, 1)], &mut w);
            (concludes(&r, cond, true), r.bad)
        };
        assert_eq!(run(2), (true, false));
        assert_eq!(run(0), (true, false));
        assert_eq!(run((1 << 30) - 1), (true, false));
        assert_eq!(run(1 << 30), (false, true));
        assert_eq!(run(-1), (false, true));
        assert_eq!(run((1 << 58) + 2), (false, true));
    }

    /// Transfer rules: shifts and masks, forward and backward.
    #[test]
    fn transfer_rules() {
        let mut ar = Arena::new();
        let x = ar.val(1);
        let off = ar.intern(Node::Load(x, 0));
        let sh = ar.shift(ShiftOp::Shr, off, 62);
        let one = ar.imm(1);
        let f = ar.alu(AluOp::And, sh, one);
        let zero = ar.imm(0);
        let l = ar.intern(Node::SetCC(C_EQ, f, zero));
        let g = gamma(&[(l, true)]);
        let mut w = 0u64;
        let r = derive_replay(&mut ar, &g, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_W_BWD, f, 0, 0, 0, 0), st(AX_W_BWD, sh, 0, 0, 0, 0)], &mut w);
        assert!(!r.bad && !r.bottom);
        let d = dom_of(&ar, &r, off);
        assert_eq!(d.z & (1u64 << 62), 1u64 << 62);
        // Forward: a known word gives its shifted bits.
        let k = ar.imm(0xF0);
        let lk = ar.intern(Node::SetCC(C_EQ, off, k));
        let g2 = gamma(&[(lk, true)]);
        let s4 = ar.shift(ShiftOp::Shr, off, 4);
        let r2 = derive_replay(&mut ar, &g2, &[st(AX_LIT, 0, 0, 0, 0, 0), st(AX_W_FWD, s4, 0, 0, 0, 0)], &mut w);
        assert_eq!(known(dom_of(&ar, &r2, s4)), Some(0xF));
        // A step on the wrong node kind is refused.
        let r3 = derive_replay(&mut ar, &g2, &[st(AX_W_FWD, off, 0, 0, 0, 0)], &mut w);
        assert!(r3.bad);
        let r4 = derive_replay(&mut ar, &g2, &[st(999, 0, 0, 0, 0, 0)], &mut w);
        assert!(r4.bad);
    }

    /// The node-free form an oracle can write: `[AX_SEED, AX_SATURATE, row]` with the goal and
    /// the loads found by the replay itself.
    #[test]
    fn seed_saturate_and_implicit_goal() {
        use crate::abi::{make_header, HDR_REFC_BIN, HDR_SUBTAG_MASK, HDR_TUPLE};
        let mut w = 0u64;
        // D3: header != hdr ⇒ is_tagged_tuple false.
        let mut ar = Arena::new();
        let v = ar.val(6);
        let h = load(&mut ar, v, -2);
        let hk = ar.imm(make_header(HDR_TUPLE, 2));
        let lit = ar.intern(Node::SetCC(C_NE, h, hk));
        let p = ar.intern(Node::Int(((2u64 << 32) | 3) as i64));
        let cond = ar.intern(Node::Op(OP_IS_TAGGED_TUPLE, v, p));
        let mut g = gamma(&[(lit, true)]);
        g.goal = cond;
        let steps = [st(AX_SEED, 0, 0, 0, 0, 0), st(AX_SATURATE, 0, 0, 0, 0, 0), st(AX_HDR, NONE, NONE, NONE, NONE, 0)];
        assert!(concludes(&derive_replay(&mut ar, &g, &steps, &mut w), cond, false));
        // D5 with the masks propagated by saturation: boxed and REFC ⇒ is_binary.
        let mut ar2 = Arena::new();
        let v2 = ar2.val(3);
        let three = ar2.imm(3);
        let two = ar2.imm(2);
        let t = ar2.alu(AluOp::And, v2, three);
        let bx = ar2.intern(Node::SetCC(C_EQ, t, two));
        let h2 = load(&mut ar2, v2, -2);
        let m = ar2.imm(HDR_SUBTAG_MASK);
        let hs = ar2.alu(AluOp::And, h2, m);
        let rf = ar2.imm(HDR_REFC_BIN);
        let hl = ar2.intern(Node::SetCC(C_EQ, hs, rf));
        let cond2 = ar2.intern(Node::Op(OP_TYPE_TEST + 8, v2, NONE));
        let mut g2 = gamma(&[(bx, true), (hl, true)]);
        g2.goal = cond2;
        let steps2 = [st(AX_SEED, 0, 0, 0, 0, 0), st(AX_SATURATE, 0, 0, 0, 0, 0), st(AX_TYPE, NONE, NONE, NONE, NONE, 1)];
        assert!(concludes(&derive_replay(&mut ar2, &g2, &steps2, &mut w), cond2, true));
        // Without saturation the masks stay on the `And` nodes: not decided.
        let steps3 = [st(AX_SEED, 0, 0, 0, 0, 0), st(AX_TYPE, NONE, NONE, NONE, NONE, 1)];
        assert!(!concludes(&derive_replay(&mut ar2, &g2, &steps3, &mut w), cond2, true));
        // A value fact bridges through saturation: decided `is_tuple(v)` gives boxed.
        let mut ar3 = Arena::new();
        let v3 = ar3.val(6);
        let h3 = load(&mut ar3, v3, -2);
        let f3 = load(&mut ar3, v3, 6);
        let hk3 = ar3.imm(make_header(HDR_TUPLE, 2));
        let ak3 = ar3.imm(crate::abi::encode_atom(3));
        let l1 = ar3.intern(Node::SetCC(C_EQ, h3, hk3));
        let l2 = ar3.intern(Node::SetCC(C_EQ, f3, ak3));
        let is_tuple = ar3.intern(Node::Op(OP_TYPE_TEST + 12, v3, NONE));
        let p3 = ar3.intern(Node::Int(((2u64 << 32) | 3) as i64));
        let cond3 = ar3.intern(Node::Op(OP_IS_TAGGED_TUPLE, v3, p3));
        let mut g3 = gamma(&[(l1, true), (l2, true)]);
        g3.goal = cond3;
        g3.vals.push((is_tuple, true));
        let steps4 = [st(AX_SEED, 0, 0, 0, 0, 0), st(AX_SATURATE, 0, 0, 0, 0, 0), st(AX_HDR, NONE, NONE, NONE, NONE, 1)];
        assert!(concludes(&derive_replay(&mut ar3, &g3, &steps4, &mut w), cond3, true));
    }

    // ---- word-layer soundness, property-tested ----
    //
    // One invariant: for every concrete valuation ρ of the `Val` leaves, if every literal of Γ
    // holds under ρ, the replay is not ⊥ and everything it keeps (each domain, excluded point
    // and relation) holds of ρ. Graphs, literals and ρ are random; ρ picks Γ's polarities, so Γ
    // is always satisfiable and any ⊥ or violated fact is unsound.

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            // xorshift64*
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    const EDGE: [u64; 16] = [0, 1, 2, 3, 4, 7, 15, 63, 64, 0xFF, 1 << 32, (1 << 63) - 1, 1 << 63, u64::MAX, u64::MAX - 1, u64::MAX - 15];

    fn pick_word(r: &mut Rng) -> u64 {
        match r.below(4) {
            0 => EDGE[r.below(16) as usize],
            1 => r.below(64),
            2 => (r.below(64) as i64 - 32) as u64,
            _ => r.next(),
        }
    }

    fn eval(ar: &Arena, rho: &[u64], n: u32) -> u64 {
        match ar.get(n) {
            Node::Val(i) => rho[i as usize],
            Node::Imm(k) => k,
            Node::Add(a, b) => eval(ar, rho, a).wrapping_add(eval(ar, rho, b)),
            Node::Sub(a, b) => eval(ar, rho, a).wrapping_sub(eval(ar, rho, b)),
            Node::And(a, b) => eval(ar, rho, a) & eval(ar, rho, b),
            Node::Or(a, b) => eval(ar, rho, a) | eval(ar, rho, b),
            Node::Xor(a, b) => eval(ar, rho, a) ^ eval(ar, rho, b),
            Node::Mul(a, b) => eval(ar, rho, a).wrapping_mul(eval(ar, rho, b)),
            Node::Shift(s, a, k) => {
                let x = eval(ar, rho, a);
                let k = (k % 64) as u32;
                if s == SH_SHL {
                    x << k
                } else if s == SH_SHR {
                    x >> k
                } else {
                    ((x as i64) >> k) as u64
                }
            }
            Node::SetCC(c, a, b) => cond_holds(c, eval(ar, rho, a), eval(ar, rho, b)) as u64,
            other => panic!("eval: not a word node {other:?}"),
        }
    }

    /// The condition codes' meaning, written apart from `const_cond`.
    fn cond_holds(c: u8, a: u64, b: u64) -> bool {
        match c {
            C_EQ => a == b,
            C_NE => a != b,
            C_LT => (a as i64) < (b as i64),
            C_LE => (a as i64) <= (b as i64),
            C_GT => (a as i64) > (b as i64),
            C_GE => (a as i64) >= (b as i64),
            C_ULT => a < b,
            C_ULE => a <= b,
            C_UGT => a > b,
            C_UGE => a >= b,
            // `Ovf` / `NoOvf` of the compare `a - b` (signed).
            10 => (a as i64).checked_sub(b as i64).is_none(),
            11 => (a as i64).checked_sub(b as i64).is_some(),
            _ => panic!("code {c}"),
        }
    }

    fn in_dom(d: Dom, v: u64) -> bool {
        v & d.z == 0 && v & d.o == d.o && d.slo <= v as i64 && v as i64 <= d.shi && d.ulo <= v && v <= d.uhi
    }

    /// A random word graph over `nv` leaves; returns its nodes (leaves and constants first).
    fn random_graph(ar: &mut Arena, r: &mut Rng, nv: u32) -> Vec<u32> {
        let mut pool: Vec<u32> = Vec::new();
        for i in 0..nv {
            pool.push(ar.val(i));
        }
        for _ in 0..2 {
            let k = pick_word(r);
            pool.push(ar.imm(k));
        }
        let ops = 1 + r.below(6);
        for _ in 0..ops {
            let a = pool[r.below(pool.len() as u64) as usize];
            let b = if r.below(2) == 0 {
                let k = pick_word(r);
                ar.imm(k)
            } else {
                pool[r.below(pool.len() as u64) as usize]
            };
            let n = match r.below(10) {
                // Raw sums with a constant on either side (`ar.add` folds and orders them):
                // the transfer rows' one-constant arms.
                7 => {
                    let k = ar.imm(pick_word(r));
                    ar.intern(Node::Add(k, a))
                }
                8 => {
                    let k = ar.imm(pick_word(r));
                    ar.intern(Node::Add(a, k))
                }
                9 => {
                    let k = ar.imm(pick_word(r));
                    ar.intern(Node::Sub(a, k))
                }
                0 => ar.add(a, b, false),
                1 => ar.add(a, b, true),
                2 => ar.alu(AluOp::And, a, b),
                3 => ar.alu(AluOp::Or, a, b),
                4 => ar.alu(AluOp::Xor, a, b),
                5 => {
                    let op = [ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar][r.below(3) as usize];
                    let amt = r.below(64) as u8;
                    ar.shift(op, a, amt)
                }
                _ => ar.alu(AluOp::Sub, a, b),
            };
            pool.push(n);
        }
        pool
    }

    fn check_sound(ar: &Arena, rho: &[u64], r: &St, what: &str) {
        assert!(!r.bottom, "{what}: ⊥ on a satisfiable Γ (ρ = {rho:?})");
        if r.bad {
            return;
        }
        for &(n, d) in &r.doms {
            let v = eval(ar, rho, n);
            assert!(in_dom(d, v), "{what}: node {n} = {:?} is {v:#x} under ρ = {rho:?}, outside {d:?}", ar.get(n));
        }
        for &(n, k) in &r.ex {
            assert_ne!(eval(ar, rho, n), k, "{what}: excluded point {k:#x} of node {n} taken under ρ = {rho:?}");
        }
        for &(c, x, y) in &r.rel {
            assert!(cond_holds(c, eval(ar, rho, x), eval(ar, rho, y)), "{what}: relation ({c}, {x}, {y}) false under ρ = {rho:?}");
        }
    }

    #[test]
    fn word_layer_sound_on_random_graphs() {
        let mut r = Rng(0x9E37_79B9_7F4A_7C15);
        let mut kept = 0usize;
        for it in 0..20_000 {
            let mut ar = Arena::new();
            let nv = 1 + r.below(2) as u32;
            let pool = random_graph(&mut ar, &mut r, nv);
            let rho: Vec<u64> = (0..nv).map(|_| pick_word(&mut r)).collect();
            // Literals: random compares among the graph's words and constants, signed by ρ.
            let mut g = gamma(&[]);
            let nl = 1 + r.below(3);
            for _ in 0..nl {
                let x = pool[r.below(pool.len() as u64) as usize];
                let y = if r.below(3) == 0 {
                    pool[r.below(pool.len() as u64) as usize]
                } else {
                    // A constant near x's value under ρ, so the literal cuts close.
                    let v = eval(&ar, &rho, x);
                    let k = match r.below(3) {
                        0 => v,
                        1 => v.wrapping_add(r.below(5)).wrapping_sub(2),
                        _ => pick_word(&mut r),
                    };
                    ar.imm(k)
                };
                // The ten orders, and now and then an overflow condition (no word order: the
                // domain must learn nothing from it).
                let c = r.below(12) as u8;
                let n = ar.intern(Node::SetCC(c, x, y));
                let pol = cond_holds(c, eval(&ar, &rho, x), eval(&ar, &rho, y));
                g.lits.push(n, pol);
            }
            let mut w = 0u64;
            // The domain's own fixed point.
            let full = derive_replay(&mut ar, &g, &[st(AX_SEED, 0, 0, 0, 0, 0), st(AX_SATURATE, 0, 0, 0, 0, 0)], &mut w);
            check_sound(&ar, &rho, &full, &format!("#{it} saturate"));
            if !full.bad {
                kept += full.doms.len();
            }
            // Single literals and single transfer steps, in a random order.
            let mut steps = Vec::new();
            for i in 0..nl {
                steps.push(st(AX_LIT, i as u32, 0, 0, 0, 0));
            }
            for _ in 0..6 {
                let n = pool[r.below(pool.len() as u64) as usize];
                if has_transfer(&ar, n) {
                    let row = if r.below(2) == 0 { AX_W_FWD } else { AX_W_BWD };
                    steps.push(st(row, n, 0, 0, 0, 0));
                }
            }
            let manual = derive_replay(&mut ar, &g, &steps, &mut w);
            check_sound(&ar, &rho, &manual, &format!("#{it} steps {steps:?}"));
        }
        // The property is not vacuous: the replays keep facts.
        assert!(kept > 20_000, "only {kept} domains kept");
    }

    fn empty_st() -> St {
        St { doms: Vec::new(), ex: Vec::new(), rel: Vec::new(), vals: Vec::new(), bottom: false, bad: false }
    }

    /// A domain holding `v`, loosened at random (bits forgotten, interval ends widened).
    fn loose_dom(r: &mut Rng, v: u64) -> Dom {
        let keep = r.next() | r.next();
        let mut d = exact(v);
        d.z &= keep;
        d.o &= keep;
        if r.below(3) != 0 {
            d.slo = (v as i64).saturating_sub(r.below(4) as i64);
            d.shi = (v as i64).saturating_add(r.below(4) as i64);
        } else {
            d.slo = i64::MIN;
            d.shi = i64::MAX;
        }
        if r.below(3) != 0 {
            d.ulo = v.saturating_sub(r.below(4));
            d.uhi = v.saturating_add(r.below(4));
        } else {
            d.ulo = 0;
            d.uhi = u64::MAX;
        }
        d
    }

    /// `reduce` keeps every value the input domain and the excluded points allow, and reaches
    /// the normal form its comments state (known bits bound the unsigned ends; a known sign
    /// bit picks the signed half; on the non-negative half the intervals agree; no end is an
    /// excluded point; a single point has every bit known).
    #[test]
    fn reduce_sound_and_normal() {
        let mut r = Rng(0xD1B5_4A32_D192_ED03);
        for it in 0..50_000 {
            let v = pick_word(&mut r);
            let d0 = loose_dom(&mut r, v);
            let mut st = empty_st();
            for _ in 0..r.below(4) {
                // Excluded points near the ends (never v itself).
                let k = match r.below(4) {
                    0 => d0.slo as u64,
                    1 => d0.shi as u64,
                    2 => d0.ulo,
                    _ => d0.uhi,
                };
                let k = if r.below(2) == 0 { k } else { k.wrapping_add(1) };
                if k != v {
                    st.ex.push((7, k));
                }
            }
            let d1 = reduce(&st, 7, d0);
            assert!(in_dom(d1, v), "#{it}: reduce({d0:?}, ex {:?}) = {d1:?} lost {v:#x}", st.ex);
            // One call is not always a fixed point (the single-point step sets the bits after
            // the unsigned ends were bounded by them); the normal form is the fixed point's.
            let mut d = d1;
            let mut n = 0;
            loop {
                let e = reduce(&st, 7, d);
                assert!(in_dom(e, v), "#{it}: reduce lost {v:#x} on round {n}");
                if e == d || n == 8 {
                    break;
                }
                d = e;
                n += 1;
            }
            assert!(n < 8, "#{it}: reduce does not settle: {d:?}");
            assert!(d.ulo >= d.o && d.uhi <= !d.z, "#{it}: unsigned ends not bounded by bits: {d:?}");
            if d.z >> 63 == 1 {
                assert!(d.slo >= 0, "#{it}: sign known 0, slo {}", d.slo);
            }
            if d.o >> 63 == 1 {
                assert!(d.shi <= -1, "#{it}: sign known 1, shi {}", d.shi);
            }
            if d.slo >= 0 {
                assert!(d.ulo >= d.slo as u64 && d.uhi <= d.shi as u64, "#{it}: halves disagree {d:?}");
                assert!(d.uhi > 0x7FFF_FFFF_FFFF_FFFF || d.shi <= d.uhi as i64, "#{it}: shi above uhi {d:?}");
                assert!(d.ulo > 0x7FFF_FFFF_FFFF_FFFF || d.slo >= d.ulo as i64, "#{it}: slo below ulo {d:?}");
            }
            if d.slo < d.shi {
                assert!(!is_excluded(&st, 7, d.slo as u64) && !is_excluded(&st, 7, d.shi as u64), "#{it}: signed end excluded {d:?}");
            }
            if d.ulo < d.uhi {
                assert!(!is_excluded(&st, 7, d.ulo) && !is_excluded(&st, 7, d.uhi), "#{it}: unsigned end excluded {d:?}");
            }
            if d.slo == d.shi {
                assert_eq!(known(d), Some(d.slo as u64), "#{it}: single point not exact {d:?}");
            }
        }
        // An excluded single point empties the domain.
        let mut st = empty_st();
        st.ex.push((7, 5));
        assert!(dom_empty(reduce(&st, 7, exact(5))));
        assert!(!dom_empty(reduce(&st, 7, exact(6))));
    }

    /// The domain queries (`known`, `mask_is`, `mask_not`, `word_ne`) never claim what a value
    /// in the domain contradicts, and on an exact domain they decide every question.
    #[test]
    fn domain_queries_sound_and_exact() {
        let mut r = Rng(0x94D0_49BB_1331_11EB);
        for it in 0..50_000 {
            let v = pick_word(&mut r);
            let exact_case = r.below(3) == 0;
            let d = if exact_case { exact(v) } else { loose_dom(&mut r, v) };
            let mut st = empty_st();
            let k = match r.below(4) {
                0 => v,
                1 => v.wrapping_add(1),
                2 => v.wrapping_sub(1),
                _ => pick_word(&mut r),
            };
            if r.below(4) == 0 && k != v {
                st.ex.push((3, k));
            }
            let m = match r.below(3) {
                0 => 3,
                1 => 0x3F,
                _ => r.next(),
            };
            let w = if r.below(2) == 0 { v } else { pick_word(&mut r) };
            if let Some(x) = known(d) {
                assert_eq!(x, v, "#{it}: known {d:?}");
            }
            if mask_is(d, m, w) {
                assert_eq!(v & m, w & m, "#{it}: mask_is {d:?} {m:#x} {w:#x}");
            }
            if mask_not(d, m, w) {
                assert_ne!(v & m, w & m, "#{it}: mask_not {d:?} {m:#x} {w:#x}");
            }
            if word_ne(&st, 3, d, k) {
                assert_ne!(v, k, "#{it}: word_ne {d:?} {k:#x}");
            }
            if exact_case {
                assert_eq!(known(d), Some(v));
                assert_eq!(mask_is(d, m, w), v & m == w & m, "#{it}: exact mask_is");
                assert_eq!(mask_not(d, m, w), v & m != w & m, "#{it}: exact mask_not");
                assert_eq!(word_ne(&empty_st(), 3, d, k), v != k, "#{it}: exact word_ne");
            }
        }
        // Each disjunct of `word_ne` decides alone.
        let st = empty_st();
        let mut d = top();
        d.slo = 10;
        assert!(word_ne(&st, 3, d, 9) && !word_ne(&st, 3, d, 10));
        let mut d = top();
        d.shi = 10;
        assert!(word_ne(&st, 3, d, 11) && !word_ne(&st, 3, d, 10));
        let mut d = top();
        d.ulo = 10;
        assert!(word_ne(&st, 3, d, 9) && !word_ne(&st, 3, d, 10));
        let mut d = top();
        d.uhi = 10;
        assert!(word_ne(&st, 3, d, 11) && !word_ne(&st, 3, d, 10));
        let mut st2 = empty_st();
        st2.ex.push((3, 4));
        assert!(word_ne(&st2, 3, top(), 4) && !word_ne(&st2, 3, top(), 5) && !word_ne(&st2, 2, top(), 4));
    }

    /// `const_cond`, `negate`, `swap`, `sadd`, `uadd` against their definitions on edge values.
    #[test]
    fn word_helpers_match_definitions() {
        let vals: Vec<u64> = EDGE.iter().copied().chain([5u64, (-1i64) as u64, (-5i64) as u64, i64::MIN as u64 + 1]).collect();
        for c in 0..10u8 {
            for &a in &vals {
                for &b in &vals {
                    assert_eq!(const_cond(c, a, b), cond_holds(c, a, b), "const_cond {c} {a:#x} {b:#x}");
                    assert_eq!(cond_holds(negate(c), a, b), !cond_holds(c, a, b), "negate {c}");
                    assert_eq!(cond_holds(swap(c), b, a), cond_holds(c, a, b), "swap {c}");
                }
            }
        }
        let iv: Vec<i64> = vals.iter().map(|&x| x as i64).collect();
        for &alo in &iv {
            for &ahi in &iv {
                for &blo in &iv {
                    for &bhi in &iv {
                        if alo > ahi || blo > bhi {
                            continue;
                        }
                        let (lo, hi) = sadd(alo, ahi, blo, bhi);
                        let (rlo, rhi) = (alo as i128 + blo as i128, ahi as i128 + bhi as i128);
                        if rlo >= i64::MIN as i128 && rhi <= i64::MAX as i128 {
                            assert_eq!((lo as i128, hi as i128), (rlo, rhi), "sadd exact {alo} {ahi} {blo} {bhi}");
                        } else {
                            assert_eq!((lo, hi), (i64::MIN, i64::MAX), "sadd overflow {alo} {ahi} {blo} {bhi}");
                        }
                    }
                }
            }
        }
        for &alo in &vals {
            for &ahi in &vals {
                for &blo in &vals {
                    for &bhi in &vals {
                        if alo > ahi || blo > bhi {
                            continue;
                        }
                        let (lo, hi) = uadd(alo, ahi, blo, bhi);
                        if ahi as u128 + bhi as u128 <= u64::MAX as u128 {
                            assert_eq!((lo, hi), (alo + blo, ahi + bhi));
                        } else {
                            assert_eq!((lo, hi), (0, u64::MAX));
                        }
                    }
                }
            }
        }
    }

    /// Whether exact operands make `n` exact through the domain's transfers.
    fn pinnable(ar: &Arena, rho: &[u64], n: u32) -> bool {
        match ar.get(n) {
            Node::Val(_) | Node::Imm(_) => true,
            Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) => pinnable(ar, rho, a) && pinnable(ar, rho, b),
            Node::Shift(_, a, _) => pinnable(ar, rho, a),
            Node::Add(a, b) => {
                let (x, y) = (eval(ar, rho, a) as i64, eval(ar, rho, b) as i64);
                x.checked_add(y).is_some() && signed_pinnable(ar, rho, a) && signed_pinnable(ar, rho, b)
            }
            Node::Sub(a, b) => {
                let (x, y) = (eval(ar, rho, a) as i64, eval(ar, rho, b) as i64);
                y != i64::MIN && x.checked_sub(y).is_some() && signed_pinnable(ar, rho, a) && signed_pinnable(ar, rho, b)
            }
            _ => false,
        }
    }

    /// Pinned with an exact signed interval (the add / sub transfer reads only the signed
    /// interval): leaves and adds carry one; a bitwise node only when non-negative (`reduce`
    /// turns known bits into a signed interval through the known-0 sign bit only).
    fn signed_pinnable(ar: &Arena, rho: &[u64], n: u32) -> bool {
        match ar.get(n) {
            Node::Val(_) | Node::Imm(_) | Node::Add(..) | Node::Sub(..) => pinnable(ar, rho, n),
            _ => pinnable(ar, rho, n) && (eval(ar, rho, n) as i64) >= 0,
        }
    }

    /// Precision: with every leaf pinned by an `==` literal, saturation pins every bitwise and
    /// shift node, and every add / sub whose signed result does not overflow.
    #[test]
    fn exact_leaves_pin_the_graph() {
        let mut r = Rng(0xBF58_476D_1CE4_E5B9);
        for it in 0..5_000 {
            let mut ar = Arena::new();
            let nv = 1 + r.below(2) as u32;
            let pool = random_graph(&mut ar, &mut r, nv);
            let rho: Vec<u64> = (0..nv).map(|_| pick_word(&mut r)).collect();
            let mut g = gamma(&[]);
            for i in 0..nv {
                let k = ar.imm(rho[i as usize]);
                let n = ar.intern(Node::SetCC(C_EQ, pool[i as usize], k));
                g.lits.push(n, true);
            }
            // Name every graph node through one more literal so saturation walks it.
            for &n in &pool[nv as usize..] {
                if ar.imm_of(n).is_none() {
                    let any = ar.imm(0);
                    let l = ar.intern(Node::SetCC(C_ULE, any, n));
                    g.lits.push(l, true);
                }
            }
            let mut w = 0u64;
            let s = derive_replay(&mut ar, &g, &[st(AX_SEED, 0, 0, 0, 0, 0), st(AX_SATURATE, 0, 0, 0, 0, 0)], &mut w);
            assert!(!s.bottom && !s.bad, "#{it}: refused");
            check_sound(&ar, &rho, &s, &format!("#{it} pinned"));
            for &n in &pool {
                let expect = pinnable(&ar, &rho, n);
                if expect {
                    assert_eq!(known(dom_of(&ar, &s, n)), Some(eval(&ar, &rho, n)), "#{it}: node {n} = {:?} not pinned ({:?})", ar.get(n), dom_of(&ar, &s, n));
                }
            }
        }
    }
}

/// The value layer against a concrete term model (mutation-test coverage, RC 2026-12-16).
///
/// A model is a heap and one term word per `Val` leaf: small integers, atoms, `[]`, pids, cons
/// cells, and boxed objects (tuples with an atom or small in field 0, bignums, floats, maps,
/// funs, refs, refc / heap / sub binaries with a size word and a match-context flag word).
/// Raw `I64` leaves sit beside them. The value conditions (type tests, `IS_TAGGED_TUPLE`,
/// `TEST_ARITY`, the six term compares, the `I64` compares, `Fails` of `UNBOX` / term and `I64`
/// add and sub) get their truth from the model; `Γ`'s literals are drawn from word templates
/// over the leaves' words and heap fields with their model polarity, and `Γ.vals` from the
/// conditions' truth, so `Γ` always holds of the model. Random derivations are replayed: no
/// replay may reach `⊥`, every value fact concluded must be the model's, and every word fact
/// left (domains, excluded points, relations) must hold of the model's words.
#[cfg(test)]
mod value_model_tests {
    extern crate std;
    use super::*;
    use crate::abi::*;
    use crate::certcheck_mach::{OPQ_FLAGS_COND, OPQ_TERM_CMP};
    use crate::mach::{AluOp, Cond};
    use crate::ssa_sym::sym::cond_code;
    use alloc::collections::BTreeMap as TMap; // test models only (check-aeneas-subset rule 4 is for non-test code)
    use alloc::format;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
        fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
            xs[self.below(xs.len() as u64) as usize]
        }
    }

    fn mem0(a: u64) -> u64 {
        let mut z = a ^ 0x9E37_79B9_7F4A_7C15;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z ^ (z >> 31)
    }

    /// The model: each leaf's word, its class for the term order, the heap.
    struct Model {
        words: Vec<u64>,
        class: Vec<u8>,
        heap: TMap<u64, u64>,
    }

    impl Model {
        fn rd(&self, a: u64) -> u64 {
            match self.heap.get(&a) {
                Some(v) => *v,
                None => mem0(a),
            }
        }
        fn boxed(&self, w: u64) -> bool {
            w & 3 == 2
        }
        fn hdr(&self, w: u64) -> u64 {
            self.rd(w.wrapping_sub(2))
        }
    }

    fn small(w: u64) -> bool {
        w & 15 == 15
    }

    /// A random term leaf: its word and class (Erlang order: number < atom < ref < fun < port
    /// < pid < tuple < map < nil < list < bitstring).
    fn gen_term(r: &mut Rng, m: &mut Model, next_box: &mut u64) {
        let p = *next_box;
        *next_box += 0x100;
        let (w, class) = match r.below(16) {
            0..=3 => {
                let n = r.pick(&[0i64, 1, -1, 5, -7, 100, (1 << 59) - 1, -(1 << 59)]) + if r.below(2) == 0 { 0 } else { r.below(8) as i64 };
                (((n as u64) << 4) | 15, 0)
            }
            4 | 5 => ((r.below(6) << 6) | TAG_ATOM, 1),
            6 => (TERM_NIL, 8),
            7 => ((r.below(4) << 6) | TAG_PID, 5),
            8 => (p | 1, 9),
            9..=11 => {
                let arity = r.below(4);
                m.heap.insert(p, make_header(HDR_TUPLE, arity));
                let f0 = if r.below(2) == 0 { (r.below(6) << 6) | TAG_ATOM } else { (r.below(3) << 4) | 15 };
                m.heap.insert(p + 8, f0);
                (p | 2, 6)
            }
            12 | 13 => {
                let sub = r.pick(&[HDR_REFC_BIN, HDR_HEAP_BIN, HDR_SUB_BIN]);
                m.heap.insert(p, make_header(sub, 2));
                m.heap.insert(p + 8, r.pick(&[0u64, 8, 16, 3, 13, 64]));
                m.heap.insert(p + 16, if r.below(2) == 0 { 0 } else { 1 << 62 });
                (p | 2, 10)
            }
            _ => {
                let (sub, class) = r.pick(&[(HDR_BIGNUM_POS, 0u8), (HDR_BIGNUM_NEG, 0), (HDR_FLOAT, 0), (HDR_MAP, 7), (HDR_FUN, 3), (HDR_REF, 2), (HDR_EXPORT, 3), (HDR_NATIVE_RECORD, 7)]);
                m.heap.insert(p, make_header(sub, 1));
                m.heap.insert(p + 8, r.next());
                (p | 2, class)
            }
        };
        m.words.push(w);
        m.class.push(class);
    }

    fn is_bitstring(m: &Model, w: u64) -> bool {
        if !m.boxed(w) {
            return false;
        }
        let s = m.hdr(w) & HDR_SUBTAG_MASK;
        let flag = m.rd(w + 14) & (1 << 62) != 0;
        s == HDR_REFC_BIN || s == HDR_HEAP_BIN || (s == HDR_SUB_BIN && !flag)
    }

    fn type_holds(m: &Model, code: u16, w: u64) -> bool {
        if code == 9 {
            return is_bitstring(m, w);
        }
        if code == 8 {
            let s = m.hdr(w) & HDR_SUBTAG_MASK;
            return is_bitstring(m, w) && (s == HDR_REFC_BIN || m.rd(w + 6) & 7 == 0);
        }
        let (imms, subs) = crate::certcheck_word::type_shape(code).unwrap();
        imms.iter().any(|&(mask, imm)| w & mask == imm) || (m.boxed(w) && subs.contains(&(m.hdr(w) & HDR_SUBTAG_MASK)))
    }

    /// The term order of two leaves' terms: numbers by value (smalls; a boxed number by its
    /// word), everything else by class, then word. Equal exactly when the words are equal.
    fn term_cmp(m: &Model, a: usize, b: usize) -> i64 {
        let (wa, wb) = (m.words[a], m.words[b]);
        if wa == wb {
            return 0;
        }
        let key = |w: u64, c: u8| -> (u8, i64, u64) { (c, if small(w) { (w as i64) >> 4 } else { i64::MAX }, w) };
        if key(wa, m.class[a]) < key(wb, m.class[b]) {
            -1
        } else {
            1
        }
    }

    /// The value conditions: kinds and operands (leaf indices, or the parameter).
    #[derive(Clone, Copy, Debug)]
    enum Cnd {
        Type(u16, usize),
        Itt(usize, u64, u64),
        Arity(usize, u64),
        Cmp(u16, usize, usize),
        EqI(usize, usize),
        LtI(usize, usize),
        FailUnbox(usize),
        FailTerm(bool, usize, usize),
        FailI64(bool, usize, usize),
    }

    fn ovf_add(a: u64, b: u64) -> bool {
        (a as i64).checked_add(b as i64).is_none()
    }

    fn ovf_sub(a: u64, b: u64) -> bool {
        (a as i64).checked_sub(b as i64).is_none()
    }

    fn truth(m: &Model, c: Cnd) -> bool {
        let w = |i: usize| m.words[i];
        match c {
            Cnd::Type(code, v) => type_holds(m, code, w(v)),
            Cnd::Itt(v, ar, at) => m.boxed(w(v)) && m.hdr(w(v)) == make_header(HDR_TUPLE, ar) && m.rd(w(v) + 6) == encode_atom(at as u32),
            Cnd::Arity(v, n) => m.hdr(w(v)) == make_header(HDR_TUPLE, n),
            Cnd::Cmp(k, a, b) => {
                let o = term_cmp(m, a, b);
                match k {
                    0 | 2 => o == 0,
                    1 | 3 => o != 0,
                    4 => o < 0,
                    _ => o >= 0,
                }
            }
            Cnd::EqI(a, b) => w(a) == w(b),
            Cnd::LtI(a, b) => (w(a) as i64) < (w(b) as i64),
            Cnd::FailUnbox(a) => !small(w(a)),
            Cnd::FailTerm(sub, a, b) => {
                let b15 = w(b).wrapping_sub(15);
                !(small(w(a)) && small(w(b)) && !(if sub { ovf_sub(w(a), b15) } else { ovf_add(w(a), b15) }))
            }
            Cnd::FailI64(sub, a, b) => {
                if sub {
                    ovf_sub(w(a), w(b))
                } else {
                    ovf_add(w(a), w(b))
                }
            }
        }
    }

    fn node_of(ar: &mut Arena, c: Cnd) -> u32 {
        let v = |ar: &mut Arena, i: usize| ar.val(i as u32);
        match c {
            Cnd::Type(code, x) => {
                let a = v(ar, x);
                ar.intern(Node::Op(OP_TYPE_TEST + code, a, NONE))
            }
            Cnd::Itt(x, arity, atom) => {
                let a = v(ar, x);
                let p = ar.intern(Node::Int(((arity << 32) | atom) as i64));
                ar.intern(Node::Op(OP_IS_TAGGED_TUPLE, a, p))
            }
            Cnd::Arity(x, n) => {
                let a = v(ar, x);
                let p = ar.intern(Node::Int(n as i64));
                ar.intern(Node::Op(OP_TEST_ARITY, a, p))
            }
            Cnd::Cmp(k, x, y) => {
                let (a, b) = (v(ar, x), v(ar, y));
                ar.intern(Node::Op(OP_CMP + k, a, b))
            }
            Cnd::EqI(x, y) => {
                let (a, b) = (v(ar, x), v(ar, y));
                ar.intern(Node::Op(OP_EQ_I64, a, b))
            }
            Cnd::LtI(x, y) => {
                let (a, b) = (v(ar, x), v(ar, y));
                ar.intern(Node::Op(OP_LT_I64, a, b))
            }
            Cnd::FailUnbox(x) => {
                let a = v(ar, x);
                ar.intern(Node::Fails(OP_UNBOX_I64, a, NONE))
            }
            Cnd::FailTerm(sub, x, y) => {
                let (a, b) = (v(ar, x), v(ar, y));
                ar.intern(Node::Fails(if sub { OP_SUB_TERM } else { OP_ADD_TERM }, a, b))
            }
            Cnd::FailI64(sub, x, y) => {
                let (a, b) = (v(ar, x), v(ar, y));
                ar.intern(Node::Fails(if sub { OP_SUB_I64 } else { OP_ADD_I64 }, a, b))
            }
        }
    }

    fn holds(c: u8, a: u64, b: u64) -> bool {
        match c {
            C_EQ => a == b,
            C_NE => a != b,
            C_LT => (a as i64) < (b as i64),
            C_LE => (a as i64) <= (b as i64),
            C_GT => (a as i64) > (b as i64),
            C_GE => (a as i64) >= (b as i64),
            C_ULT => a < b,
            C_ULE => a <= b,
            C_UGT => a > b,
            C_UGE => a >= b,
            10 => ovf_sub(a, b),
            11 => !ovf_sub(a, b),
            _ => panic!("code {c}"),
        }
    }

    /// A word node's value in the model (`Val` leaves: their words; loads: the heap).
    fn ev(ar: &Arena, m: &Model, n: u32) -> u64 {
        match ar.get(n) {
            Node::Val(i) => m.words[i as usize],
            Node::Imm(k) => k,
            Node::Add(a, b) => ev(ar, m, a).wrapping_add(ev(ar, m, b)),
            Node::Sub(a, b) => ev(ar, m, a).wrapping_sub(ev(ar, m, b)),
            Node::And(a, b) => ev(ar, m, a) & ev(ar, m, b),
            Node::Or(a, b) => ev(ar, m, a) | ev(ar, m, b),
            Node::Xor(a, b) => ev(ar, m, a) ^ ev(ar, m, b),
            Node::Mul(a, b) => ev(ar, m, a).wrapping_mul(ev(ar, m, b)),
            Node::Shift(s, a, k) => {
                let x = ev(ar, m, a);
                let k = (k % 64) as u32;
                if s == SH_SHL {
                    x << k
                } else if s == SH_SHR {
                    x >> k
                } else {
                    ((x as i64) >> k) as u64
                }
            }
            Node::Load(a, e) => {
                assert_eq!(e, 0);
                m.rd(ev(ar, m, a))
            }
            Node::SetCC(c, a, b) => holds(c, ev(ar, m, a), ev(ar, m, b)) as u64,
            Node::Opaque(k, a, b) if k == OPQ_FLAGS_COND => {
                let c = ev(ar, m, a);
                let (x, y) = match ar.get(b) {
                    Node::Add(x, y) => (ev(ar, m, x), ev(ar, m, y)),
                    other => panic!("flags of {other:?}"),
                };
                (if c == 10 { ovf_add(x, y) } else { !ovf_add(x, y) }) as u64
            }
            Node::Opaque(k, a, b) => {
                let (exact, xa, xb, e, _) = crate::certcheck_word::term_cmp_of(Node::Opaque(k, a, b)).expect("a term compare");
                assert_eq!(e, 0);
                let _ = exact;
                let (ia, ib) = match (ar.get(xa), ar.get(xb)) {
                    (Node::Val(i), Node::Val(j)) => (i as usize, j as usize),
                    other => panic!("term compare of {other:?}"),
                };
                term_cmp(m, ia, ib) as u64
            }
            other => panic!("ev: {other:?}"),
        }
    }

    /// A random literal over the leaves' words, with its model polarity.
    fn gen_lit(r: &mut Rng, ar: &mut Arena, m: &Model, terms: &[usize], ints: &[usize], focus: &[usize]) -> (u32, bool) {
        let t = if !focus.is_empty() && r.below(4) != 0 { r.pick(focus) } else { r.pick(terms) };
        let w = ar.val(t as u32);
        let wv = m.words[t];
        let imm = |ar: &mut Arena, k: u64| ar.imm(k);
        let ld = |ar: &mut Arena, off: i64| {
            let k = ar.imm(off as u64);
            let a = ar.add(w, k, false);
            ar.intern(Node::Load(a, 0))
        };
        let (c, x, y) = match r.below(13) {
            0 => {
                let k = imm(ar, 3);
                let a = ar.alu(AluOp::And, w, k);
                let t = imm(ar, r.pick(&[0u64, 1, 2, 3]));
                (C_EQ, a, t)
            }
            1 => {
                let k = imm(ar, 15);
                let a = ar.alu(AluOp::And, w, k);
                (C_EQ, a, k)
            }
            2 => {
                let k = imm(ar, 0x3F);
                let a = ar.alu(AluOp::And, w, k);
                let t = imm(ar, r.pick(&[TAG_ATOM, TAG_PID, TAG_PORT, 0x3F]));
                (C_EQ, a, t)
            }
            3 => {
                let h = ld(ar, -2);
                let k = imm(ar, HDR_SUBTAG_MASK);
                let a = ar.alu(AluOp::And, h, k);
                let s = imm(ar, r.pick(&[HDR_TUPLE, HDR_REFC_BIN, HDR_HEAP_BIN, HDR_SUB_BIN, HDR_FLOAT, HDR_MAP, HDR_BIGNUM_POS]));
                (C_EQ, a, s)
            }
            4 => {
                let h = ld(ar, -2);
                let s = imm(ar, make_header(HDR_TUPLE, r.below(4)));
                (r.pick(&[C_EQ, C_NE]), h, s)
            }
            5 => {
                let f = ld(ar, 6);
                let s = imm(ar, if r.below(2) == 0 { encode_atom(r.below(6) as u32) } else { (r.below(3) << 4) | 15 });
                (C_EQ, f, s)
            }
            6 => {
                let f = ld(ar, 14);
                let k = imm(ar, 1 << 62);
                let a = ar.alu(AluOp::And, f, k);
                let z = imm(ar, 0);
                (C_EQ, a, z)
            }
            7 => {
                let f = ld(ar, 6);
                let k = imm(ar, 7);
                let a = ar.alu(AluOp::And, f, k);
                let z = imm(ar, 0);
                (C_EQ, a, z)
            }
            8 => {
                let u = if !focus.is_empty() && r.below(2) == 0 { r.pick(focus) } else { r.pick(terms) };
                let wu = ar.val(u as u32);
                if r.below(3) == 0 {
                    // `NoOvf` / `Ovf` of a term subtraction's compare.
                    let f = imm(ar, 15);
                    let b15 = ar.add(wu, f, true);
                    (r.pick(&[10u8, 11]), w, b15)
                } else {
                    (r.pick(&[C_EQ, C_NE, C_LT, C_GE, C_ULT]), w, wu)
                }
            }
            9 => {
                let u = if !focus.is_empty() && r.below(2) == 0 { r.pick(focus) } else { r.pick(terms) };
                let wu = ar.val(u as u32);
                let exact = r.below(2) as u32;
                let tc = ar.intern(Node::Opaque(OPQ_TERM_CMP + exact, w, wu));
                let z = imm(ar, 0);
                (r.pick(&[C_EQ, C_LT]), tc, z)
            }
            10 => {
                let (i, j) = (r.pick(ints), r.pick(ints));
                let (a, b) = (ar.val(i as u32), ar.val(j as u32));
                (r.pick(&[C_EQ, C_NE, C_LT, C_GE, 10, 11]), a, b)
            }
            11 => {
                // `NoOvf` / `Ovf` of an addition (the flags of `Add`), for the term rows.
                let (x, y) = if r.below(2) == 0 {
                    let u = r.pick(terms);
                    let wu = ar.val(u as u32);
                    let f = imm(ar, 15);
                    (w, ar.add(wu, f, true))
                } else {
                    let (i, j) = (r.pick(ints), r.pick(ints));
                    (ar.val(i as u32), ar.val(j as u32))
                };
                let sum = if r.below(2) == 0 { ar.intern(Node::Add(x, y)) } else { ar.intern(Node::Add(y, x)) };
                let code = r.pick(&[10u64, 11]);
                let k = imm(ar, code);
                let n = ar.intern(Node::Opaque(OPQ_FLAGS_COND, k, sum));
                let pol = ev(ar, m, n) != 0;
                return (n, pol);
            }
            _ => {
                let k = imm(ar, r.pick(&[wv, wv ^ 16, 15, TERM_NIL, encode_atom(1)]));
                (r.pick(&[C_EQ, C_NE, C_LT, C_UGE]), w, k)
            }
        };
        let n = ar.intern(Node::SetCC(c, x, y));
        let pol = ev(ar, m, n) != 0;
        (n, pol)
    }

    fn gen_cnd(r: &mut Rng, terms: &[usize], ints: &[usize], tuples: &[(usize, u64, u64)]) -> Cnd {
        let t = r.pick(terms);
        let u = r.pick(terms);
        match r.below(12) {
            0 | 1 => Cnd::Type(r.pick(&[0u16, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]), t),
            2 => match tuples.get(r.below(tuples.len() as u64 + 1) as usize) {
                Some(&(v, ar, at)) => Cnd::Itt(v, if r.below(3) == 0 { r.below(4) } else { ar }, if r.below(3) == 0 { r.below(6) } else { at }),
                None => Cnd::Itt(t, r.below(4), r.below(6)),
            },
            3 => match tuples.get(r.below(tuples.len() as u64 + 1) as usize) {
                Some(&(v, ar, _)) => Cnd::Arity(v, if r.below(2) == 0 { ar } else { r.below(4) }),
                None => Cnd::Itt(t, 1 + r.below(3), r.below(6)),
            },
            4..=6 => Cnd::Cmp(r.below(6) as u16, t, if r.below(4) == 0 { t } else { u }),
            7 => Cnd::EqI(r.pick(ints), r.pick(ints)),
            8 => Cnd::LtI(r.pick(ints), r.pick(ints)),
            9 => Cnd::FailUnbox(t),
            10 => Cnd::FailTerm(r.below(2) == 0, t, u),
            _ => Cnd::FailI64(r.below(2) == 0, r.pick(ints), r.pick(ints)),
        }
    }

    #[test]
    fn value_rows_sound_on_term_models() {
        let mut rng = Rng(0xD57E_2A11);
        let mut concluded = 0usize;
        let mut by_kind: TMap<u8, usize> = TMap::new();
        for case in 0..200_000 {
            let mut m = Model { words: Vec::new(), class: Vec::new(), heap: TMap::new() };
            let mut next_box = 0x10_0000u64;
            let nt = 2 + rng.below(4) as usize;
            for _ in 0..nt {
                gen_term(&mut rng, &mut m, &mut next_box);
            }
            let terms: Vec<usize> = (0..nt).collect();
            let mut ints = Vec::new();
            for _ in 0..2 {
                ints.push(m.words.len());
                let x = rng.pick(&[0u64, 1, u64::MAX, 1 << 63, (1 << 63) - 1, 7, 15]) ^ if rng.below(2) == 0 { 0 } else { rng.below(4) };
                m.words.push(x);
                m.class.push(0);
            }
            let mut tuples = Vec::new();
            for &t in &terms {
                let w = m.words[t];
                if m.boxed(w) && m.hdr(w) & HDR_SUBTAG_MASK == HDR_TUPLE {
                    let f0 = m.rd(w + 6);
                    tuples.push((t, m.hdr(w) >> HDR_ARITY_SHIFT, if f0 & 0x3F == TAG_ATOM { f0 >> 6 } else { 0 }));
                }
            }
            let mut ar = Arena::new();
            let mut cnds = Vec::new();
            for _ in 0..4 {
                cnds.push(gen_cnd(&mut rng, &terms, &ints, &tuples));
            }
            let gi = rng.below(4) as usize;
            let focus: Vec<usize> = match cnds[gi] {
                Cnd::Type(_, v) | Cnd::Itt(v, _, _) | Cnd::Arity(v, _) | Cnd::FailUnbox(v) => alloc::vec![v],
                Cnd::Cmp(_, a, b) | Cnd::FailTerm(_, a, b) => alloc::vec![a, b],
                _ => Vec::new(),
            };
            let mut lits = Lits::new();
            for _ in 0..rng.below(8) {
                let (n, p) = gen_lit(&mut rng, &mut ar, &m, &terms, &ints, &focus);
                lits.push(n, p);
            }
            let nodes: Vec<u32> = cnds.iter().map(|&c| node_of(&mut ar, c)).collect();
            let mut vals = Vec::new();
            for (i, &c) in cnds.iter().enumerate() {
                if rng.below(3) == 0 {
                    vals.push((nodes[i], truth(&m, c)));
                }
            }
            let goal = nodes[gi];
            let g = Gamma { epoch: 0, lits, vals, lit_kinds: Vec::new(), unborn: Vec::new(), goal };
            // Header / field loads the rows may be handed.
            let mut loads = alloc::vec![NONE];
            for &t in if focus.is_empty() { &terms } else { &focus } {
                let w = ar.val(t as u32);
                for off in [-2i64, 6, 14] {
                    let k = ar.imm(off as u64);
                    let a = ar.add(w, k, false);
                    loads.push(ar.intern(Node::Load(a, 0)));
                }
            }
            let mut steps = Vec::new();
            if rng.below(4) != 0 {
                steps.push(Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 });
            }
            if rng.below(3) == 0 {
                steps.push(Step { row: AX_SATURATE, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 });
            }
            for j in 0..1 + rng.below(2) {
                // Mostly a row that speaks about the goal's kind, on the goal, with its truth.
                let fitting: &[u16] = match cnds[gi] {
                    Cnd::Type(..) => &[AX_TYPE, AX_TYPE_INV],
                    Cnd::Itt(..) | Cnd::Arity(..) => &[AX_HDR, AX_HDR_INV],
                    Cnd::Cmp(..) => &[AX_WEQ, AX_IMM_NE, AX_TAG_NE, AX_IMM_ARITH, AX_SMALL_ORD, AX_TERMCMP],
                    _ => &[AX_PRIM],
                };
                let all = [AX_TYPE, AX_TYPE_INV, AX_HDR, AX_HDR_INV, AX_WEQ, AX_IMM_NE, AX_TAG_NE, AX_IMM_ARITH, AX_SMALL_ORD, AX_TERMCMP, AX_PRIM, AX_SATURATE, AX_LIT_TAG];
                let row = if rng.below(4) != 0 { rng.pick(fitting) } else { rng.pick(&all) };
                let a = if j == 0 && rng.below(3) != 0 {
                    if rng.below(2) == 0 { NONE } else { goal }
                } else {
                    nodes[rng.below(4) as usize]
                };
                let ci = if a == NONE { gi } else { nodes.iter().position(|&x| x == a).unwrap() };
                let k = if rng.below(5) < 3 { truth(&m, cnds[ci]) as u64 } else { rng.below(2) };
                let (b, c, d) = (rng.pick(&loads), rng.pick(&loads), rng.pick(&loads));
                steps.push(Step { row, a, b, c, d, k });
            }
            let mut work = 0u64;
            let what = format!("case {case}: words {:x?} lits {:?} cnds {cnds:?} steps {steps:?}", m.words, g.lits.v);
            // Every step is total on any certificate (`derive_refuses_missing_operands`): a
            // panic here is a failure.
            let st = derive_replay(&mut ar, &g, &steps, &mut work);
            assert!(!st.bottom, "{what}: ⊥ on a Γ that holds");
            if st.bad {
                continue;
            }
            for &(n, b) in &st.vals {
                let i = nodes.iter().position(|&x| x == n).expect("a condition node");
                assert_eq!(truth(&m, cnds[i]), b, "{what}: concluded {:?} = {b}", cnds[i]);
            }
            for &(n, d) in &st.doms {
                let v = ev(&ar, &m, n);
                assert!(v & d.z == 0 && v & d.o == d.o && d.slo <= v as i64 && v as i64 <= d.shi && d.ulo <= v && v <= d.uhi, "{what}: node {:?} = {v:#x} outside {d:?}", ar.get(n));
            }
            for &(n, k) in &st.ex {
                assert_ne!(ev(&ar, &m, n), k, "{what}: excluded {k:#x}");
            }
            for &(c, x, y) in &st.rel {
                assert!(holds(c, ev(&ar, &m, x), ev(&ar, &m, y)), "{what}: relation {c}");
            }
            for &(n, _) in &st.vals[g.vals.len()..] {
                concluded += 1;
                let i = nodes.iter().position(|&x| x == n).unwrap();
                let kind = match cnds[i] {
                    Cnd::Type(..) => 0u8,
                    Cnd::Itt(..) | Cnd::Arity(..) => 1,
                    Cnd::Cmp(..) => 2,
                    Cnd::EqI(..) | Cnd::LtI(..) => 3,
                    _ => 4,
                };
                *by_kind.entry(kind).or_insert(0) += 1;
            }
        }
        // Every kind of condition is concluded in some case (the test is not vacuous).
        for kind in 0..5u8 {
            assert!(by_kind.get(&kind).copied().unwrap_or(0) > 0, "kind {kind} never concluded: {by_kind:?}");
        }
        assert!(concluded > 3000, "{concluded} {by_kind:?}");
        let _ = cond_code(Cond::Eq);
    }

    /// Replays `row` alone, after `AX_SEED`, and after `AX_SEED` + `AX_SATURATE` (a prefix may
    /// refuse literals it does not read). Every conclusion and fact of every replay must hold in
    /// the model; returns whether all three refused, and the conclusions of one that did not.
    fn replay_prefixes(ar: &mut Arena, m: &Model, g: &Gamma, row: Step, truth_of_goal: bool, what: &str) -> (bool, Vec<(u32, bool)>) {
        let seed = Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 };
        let sat = Step { row: AX_SATURATE, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 };
        let mut all_bad = true;
        let mut vals = Vec::new();
        for steps in [alloc::vec![row], alloc::vec![seed, row], alloc::vec![seed, sat, row]] {
            let mut work = 0u64;
            let st = derive_replay(ar, g, &steps, &mut work);
            assert!(!st.bottom, "{what}: ⊥");
            for &(n, b) in &st.vals {
                assert!(n == g.goal && b == truth_of_goal, "{what}: concluded {b} after {} steps", steps.len());
            }
            for &(n, d) in &st.doms {
                let v = ev(ar, m, n);
                assert!(v & d.z == 0 && v & d.o == d.o && d.slo <= v as i64 && v as i64 <= d.shi && d.ulo <= v && v <= d.uhi, "{what}: node {:?} = {v:#x} outside {d:?}", ar.get(n));
            }
            if !st.bad && has_val(&st.vals, g.goal, row.k != 0) {
                all_bad = false;
                vals = st.vals.clone();
            }
        }
        (all_bad, vals)
    }

    /// The literals that pin a term leaf's facts for the type and header rows: its word (or
    /// only its primary / small / immediate-2 tag bits), its header subtag and whole header,
    /// field 0, the sub-binary flag and the size's low bits. Each is kept when `keep` says so;
    /// polarities are the model's.
    fn fact_lits(r: &mut Rng, ar: &mut Arena, m: &Model, t: usize, all: bool) -> Lits {
        let w = ar.val(t as u32);
        let wv = m.words[t];
        let mut lits = Lits::new();
        let push = |ar: &mut Arena, lits: &mut Lits, c: u8, x: u32, y: u32| {
            let n = ar.intern(Node::SetCC(c, x, y));
            let pol = ev(ar, m, n) != 0;
            lits.push(n, pol);
        };
        let ld = |ar: &mut Arena, off: i64| {
            let k = ar.imm(off as u64);
            let a = ar.add(w, k, false);
            ar.intern(Node::Load(a, 0))
        };
        if all || r.below(2) == 0 {
            let k = ar.imm(wv);
            push(ar, &mut lits, C_EQ, w, k);
        } else {
            for mask in [3u64, 15, 0x3F] {
                if r.below(3) != 0 {
                    let k = ar.imm(mask);
                    let a = ar.alu(AluOp::And, w, k);
                    let t = ar.imm(wv & mask);
                    push(ar, &mut lits, C_EQ, a, t);
                }
            }
        }
        if m.boxed(wv) {
            if all || r.below(2) == 0 {
                let h = ld(ar, -2);
                let k = ar.imm(HDR_SUBTAG_MASK);
                let a = ar.alu(AluOp::And, h, k);
                let s = ar.imm(m.hdr(wv) & HDR_SUBTAG_MASK);
                push(ar, &mut lits, C_EQ, a, s);
            }
            if all || r.below(2) == 0 {
                let h = ld(ar, -2);
                let s = ar.imm(m.hdr(wv));
                push(ar, &mut lits, C_EQ, h, s);
            }
            if all || r.below(2) == 0 {
                let f = ld(ar, 6);
                let s = ar.imm(m.rd(wv + 6));
                push(ar, &mut lits, C_EQ, f, s);
            }
            // The word between the header and field 0 (no row's operand): a row that reads the
            // wrong offset meets a fact on it and contradicts this literal.
            if all || r.below(2) == 0 {
                let f = ld(ar, 2);
                let s = ar.imm(m.rd(wv + 2));
                push(ar, &mut lits, C_EQ, f, s);
            }
            if all || r.below(2) == 0 {
                let f = ld(ar, 14);
                let s = ar.imm(m.rd(wv + 14));
                push(ar, &mut lits, C_EQ, f, s);
            }
            if all || r.below(2) == 0 {
                let f = ld(ar, 14);
                let k = ar.imm(1 << 62);
                let a = ar.alu(AluOp::And, f, k);
                let z = ar.imm(0);
                push(ar, &mut lits, C_EQ, a, z);
            }
            if all || r.below(2) == 0 {
                let f = ld(ar, 6);
                let k = ar.imm(7);
                let a = ar.alu(AluOp::And, f, k);
                let z = ar.imm(0);
                push(ar, &mut lits, C_EQ, a, z);
            }
        }
        lits
    }

    /// `AX_TYPE`, `AX_HDR` and their inverses on one leaf, for every type code and both claimed
    /// truths: a claim is concluded only when it holds in the model (and every fact the rows
    /// add holds there), and with all of the leaf's facts known the true claim is concluded.
    /// Exact where `value_rows_sound_on_term_models` is sparse: each case is about one leaf with
    /// its facts, rather than a random goal among random literals.
    #[test]
    fn type_and_header_rows_exact_on_known_terms() {
        let mut rng = Rng(0x7E57_B1A5_0D15);
        let mut concluded = [0usize; 2];
        let mut refused_false = 0usize;
        let mut inverted = 0usize;
        for case in 0..40_000 {
            let mut m = Model { words: Vec::new(), class: Vec::new(), heap: TMap::new() };
            let mut next_box = 0x10_0000u64;
            gen_term(&mut rng, &mut m, &mut next_box);
            let wv = m.words[0];
            let all = rng.below(2) == 0;
            let tuple = m.boxed(wv) && m.hdr(wv) & HDR_SUBTAG_MASK == HDR_TUPLE;
            let c = match rng.below(3) {
                0 if tuple => {
                    let f0 = m.rd(wv + 6);
                    let at = if f0 & 0x3F == TAG_ATOM && rng.below(3) != 0 { f0 >> 6 } else { rng.below(6) };
                    let arity = if rng.below(3) != 0 { m.hdr(wv) >> HDR_ARITY_SHIFT } else { rng.below(4) };
                    if rng.below(2) == 0 { Cnd::Itt(0, arity, at) } else { Cnd::Arity(0, arity) }
                }
                _ => Cnd::Type(rng.below(17) as u16, 0),
            };
            let t = truth(&m, c);
            for k in [t as u64, !t as u64] {
                let mut ar = Arena::new();
                let mut r2 = Rng(rng.next() | 1);
                let lits = fact_lits(&mut r2, &mut ar, &m, 0, all);
                let goal = node_of(&mut ar, c);
                let g = Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal };
                let row = if matches!(c, Cnd::Type(..)) { AX_TYPE } else { AX_HDR };
                let mut steps = alloc::vec![Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 }, Step { row: AX_SATURATE, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 }, Step { row, a: goal, b: NONE, c: NONE, d: NONE, k }];
                // The inverse row after a true type claim: the facts it adds must hold too.
                if row == AX_TYPE && t && k == 1 && !all {
                    steps.push(Step { row: AX_TYPE_INV, a: goal, b: NONE, c: NONE, d: NONE, k: 0 });
                }
                let mut work = 0u64;
                let what = format!("case {case}: word {wv:#x} hdr {:#x} {c:?} k={k} all={all}", if m.boxed(wv) { m.hdr(wv) } else { 0 });
                let st = derive_replay(&mut ar, &g, &steps, &mut work);
                assert!(!st.bottom, "{what}: ⊥");
                for &(n, b) in &st.vals {
                    assert!(n == goal && b == t, "{what}: concluded {b}");
                }
                for &(n, d) in &st.doms {
                    let v = ev(&ar, &m, n);
                    assert!(v & d.z == 0 && v & d.o == d.o && d.slo <= v as i64 && v as i64 <= d.shi && d.ulo <= v && v <= d.uhi, "{what}: node {:?} = {v:#x} outside {d:?}", ar.get(n));
                }
                if k != t as u64 {
                    assert!(st.bad, "{what}: a false claim not refused");
                    refused_false += 1;
                } else if all && matches!(c, Cnd::Type(..)) {
                    assert!(!st.bad && has_val(&st.vals, goal, t), "{what}: the true claim not concluded with every fact known");
                    concluded[t as usize] += 1;
                }
            }
            // A true fact given as a value fact: the inverse row (alone, after the seed, and
            // inside `AX_SATURATE`) adds only facts that hold, and never ⊥.
            if t {
                let mut ar = Arena::new();
                let mut r2 = Rng(rng.next() | 1);
                let lits = fact_lits(&mut r2, &mut ar, &m, 0, all);
                let goal = node_of(&mut ar, c);
                let g = Gamma { epoch: 0, lits, vals: alloc::vec![(goal, true)], lit_kinds: Vec::new(), unborn: Vec::new(), goal };
                let inv = if matches!(c, Cnd::Type(..)) { AX_TYPE_INV } else { AX_HDR_INV };
                let seed = Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 };
                let sat = Step { row: AX_SATURATE, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 };
                let row = Step { row: inv, a: goal, b: NONE, c: NONE, d: NONE, k: 0 };
                for steps in [alloc::vec![row], alloc::vec![seed, row], alloc::vec![seed, sat]] {
                    let mut work = 0u64;
                    let what = format!("case {case}: word {wv:#x} {c:?} inverse all={all} steps {}", steps.len());
                    let st = derive_replay(&mut ar, &g, &steps, &mut work);
                    assert!(!st.bottom, "{what}: ⊥");
                    for &(n, d) in &st.doms {
                        let v = ev(&ar, &m, n);
                        assert!(v & d.z == 0 && v & d.o == d.o && d.slo <= v as i64 && v as i64 <= d.shi && d.ulo <= v && v <= d.uhi, "{what}: node {:?} = {v:#x} outside {d:?}", ar.get(n));
                    }
                    if !st.bad {
                        inverted += 1;
                    }
                }
            }
        }
        assert!(concluded[0] > 1000 && concluded[1] > 1000 && refused_false > 30_000, "{concluded:?} {refused_false}");
        assert!(inverted > 2000, "{inverted}");
    }

    /// `AX_PRIM` on the Bool primitives and the `Fails` forms, over leaves whose words are
    /// known (all, or some) with the overflow literals of the operation: a claim is concluded
    /// only when it holds; with everything known every true claim the row can make (all but a
    /// failure, which is fail-closed) is concluded.
    #[test]
    fn prim_row_exact_on_known_words() {
        let mut rng = Rng(0x0009_E10F_5EED);
        let mut concluded = 0usize;
        let mut refused_false = 0usize;
        let no = cond_code(Cond::NoOvf);
        let ov = cond_code(Cond::Ovf);
        for case in 0..40_000 {
            let mut m = Model { words: Vec::new(), class: Vec::new(), heap: TMap::new() };
            let mut next_box = 0x10_0000u64;
            gen_term(&mut rng, &mut m, &mut next_box);
            gen_term(&mut rng, &mut m, &mut next_box);
            for _ in 0..2 {
                let x = rng.pick(&[0u64, 1, u64::MAX, 1 << 63, (1 << 63) - 1, 7, 15, 0x7FFF_FFFF_FFFF_FFFF ^ 15, (1 << 63) | 15]) ^ if rng.below(2) == 0 { 0 } else { rng.below(4) << 4 };
                m.words.push(x);
                m.class.push(0);
            }
            // Leaves 0 / 1 are terms (sometimes a small sum near the overflow edge), 2 / 3 machine integers.
            if rng.below(2) == 0 {
                m.words[0] = rng.pick(&[((1u64 << 63) - 16) | 15, (1u64 << 63) | 15, 15, 31, (u64::MAX << 4) | 15]);
                m.words[1] = rng.pick(&[31u64, 15, (u64::MAX << 4) | 15, ((1u64 << 63) - 16) | 15]);
            }
            let (a, b) = if rng.below(4) == 0 { (rng.below(2) as usize, rng.below(2) as usize) } else { (0, 1) };
            let (i, j) = (2 + rng.below(2) as usize, 2 + rng.below(2) as usize);
            let c = match rng.below(5) {
                0 => Cnd::FailUnbox(a),
                1 => Cnd::FailTerm(rng.below(2) == 0, a, b),
                2 => Cnd::FailI64(rng.below(2) == 0, i, j),
                3 => Cnd::EqI(i, j),
                _ => Cnd::LtI(i, j),
            };
            let t = truth(&m, c);
            let all = rng.below(2) == 0;
            for k in [t as u64, !t as u64] {
                let mut ar = Arena::new();
                let mut r2 = Rng(rng.next() | 1);
                let mut lits = Lits::new();
                let push = |ar: &mut Arena, lits: &mut Lits, n: u32| {
                    let pol = ev(ar, &m, n) != 0;
                    lits.push(n, pol);
                };
                // A word pinned by an equality literal expands to the constant, and the
                // overflow literals speak about the leaves: the `Fails` forms get the tag
                // literals of their term operands instead.
                let fails = matches!(c, Cnd::FailUnbox(..) | Cnd::FailTerm(..) | Cnd::FailI64(..));
                for leaf in 0..4 {
                    if fails {
                        if leaf < 2 && (all || r2.below(2) == 0) {
                            let w = ar.val(leaf as u32);
                            let f = ar.imm(15);
                            let t15 = ar.alu(AluOp::And, w, f);
                            let n = ar.intern(Node::SetCC(C_EQ, t15, f));
                            push(&mut ar, &mut lits, n);
                        }
                    } else if all || r2.below(2) == 0 {
                        let w = ar.val(leaf as u32);
                        let kk = ar.imm(m.words[leaf]);
                        let n = ar.intern(Node::SetCC(C_EQ, w, kk));
                        push(&mut ar, &mut lits, n);
                    } else if r2.below(2) == 0 && leaf < 2 {
                        let w = ar.val(leaf as u32);
                        let f = ar.imm(15);
                        let t15 = ar.alu(AluOp::And, w, f);
                        let n = ar.intern(Node::SetCC(C_EQ, t15, f));
                        push(&mut ar, &mut lits, n);
                    }
                }
                let (x, y, sub) = match c {
                    Cnd::FailTerm(sub, a, b) => {
                        let (wa, wb) = (ar.val(a as u32), ar.val(b as u32));
                        let f = ar.imm(15);
                        (wa, ar.add(wb, f, true), sub)
                    }
                    Cnd::FailI64(sub, i, j) => (ar.val(i as u32), ar.val(j as u32), sub),
                    _ => (NONE, NONE, false),
                };
                if x != NONE && (all || r2.below(2) == 0) {
                    let code = if r2.below(2) == 0 { no } else { ov };
                    let n = if sub {
                        ar.intern(Node::SetCC(code, x, y))
                    } else {
                        let sum = if r2.below(2) == 0 { ar.intern(Node::Add(x, y)) } else { ar.intern(Node::Add(y, x)) };
                        let kc = ar.imm(code as u64);
                        ar.intern(Node::Opaque(OPQ_FLAGS_COND, kc, sum))
                    };
                    push(&mut ar, &mut lits, n);
                    // The other operation's overflow literal is no evidence for this one.
                    let n2 = if sub {
                        let sum = ar.intern(Node::Add(x, y));
                        let kc = ar.imm(code as u64);
                        ar.intern(Node::Opaque(OPQ_FLAGS_COND, kc, sum))
                    } else {
                        ar.intern(Node::SetCC(code, x, y))
                    };
                    if r2.below(2) == 0 {
                        push(&mut ar, &mut lits, n2);
                    }
                }
                let goal = node_of(&mut ar, c);
                let g = Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal };
                let what = format!("case {case}: words {:x?} {c:?} k={k} all={all} lits {:?}", m.words, g.lits.v);
                let (bad, _) = replay_prefixes(&mut ar, &m, &g, Step { row: AX_PRIM, a: goal, b: NONE, c: NONE, d: NONE, k }, t, &what);
                if k != t as u64 {
                    assert!(bad, "{what}: a false claim not refused");
                    refused_false += 1;
                } else if all && !(fails && t) {
                    assert!(!bad, "{what}: the true claim not concluded with every fact known");
                    concluded += 1;
                }
            }
        }
        assert!(concluded > 5000 && refused_false > 30_000, "{concluded} {refused_false}");
    }

    /// The six term-compare rows on two leaves whose words (and resolved runtime compares)
    /// are known, all or some: a claim is concluded only when it holds; with everything known
    /// each row concludes exactly the true claims its side conditions cover.
    #[test]
    fn compare_rows_exact_on_known_terms() {
        let mut rng = Rng(0xC04B_A2E5);
        let rows = [AX_WEQ, AX_IMM_NE, AX_TAG_NE, AX_IMM_ARITH, AX_SMALL_ORD, AX_TERMCMP];
        let mut concluded = [0usize; 6];
        let mut refused_false = 0usize;
        for case in 0..60_000 {
            let mut m = Model { words: Vec::new(), class: Vec::new(), heap: TMap::new() };
            let mut next_box = 0x10_0000u64;
            gen_term(&mut rng, &mut m, &mut next_box);
            gen_term(&mut rng, &mut m, &mut next_box);
            let (a, b) = if rng.below(5) == 0 { (0, 0) } else { (0, 1) };
            let cc = rng.below(6) as u16;
            let c = Cnd::Cmp(cc, a, b);
            let t = truth(&m, c);
            let ri = rng.below(6) as usize;
            let row = rows[ri];
            let all = rng.below(2) == 0;
            let (wa, wb) = (m.words[a], m.words[b]);
            for k in [t as u64, !t as u64] {
                let mut ar = Arena::new();
                let mut r2 = Rng(rng.next() | 1);
                let mut lits = Lits::new();
                let push = |ar: &mut Arena, lits: &mut Lits, n: u32| {
                    let pol = ev(ar, &m, n) != 0;
                    lits.push(n, pol);
                };
                // The resolved compare speaks about the leaves; a word pinned by an equality
                // literal expands to the constant: `AX_TERMCMP` gets only the compares.
                for leaf in [a, b] {
                    if row != AX_TERMCMP && (all || r2.below(2) == 0) {
                        let w = ar.val(leaf as u32);
                        let kk = ar.imm(m.words[leaf]);
                        let n = ar.intern(Node::SetCC(C_EQ, w, kk));
                        push(&mut ar, &mut lits, n);
                    }
                }
                // With everything known, only the compare of the condition's exactness:
                // `find_term_cmp` takes the first compare of the two words, whichever its
                // exactness, and the row then refuses a mismatch (a certificate names `s.b`).
                let want = (cc <= 1) as u32;
                for exact in 0..2u32 {
                    if if all { exact == want } else { r2.below(2) == 0 } {
                        let (xa, xb) = (ar.val(a as u32), ar.val(b as u32));
                        let tc = ar.intern(Node::Opaque(OPQ_TERM_CMP + exact, xa, xb));
                        let kv = ar.imm(term_cmp(&m, a, b) as u64);
                        let n = ar.intern(Node::SetCC(C_EQ, tc, kv));
                        push(&mut ar, &mut lits, n);
                    }
                }
                let goal = node_of(&mut ar, c);
                let g = Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal };
                let what = format!("case {case}: words {wa:#x} {wb:#x} {c:?} row {row} k={k} all={all}");
                let (bad, _) = replay_prefixes(&mut ar, &m, &g, Step { row, a: goal, b: NONE, c: NONE, d: NONE, k }, t, &what);
                if k != t as u64 {
                    assert!(bad, "{what}: a false claim not refused");
                    refused_false += 1;
                    continue;
                }
                if !all {
                    continue;
                }
                let equal = (cc == 0 || cc == 2) == t;
                let imm = |w: u64| w & 3 == 3;
                let expect = match row {
                    AX_WEQ => cc <= 3 && equal && wa == wb,
                    AX_IMM_NE => cc <= 1 && !equal && wa != wb && (imm(wa) || imm(wb)),
                    AX_TAG_NE => cc <= 1 && !equal && wa & 3 != wb & 3,
                    AX_IMM_ARITH => (cc == 2 || cc == 3) && !equal && wa != wb && imm(wa) && imm(wb),
                    AX_SMALL_ORD => (cc == 4 || cc == 5) && small(wa) && small(wb),
                    _ => true,
                };
                assert_eq!(!bad, expect, "{what}: concluded vs the row's coverage");
                if expect {
                    concluded[ri] += 1;
                }
            }
        }
        assert!(concluded.iter().all(|&n| n > 100) && refused_false > 40_000, "{concluded:?} {refused_false}");
    }

    /// `AX_TERMCMP` with a named compare (`s.b`) uses it only when it is the compare of exactly
    /// these two words, of the claim's exactness, in `Γ.epoch`: a compare of another pair, of the
    /// other exactness (`1 == 1.0` but not `=:=`), or of another epoch decides nothing.
    #[test]
    fn termcmp_uses_only_the_named_compare_of_its_words() {
        use crate::certcheck_mach::TERM_CMP_WRITES;
        // (exactness, left leaf, right leaf, epoch) of the named compare; it says "less" (-1)
        // or "equal" (0); the claim is about leaves 0 and 1 in epoch 0.
        let decoys: [(u32, u32, u32, u32, i64, u16, u64); 4] = [
            (0, 0, 2, 0, -1, 4, 1), // `<` from a compare of leaves 0 and 2
            (0, 2, 1, 0, -1, 4, 1), // `<` from a compare of leaves 2 and 1
            (0, 0, 1, 1, -1, 4, 1), // `<` from a compare of another epoch
            (0, 0, 1, 0, 0, 0, 1),  // `=:=` from an arithmetic `==`
        ];
        for (i, &(ex, l, r, e, val, cc, k)) in decoys.iter().enumerate() {
            let mut ar = Arena::new();
            let (x, y) = (ar.val(0), ar.val(1));
            let (xl, xr) = (ar.val(l), ar.val(r));
            let tc = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * (e * TERM_CMP_WRITES) + ex, xl, xr));
            let kv = ar.imm(val as u64);
            let lit = ar.intern(Node::SetCC(C_EQ, tc, kv));
            let mut lits = Lits::new();
            lits.push(lit, true);
            let claim = ar.intern(Node::Op(OP_CMP + cc, x, y));
            let g = Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal: claim };
            let seed = Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 };
            let row = Step { row: AX_TERMCMP, a: claim, b: tc, c: NONE, d: NONE, k };
            for steps in [alloc::vec![row], alloc::vec![seed, row]] {
                let mut work = 0u64;
                let st = derive_replay(&mut ar, &g, &steps, &mut work);
                assert!(st.bad && !has_val(&st.vals, claim, k != 0), "decoy {i}: concluded from another compare");
            }
        }
        // The named compare of the right pair, exactness and epoch decides (the test is not vacuous).
        let mut ar = Arena::new();
        let (x, y) = (ar.val(0), ar.val(1));
        // `<` is an arithmetic order: the compare of exactness 0.
        let tc = ar.intern(Node::Opaque(OPQ_TERM_CMP, x, y));
        let kv = ar.imm((-1i64) as u64);
        let lit = ar.intern(Node::SetCC(C_EQ, tc, kv));
        let mut lits = Lits::new();
        lits.push(lit, true);
        let claim = ar.intern(Node::Op(OP_CMP + 4, x, y));
        let g = Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal: claim };
        let mut work = 0u64;
        let st = derive_replay(&mut ar, &g, &[Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 }, Step { row: AX_TERMCMP, a: claim, b: tc, c: NONE, d: NONE, k: 1 }], &mut work);
        assert!(!st.bad && has_val(&st.vals, claim, true));
    }

    /// `AX_HDR_INV` reads a header only from a true `IS_TAGGED_TUPLE` / `TEST_ARITY` fact: the
    /// same shape with any other op (an integer parameter, a header literal to meet) is refused
    /// and adds no fact.
    #[test]
    fn header_inverse_only_for_header_tests() {
        let ops = [OP_CMP, OP_CMP + 2, OP_CMP + 4, OP_EQ_I64, OP_LT_I64, OP_TYPE_TEST + 12, OP_UNBOX_I64, OP_ADD_I64, crate::ssa_sym::ssa::OP_BS_TEST_UNIT];
        for op in ops {
            let mut ar = Arena::new();
            let v = ar.val(0);
            let p = ar.intern(Node::Int(2));
            let a = ar.intern(Node::Op(op, v, p));
            let k = ar.imm((-2i64) as u64);
            let ha = ar.add(v, k, false);
            let h = ar.intern(Node::Load(ha, 0));
            let hk = ar.imm(make_header(HDR_MAP, 3));
            let lit = ar.intern(Node::SetCC(C_NE, h, hk));
            let mut lits = Lits::new();
            lits.push(lit, true);
            let g = Gamma { epoch: 0, lits, vals: alloc::vec![(a, true)], lit_kinds: Vec::new(), unborn: Vec::new(), goal: a };
            let mut work = 0u64;
            let st = derive_replay(&mut ar, &g, &[Step { row: AX_HDR_INV, a, b: h, c: NONE, d: NONE, k: 0 }], &mut work);
            assert!(st.bad, "op {op}");
            assert!(!st.doms.iter().any(|&(n, _)| n == h), "op {op}: a header fact");
            // Nor does `AX_HDR` decide another op from the header (`BS_TEST_UNIT(v, 2)` with a
            // header that would say `TEST_ARITY(v, 2)`).
            let mut ar = Arena::new();
            let v = ar.val(0);
            let p = ar.intern(Node::Int(2));
            let a = ar.intern(Node::Op(op, v, p));
            let k = ar.imm((-2i64) as u64);
            let ha = ar.add(v, k, false);
            let h = ar.intern(Node::Load(ha, 0));
            let hk = ar.imm(make_header(HDR_TUPLE, 2));
            let lit = ar.intern(Node::SetCC(C_EQ, h, hk));
            let mut lits = Lits::new();
            lits.push(lit, true);
            let g = Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal: a };
            let mut work = 0u64;
            let seed = Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 };
            let st = derive_replay(&mut ar, &g, &[seed, Step { row: AX_HDR, a, b: h, c: NONE, d: NONE, k: 1 }], &mut work);
            assert!(st.bad && !has_val(&st.vals, a, true), "op {op}: decided from the header");
        }
        // The same header literal does decide `TEST_ARITY(v, 2)` (the test is not vacuous).
        let mut ar = Arena::new();
        let v = ar.val(0);
        let p = ar.intern(Node::Int(2));
        let a = ar.intern(Node::Op(OP_TEST_ARITY, v, p));
        let k = ar.imm((-2i64) as u64);
        let ha = ar.add(v, k, false);
        let h = ar.intern(Node::Load(ha, 0));
        let hk = ar.imm(make_header(HDR_TUPLE, 2));
        let lit = ar.intern(Node::SetCC(C_EQ, h, hk));
        let mut lits = Lits::new();
        lits.push(lit, true);
        let g = Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn: Vec::new(), goal: a };
        let mut work = 0u64;
        let seed = Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 };
        let st = derive_replay(&mut ar, &g, &[seed, Step { row: AX_HDR, a, b: h, c: NONE, d: NONE, k: 1 }], &mut work);
        assert!(!st.bad && has_val(&st.vals, a, true));
    }

}

/// `Γ.unborn` and literal-pool tags (mutation-test coverage, RC 2026-12-16).
#[cfg(test)]
mod unborn_tests {
    use super::*;
    use crate::mach::Cond;
    use crate::ssa_sym::sym::cond_code;

    /// A value read by a row (directly, or through value operations) that is unborn in
    /// `Γ.epoch` has no word there: the row is refused; the same derivation with the leaf born
    /// concludes.
    #[test]
    fn unborn_values_have_no_word() {
        let mut ar = Arena::new();
        let (x, y, z) = (ar.val(0), ar.val(1), ar.val(2));
        // `x` is an atom: the 6-bit tag literal.
        let m = ar.imm(0x3F);
        let t = ar.intern(Node::And(x, m));
        let atom = ar.imm(crate::abi::TAG_ATOM);
        let lit = ar.intern(Node::SetCC(cond_code(Cond::Eq), t, atom));
        let is_atom = ar.intern(Node::Op(OP_TYPE_TEST + 3, x, NONE));
        let mk = |unborn: Vec<u32>, goal: u32| {
            let mut lits = Lits::new();
            lits.push(lit, true);
            Gamma { epoch: 0, lits, vals: Vec::new(), lit_kinds: Vec::new(), unborn, goal }
        };
        let steps = [Step { row: AX_SEED, a: NONE, b: NONE, c: NONE, d: NONE, k: 0 }, Step { row: AX_W_BWD, a: t, b: NONE, c: NONE, d: NONE, k: 0 }, Step { row: AX_TYPE, a: NONE, b: NONE, c: NONE, d: NONE, k: 1 }];
        let mut w = 0u64;
        let born = derive_replay(&mut ar, &mk(Vec::new(), is_atom), &steps, &mut w);
        assert!(concludes(&born, is_atom, true));
        for unborn in [alloc::vec![x], alloc::vec![y, x], alloc::vec![z, y, x]] {
            let st = derive_replay(&mut ar, &mk(unborn.clone(), is_atom), &steps, &mut w);
            assert!(!concludes(&st, is_atom, true), "{unborn:?}");
        }
        let other = derive_replay(&mut ar, &mk(alloc::vec![y, z], is_atom), &steps, &mut w);
        assert!(concludes(&other, is_atom, true));
        // Through value operations (both operands, `Op` and `Fails`).
        for (n, leaf) in [(ar.intern(Node::Op(OP_ADD_I64, x, y)), y), (ar.intern(Node::Op(OP_ADD_I64, y, x)), y), (ar.intern(Node::Fails(OP_ADD_I64, y, x)), y), (ar.intern(Node::Fails(OP_ADD_I64, x, y)), y), (ar.intern(Node::Op(OP_SUB_I64, x, x)), x)] {
            let g = mk(alloc::vec![leaf], is_atom);
            assert!(unborn_leaf(&ar, &g, n), "{:?}", ar.get(n));
            let g2 = mk(alloc::vec![z], is_atom);
            assert!(!unborn_leaf(&ar, &g2, n), "{:?}", ar.get(n));
            assert_eq!(word(&mut ar, &g, n, &mut w), NONE);
        }
        assert!(listed(&[3, 4, 5], 5) && listed(&[5], 5) && !listed(&[3, 4], 5) && !listed(&[], 5));
    }

    /// `AX_LIT_TAG`: a literal-pool word has the primary tag `Γ.lit_kinds` gives it, list (1) or
    /// boxed (2) only; any other kind, an unlisted literal or a non-literal word is refused.
    #[test]
    fn literal_tags() {
        let mut ar = Arena::new();
        let l3 = ar.intern(Node::Literal(3));
        let l4 = ar.intern(Node::Literal(4));
        let v = ar.val(0);
        let g = Gamma { epoch: 0, lits: Lits::new(), vals: Vec::new(), lit_kinds: alloc::vec![(3, 2), (4, 1), (5, 3), (4, 1)], unborn: Vec::new(), goal: NONE };
        let mut w = 0u64;
        let one = |ar: &mut Arena, a: u32, w: &mut u64| derive_replay(ar, &g, &[Step { row: AX_LIT_TAG, a, b: NONE, c: NONE, d: NONE, k: 0 }], w);
        let st = one(&mut ar, l3, &mut w);
        assert!(!st.bad);
        let d = dom_of(&ar, &st, l3);
        assert_eq!((d.o & 3, d.z & 3), (2, 1));
        let st = one(&mut ar, l4, &mut w);
        let d = dom_of(&ar, &st, l4);
        assert_eq!((d.o & 3, d.z & 3), (1, 2));
        assert_eq!(d.o & !3, 0);
        assert_eq!(d.z & !3, 0);
        let l5 = ar.intern(Node::Literal(5));
        let l6 = ar.intern(Node::Literal(6));
        assert!(one(&mut ar, l5, &mut w).bad);
        assert!(one(&mut ar, l6, &mut w).bad);
        assert!(one(&mut ar, v, &mut w).bad);
    }
}
