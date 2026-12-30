//! Value-range / shape facts: lattice, transfer functions (shared with the untrusted
//! oracle, which only *solves* for a fixpoint) and the O(N) inductive certificate checker.
//!
//! Soundness argument (to be mechanised in Phase 2): let `E_f` be the executable blocks
//! of `f` computed from the claimed facts (side exits always feasible, `Branch` edges
//! pruned only when the claimed facts decide them). If, for every function,
//!  * exported functions claim `Any` for every parameter,
//!  * every def in `E_f` claims a fact `⊒` the transfer of its operands' claimed facts,
//!  * every edge out of `E_f` passes args whose (edge-refined) facts are `⊑` the target
//!    parameter claims, every call/tail-call passes args `⊑` the callee's parameter
//!    claims, and every return/tail-call result is `⊑` the claimed return facts,
//!
//! then by induction on the length of any execution every value computed at runtime
//! satisfies its claimed fact and only blocks in `E_f` ever execute.
//!
//! What the optimizer asks of a value fits in a `ValFact`. The proof that a program is memory safe
//! (`safe`), which one with Islands needs, asks for more: `types` are the types that say it, of
//! which a `ValFact` is a view, and `fine` is `transfer` and `refine_arm` with what these say
//! beyond a `ValFact` added.

pub mod bifs;
pub mod fine;
pub mod safe;
pub mod types;

use super::cfg::{self, DefSite};
use super::ir;
use super::util::{BitSet, Stack};
use crate::abi::{ATOM_FALSE, ATOM_TRUE};
use crate::ssa::{
    BlockId, CmpOp, InlineBif, LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, SwitchKey, SwitchKind, TypeTest, ValId, ValType,
};
use crate::witness::{FuncFactsWitness, ValFact};
use alloc::vec::Vec;

pub const FIX_MIN: i64 = -(1i64 << 59);
pub const FIX_MAX: i64 = (1i64 << 59) - 1;

pub const FIX_RANGE: ValFact = ValFact::SmallInt {
    lo: FIX_MIN,
    hi: FIX_MAX,
};

pub fn well_formed(a: ValFact) -> bool {
    match a {
        ValFact::SmallInt { lo, hi } => lo <= hi && lo >= FIX_MIN && hi <= FIX_MAX,
        _ => true,
    }
}

fn is_bool_atom(id: u32) -> bool {
    id == ATOM_TRUE || id == ATOM_FALSE
}

/// Partial order of the lattice (`Any` is top).
pub fn leq(a: ValFact, b: ValFact) -> bool {
    match (a, b) {
        (_, ValFact::Any) => true,
        (ValFact::SmallInt { lo: l1, hi: h1 }, ValFact::SmallInt { lo: l2, hi: h2 }) => {
            l2 <= l1 && h1 <= h2
        }
        (ValFact::Atom { id: x }, ValFact::Atom { id: y }) => x == y,
        (ValFact::Atom { id }, ValFact::Boolean) => is_bool_atom(id),
        (ValFact::Boolean, ValFact::Boolean) => true,
        (ValFact::Nil, ValFact::Nil) => true,
        (ValFact::Float, ValFact::Float) => true,
        (ValFact::Tuple { arity: x }, ValFact::Tuple { arity: y }) => x == y,
        _ => false,
    }
}

/// Least upper bound.
pub fn join(a: ValFact, b: ValFact) -> ValFact {
    if leq(a, b) {
        b
    } else if leq(b, a) {
        a
    } else {
        match (a, b) {
            (ValFact::SmallInt { lo: l1, hi: h1 }, ValFact::SmallInt { lo: l2, hi: h2 }) => {
                ValFact::SmallInt {
                    lo: if l1 < l2 { l1 } else { l2 },
                    hi: if h1 > h2 { h1 } else { h2 },
                }
            }
            (ValFact::Atom { id: x }, ValFact::Atom { id: y }) => {
                if is_bool_atom(x) && is_bool_atom(y) {
                    ValFact::Boolean
                } else {
                    ValFact::Any
                }
            }
            _ => ValFact::Any,
        }
    }
}

/// Widening used by the oracle on loop-carried values: unstable interval bounds jump to
/// the next threshold (sorted ascending, should contain `FIX_MIN`/`FIX_MAX`).
pub fn widen(old: ValFact, new: ValFact, thresholds: &[i64]) -> ValFact {
    let j = join(old, new);
    match (old, j) {
        (ValFact::SmallInt { lo: ol, hi: oh }, ValFact::SmallInt { lo: nl, hi: nh }) => {
            let lo = if nl < ol {
                threshold_below(nl, thresholds)
            } else {
                nl
            };
            let hi = if nh > oh {
                threshold_above(nh, thresholds)
            } else {
                nh
            };
            ValFact::SmallInt { lo, hi }
        }
        _ => j,
    }
}

fn threshold_below(x: i64, t: &[i64]) -> i64 {
    let mut best = FIX_MIN;
    let mut k = 0;
    while k < t.len() {
        if t[k] <= x && t[k] > best {
            best = t[k];
        }
        k += 1;
    }
    best
}

fn threshold_above(x: i64, t: &[i64]) -> i64 {
    let mut best = FIX_MAX;
    let mut k = 0;
    while k < t.len() {
        if t[k] >= x && t[k] < best {
            best = t[k];
        }
        k += 1;
    }
    best
}

pub fn int_range(a: ValFact) -> Option<(i64, i64)> {
    match a {
        ValFact::SmallInt { lo, hi } => Some((lo, hi)),
        _ => None,
    }
}

pub fn singleton_int(a: ValFact) -> Option<i64> {
    match a {
        ValFact::SmallInt { lo, hi } => {
            if lo == hi {
                Some(lo)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `[lo, hi]` if it fits the fixnum range.
fn small(lo: i64, hi: i64) -> Option<ValFact> {
    if lo >= FIX_MIN && hi <= FIX_MAX && lo <= hi {
        Some(ValFact::SmallInt { lo, hi })
    } else {
        None
    }
}

/// Exact interval of `op` over two integer intervals (`None` on i64 overflow).
/// `op`: 0 = add, 1 = sub, 2 = mul.
pub fn arith_interval(op: u8, a: (i64, i64), b: (i64, i64)) -> Option<(i64, i64)> {
    if op == 0 {
        match (a.0.checked_add(b.0), a.1.checked_add(b.1)) {
            (Some(lo), Some(hi)) => Some((lo, hi)),
            _ => None,
        }
    } else if op == 1 {
        match (a.0.checked_sub(b.1), a.1.checked_sub(b.0)) {
            (Some(lo), Some(hi)) => Some((lo, hi)),
            _ => None,
        }
    } else {
        match (
            a.0.checked_mul(b.0),
            a.0.checked_mul(b.1),
            a.1.checked_mul(b.0),
            a.1.checked_mul(b.1),
        ) {
            (Some(p0), Some(p1), Some(p2), Some(p3)) => {
                let mut lo = p0;
                let mut hi = p0;
                let ps = [p1, p2, p3];
                let mut k = 0;
                while k < 3 {
                    if ps[k] < lo {
                        lo = ps[k];
                    }
                    if ps[k] > hi {
                        hi = ps[k];
                    }
                    k += 1;
                }
                Some((lo, hi))
            }
            _ => None,
        }
    }
}

/// Does the arithmetic instruction provably stay inside the fixnum range (so that its
/// overflow side exit is dead and a `Term` op never needs the generic slow path)?
pub fn arith_proven_small(op: u8, l: ValFact, r: ValFact) -> Option<ValFact> {
    match (int_range(l), int_range(r)) {
        (Some(a), Some(b)) => match arith_interval(op, a, b) {
            Some((lo, hi)) => small(lo, hi),
            None => None,
        },
        _ => None,
    }
}

fn arith_fact(op: u8, l: ValFact, r: ValFact, checked_term: bool) -> ValFact {
    match arith_proven_small(op, l, r) {
        Some(f) => f,
        None => {
            if checked_term {
                // Fall-through of a checked `Term` op implies a fixnum result.
                match (int_range(l), int_range(r)) {
                    (Some(a), Some(b)) => match arith_interval(op, a, b) {
                        Some((lo, hi)) => {
                            let clo = if lo < FIX_MIN { FIX_MIN } else { lo };
                            let chi = if hi > FIX_MAX { FIX_MAX } else { hi };
                            match small(clo, chi) {
                                Some(f) => f,
                                None => FIX_RANGE,
                            }
                        }
                        None => FIX_RANGE,
                    },
                    _ => FIX_RANGE,
                }
            } else {
                ValFact::Any
            }
        }
    }
}

fn div_fact(l: ValFact, r: ValFact) -> ValFact {
    match (int_range(l), int_range(r)) {
        (Some((a, b)), Some((c, d))) => {
            if a >= 0 && c >= 1 {
                match small(a / d, b / c) {
                    Some(f) => f,
                    None => ValFact::Any,
                }
            } else {
                let ma = if a < 0 { 0u64.wrapping_sub(a as u64) } else { a as u64 };
                let mb = if b < 0 { 0u64.wrapping_sub(b as u64) } else { b as u64 };
                let m = if ma > mb { ma } else { mb };
                if m <= FIX_MAX as u64 {
                    ValFact::SmallInt {
                        lo: -(m as i64),
                        hi: m as i64,
                    }
                } else {
                    ValFact::Any
                }
            }
        }
        _ => ValFact::Any,
    }
}

fn rem_fact(l: ValFact, r: ValFact) -> ValFact {
    match (int_range(l), int_range(r)) {
        (Some((a, b)), Some((c, d))) => {
            if c >= 1 {
                let lo = if a >= 0 {
                    0
                } else if a > 1 - d {
                    a
                } else {
                    1 - d
                };
                let hi = if b <= 0 {
                    0
                } else if b < d - 1 {
                    b
                } else {
                    d - 1
                };
                match small(lo, hi) {
                    Some(f) => f,
                    None => ValFact::Any,
                }
            } else {
                ValFact::Any
            }
        }
        (None, Some((c, d))) if c >= 1 => match small(1 - d, d - 1) {
            Some(f) => f,
            None => ValFact::Any,
        },
        _ => ValFact::Any,
    }
}

fn bool_fact(v: u8) -> ValFact {
    if v == 1 {
        ValFact::Atom { id: ATOM_TRUE }
    } else if v == 0 {
        ValFact::Atom { id: ATOM_FALSE }
    } else {
        ValFact::Boolean
    }
}

fn mask_above(hi: i64) -> i64 {
    let mut m: i64 = 0;
    while m < hi {
        m = (m << 1) | 1;
    }
    m
}

/// Sound interval for two's-complement bitwise ops (`0 = band`, `1 = bor`, `2 = bxor`)
/// on the fall-through path (where both operands are integers).
pub fn bit_binary_fact(op: u8, l: ValFact, r: ValFact) -> ValFact {
    match (int_range(l), int_range(r)) {
        (Some((a, b)), Some((c, d))) => {
            if a == b && c == d {
                let v = if op == 0 {
                    a & c
                } else if op == 1 {
                    a | c
                } else {
                    a ^ c
                };
                ValFact::SmallInt { lo: v, hi: v }
            } else if op == 0 {
                if a >= 0 && c >= 0 {
                    let hi = if b < d { b } else { d };
                    ValFact::SmallInt { lo: 0, hi }
                } else if a >= 0 {
                    ValFact::SmallInt { lo: 0, hi: b }
                } else if c >= 0 {
                    ValFact::SmallInt { lo: 0, hi: d }
                } else {
                    FIX_RANGE
                }
            } else if a >= 0 && c >= 0 {
                let max_hi = if b > d { b } else { d };
                let hi = mask_above(max_hi);
                let lo = if op == 1 {
                    if a > c { a } else { c }
                } else {
                    0
                };
                ValFact::SmallInt { lo, hi }
            } else {
                FIX_RANGE
            }
        }
        (Some((a, b)), None) => {
            if op == 0 && a >= 0 {
                ValFact::SmallInt { lo: 0, hi: b }
            } else {
                ValFact::Any
            }
        }
        (None, Some((c, d))) => {
            if op == 0 && c >= 0 {
                ValFact::SmallInt { lo: 0, hi: d }
            } else {
                ValFact::Any
            }
        }
        _ => ValFact::Any,
    }
}

/// Sound interval for two's-complement bitwise NOT (`bnot x == -x - 1`).
pub fn bnot_fact(x: ValFact) -> ValFact {
    match int_range(x) {
        Some((a, b)) => ValFact::SmallInt {
            lo: -b - 1,
            hi: -a - 1,
        },
        None => ValFact::Any,
    }
}

/// Sound interval for Erlang `bsl` (`is_left == true`) or `bsr` (`is_left == false`)
/// with a constant shift amount `k`.
pub fn shift_fact(x: ValFact, k: ValFact, is_left: bool) -> ValFact {
    let (a, b) = match int_range(x) {
        Some(r) => r,
        None => return ValFact::Any,
    };
    let amt = match int_range(k) {
        Some((lo, hi)) => {
            if lo == hi {
                lo
            } else {
                return ValFact::Any;
            }
        }
        None => return ValFact::Any,
    };
    let sh = if is_left { amt } else { -amt };
    if sh == 0 {
        ValFact::SmallInt { lo: a, hi: b }
    } else if sh < 0 {
        let r = -sh;
        if r >= 60 {
            let lo = if a < 0 { -1 } else { 0 };
            let hi = if b < 0 { -1 } else { 0 };
            ValFact::SmallInt { lo, hi }
        } else {
            let s = r as u32;
            ValFact::SmallInt {
                lo: a >> s,
                hi: b >> s,
            }
        }
    } else if a == 0 && b == 0 {
        ValFact::SmallInt { lo: 0, hi: 0 }
    } else if sh >= 60 {
        ValFact::Any
    } else {
        let s = sh as u32;
        let lo = a.wrapping_shl(s);
        let hi = b.wrapping_shl(s);
        if (lo >> s) == a && (hi >> s) == b {
            match small(lo, hi) {
                Some(f) => f,
                None => ValFact::Any,
            }
        } else {
            ValFact::Any
        }
    }
}

/// 1 = always true, 0 = always false, 2 = unknown.
pub fn decide_lt(l: ValFact, r: ValFact) -> u8 {
    match (int_range(l), int_range(r)) {
        (Some((a, b)), Some((c, d))) => {
            if b < c {
                1
            } else if a >= d {
                0
            } else {
                2
            }
        }
        _ => 2,
    }
}

pub fn decide_eq(l: ValFact, r: ValFact) -> u8 {
    match (l, r) {
        (ValFact::SmallInt { lo: a, hi: b }, ValFact::SmallInt { lo: c, hi: d }) => {
            if a == b && c == d && a == c {
                1
            } else if b < c || d < a {
                0
            } else {
                2
            }
        }
        (ValFact::Atom { id: x }, ValFact::Atom { id: y }) => {
            if x == y {
                1
            } else {
                0
            }
        }
        (ValFact::Nil, ValFact::Nil) => 1,
        (ValFact::SmallInt { .. }, ValFact::Atom { .. })
        | (ValFact::SmallInt { .. }, ValFact::Boolean)
        | (ValFact::SmallInt { .. }, ValFact::Nil)
        | (ValFact::SmallInt { .. }, ValFact::Tuple { .. })
        | (ValFact::Atom { .. }, ValFact::SmallInt { .. })
        | (ValFact::Boolean, ValFact::SmallInt { .. })
        | (ValFact::Nil, ValFact::SmallInt { .. })
        | (ValFact::Tuple { .. }, ValFact::SmallInt { .. })
        | (ValFact::Atom { .. }, ValFact::Nil)
        | (ValFact::Nil, ValFact::Atom { .. })
        | (ValFact::Tuple { .. }, ValFact::Atom { .. })
        | (ValFact::Atom { .. }, ValFact::Tuple { .. })
        | (ValFact::Tuple { .. }, ValFact::Nil)
        | (ValFact::Nil, ValFact::Tuple { .. }) => 0,
        (ValFact::Tuple { arity: x }, ValFact::Tuple { arity: y }) => {
            if x != y {
                0
            } else {
                2
            }
        }
        _ => 2,
    }
}

/// Only a `Term` checked op guarantees a fixnum result on fall-through (an `I64` checked
/// op may only guard 64-bit overflow).
fn is_term(f: &SsaFunction, v: ValId) -> bool {
    let i = v.0 as usize;
    i < f.val_types.len() && matches!(f.val_types[i], ValType::Term)
}

fn get(vals: &[ValFact], v: ValId) -> ValFact {
    let i = v.0 as usize;
    if i < vals.len() {
        vals[i]
    } else {
        ValFact::Any
    }
}

/// Greatest lower bound when both facts are sound for the same value (`a` kept when
/// they contradict, which only happens on dead paths).
pub fn meet(a: ValFact, b: ValFact) -> ValFact {
    if leq(a, b) {
        a
    } else if leq(b, a) {
        b
    } else {
        match (a, b) {
            (ValFact::SmallInt { lo: l1, hi: h1 }, ValFact::SmallInt { lo: l2, hi: h2 }) => {
                let lo = if l1 > l2 { l1 } else { l2 };
                let hi = if h1 < h2 { h1 } else { h2 };
                if lo <= hi {
                    ValFact::SmallInt { lo, hi }
                } else {
                    a
                }
            }
            (ValFact::Boolean, ValFact::Atom { id }) | (ValFact::Atom { id }, ValFact::Boolean) => {
                ValFact::Atom { id }
            }
            _ => a,
        }
    }
}

/// Fact of a literal-pool constant.
pub fn lit_fact(lits: &[LitNode], lit: u32) -> ValFact {
    let i = lit as usize;
    if i >= lits.len() {
        ValFact::Any
    } else {
        match &lits[i] {
            LitNode::Small(v) => match small(*v, *v) {
                Some(f) => f,
                None => ValFact::Any,
            },
            LitNode::Atom(a) => ValFact::Atom { id: *a },
            LitNode::Nil => ValFact::Nil,
            LitNode::FloatBits(_) => ValFact::Float,
            LitNode::Tuple(es) => ValFact::Tuple { arity: es.len() as u32 },
            _ => ValFact::Any,
        }
    }
}

fn negate(d: u8) -> u8 {
    if d == 1 {
        0
    } else if d == 0 {
        1
    } else {
        2
    }
}

fn type_test_fact(t: TypeTest, x: ValFact) -> u8 {
    match (t, x) {
        (_, ValFact::Any) => 2,
        (TypeTest::Integer, ValFact::SmallInt { .. }) | (TypeTest::Number, ValFact::SmallInt { .. }) => 1,
        (TypeTest::Float, ValFact::Float) | (TypeTest::Number, ValFact::Float) => 1,
        (TypeTest::Atom, ValFact::Atom { .. }) | (TypeTest::Atom, ValFact::Boolean) => 1,
        (TypeTest::Boolean, ValFact::Boolean) => 1,
        (TypeTest::Boolean, ValFact::Atom { id }) => {
            if is_bool_atom(id) {
                1
            } else {
                0
            }
        }
        (TypeTest::Nil, ValFact::Nil) | (TypeTest::List, ValFact::Nil) => 1,
        (TypeTest::Tuple, ValFact::Tuple { .. }) => 1,
        // A known fact of a different kind decides the remaining tests negatively.
        (TypeTest::Integer, _)
        | (TypeTest::Float, _)
        | (TypeTest::Number, _)
        | (TypeTest::Atom, _)
        | (TypeTest::Boolean, _)
        | (TypeTest::Nil, _)
        | (TypeTest::Tuple, _) => 0,
        _ => 2,
    }
}

fn prim_fact(op: &PrimOp, args: &[ValId], vals: &[ValFact]) -> ValFact {
    match op {
        PrimOp::Cmp(c) => {
            if args.len() == 2 {
                let (x, y) = (get(vals, args[0]), get(vals, args[1]));
                let d = match c {
                    CmpOp::Lt => decide_lt(x, y),
                    CmpOp::Ge => negate(decide_lt(x, y)),
                    CmpOp::EqExact | CmpOp::Eq => decide_eq(x, y),
                    CmpOp::NeExact | CmpOp::Ne => negate(decide_eq(x, y)),
                };
                bool_fact(d)
            } else {
                ValFact::Boolean
            }
        }
        PrimOp::TypeTest(t) => {
            if args.len() == 1 {
                bool_fact(type_test_fact(*t, get(vals, args[0])))
            } else {
                ValFact::Boolean
            }
        }
        PrimOp::TestArity(ar) => {
            if args.len() == 1 {
                let d = match get(vals, args[0]) {
                    ValFact::Tuple { arity } => {
                        if arity == *ar {
                            1
                        } else {
                            0
                        }
                    }
                    ValFact::Any => 2,
                    _ => 0,
                };
                bool_fact(d)
            } else {
                ValFact::Boolean
            }
        }
        PrimOp::BsGet {
            kind: crate::ssa::BsKind::Integer,
            unit,
            flags,
        } => bs_int_fact(*unit, *flags, args, vals),
        PrimOp::FloatBox => ValFact::Float,
        PrimOp::IntBitOp(bop) => match bop {
            crate::ssa::IntBitOp::Band if args.len() == 2 => {
                bit_binary_fact(0, get(vals, args[0]), get(vals, args[1]))
            }
            crate::ssa::IntBitOp::Bor if args.len() == 2 => {
                bit_binary_fact(1, get(vals, args[0]), get(vals, args[1]))
            }
            crate::ssa::IntBitOp::Bxor if args.len() == 2 => {
                bit_binary_fact(2, get(vals, args[0]), get(vals, args[1]))
            }
            crate::ssa::IntBitOp::Bnot if args.len() == 1 => bnot_fact(get(vals, args[0])),
            crate::ssa::IntBitOp::Shl(k) if args.len() == 1 => shift_fact(
                get(vals, args[0]),
                ValFact::SmallInt {
                    lo: *k as i64,
                    hi: *k as i64,
                },
                true,
            ),
            crate::ssa::IntBitOp::Sar(k) if args.len() == 1 => shift_fact(
                get(vals, args[0]),
                ValFact::SmallInt {
                    lo: *k as i64,
                    hi: *k as i64,
                },
                false,
            ),
            _ => ValFact::Any,
        },
        PrimOp::Bif { bif, .. } => match bif {
            // Non-negative fixnums: the size of an object in memory.
            InlineBif::TupleSize | InlineBif::ByteSize | InlineBif::BitSize => {
                ValFact::SmallInt { lo: 0, hi: FIX_MAX }
            }
            InlineBif::MathSqrt => ValFact::Float,
            InlineBif::Band if args.len() == 2 => {
                bit_binary_fact(0, get(vals, args[0]), get(vals, args[1]))
            }
            InlineBif::Bor if args.len() == 2 => {
                bit_binary_fact(1, get(vals, args[0]), get(vals, args[1]))
            }
            InlineBif::Bxor if args.len() == 2 => {
                bit_binary_fact(2, get(vals, args[0]), get(vals, args[1]))
            }
            InlineBif::Bnot if args.len() == 1 => bnot_fact(get(vals, args[0])),
            InlineBif::Bsl if args.len() == 2 => {
                shift_fact(get(vals, args[0]), get(vals, args[1]), true)
            }
            InlineBif::Bsr if args.len() == 2 => {
                shift_fact(get(vals, args[0]), get(vals, args[1]), false)
            }
            InlineBif::Div if args.len() == 2 => div_fact(get(vals, args[0]), get(vals, args[1])),
            InlineBif::Rem if args.len() == 2 => rem_fact(get(vals, args[0]), get(vals, args[1])),
            _ => ValFact::Any,
        },
        _ => ValFact::Any,
    }
}

/// Range of a `bs_get` integer segment of constant size: `[0, 2^bits)` unsigned,
/// `[-2^(bits-1), 2^(bits-1))` signed, when that range is inside the fixnum range.
fn bs_int_fact(unit: u32, flags: u32, args: &[ValId], vals: &[ValFact]) -> ValFact {
    if args.len() != 2 {
        return ValFact::Any;
    }
    let size = match get(vals, args[1]) {
        ValFact::SmallInt { lo, hi } => {
            if lo == hi && lo >= 0 {
                lo
            } else {
                -1
            }
        }
        _ => -1,
    };
    if (size as u64) > 64 || unit > 64 {
        return ValFact::Any;
    }
    let bits = size * unit as i64;
    let signed = (flags & crate::ssa::BS_FLAG_SIGNED) != 0;
    if bits == 0 {
        ValFact::SmallInt { lo: 0, hi: 0 }
    } else if !signed && bits <= 58 {
        ValFact::SmallInt {
            lo: 0,
            hi: (1i64 << bits) - 1,
        }
    } else if signed && bits <= 59 {
        ValFact::SmallInt {
            lo: -(1i64 << (bits - 1)),
            hi: (1i64 << (bits - 1)) - 1,
        }
    } else {
        ValFact::Any
    }
}

/// Facts of the defs of `i` (same order as `ir::instr_defs`) on the fall-through path.
/// `rets[g]` are the (claimed) return facts of function `g`; `lits` the literal pool.
pub fn transfer(
    f: &SsaFunction,
    lits: &[LitNode],
    i: &SsaInstr,
    vals: &[ValFact],
    rets: &[Vec<ValFact>],
    out: &mut Vec<ValFact>,
) {
    match i {
        SsaInstr::ConstSmall { val, .. } => out.push(ValFact::SmallInt { lo: *val, hi: *val }),
        SsaInstr::ConstAtom { atom_id, .. } => out.push(ValFact::Atom { id: *atom_id }),
        SsaInstr::ConstNil { .. } => out.push(ValFact::Nil),
        SsaInstr::ConstFloatBits { .. } => out.push(ValFact::Float),
        SsaInstr::ConstLiteral { lit, .. } => out.push(lit_fact(lits, *lit)),
        SsaInstr::BoxI64 { src, .. } => {
            let s = get(vals, *src);
            out.push(if int_range(s).is_some() { s } else { ValFact::Any });
        }
        SsaInstr::UnboxI64 { src, .. } => {
            let s = get(vals, *src);
            out.push(if int_range(s).is_some() { s } else { FIX_RANGE });
        }
        SsaInstr::Add { dst, lhs, rhs, overflow } => out.push(arith_fact(
            0,
            get(vals, *lhs),
            get(vals, *rhs),
            overflow.is_some() && is_term(f, *dst),
        )),
        SsaInstr::Sub { dst, lhs, rhs, overflow } => out.push(arith_fact(
            1,
            get(vals, *lhs),
            get(vals, *rhs),
            overflow.is_some() && is_term(f, *dst),
        )),
        SsaInstr::Mul { dst, lhs, rhs, overflow } => out.push(arith_fact(
            2,
            get(vals, *lhs),
            get(vals, *rhs),
            overflow.is_some() && is_term(f, *dst),
        )),
        SsaInstr::IntDiv { lhs, rhs, .. } => out.push(div_fact(get(vals, *lhs), get(vals, *rhs))),
        SsaInstr::IntRem { lhs, rhs, .. } => out.push(rem_fact(get(vals, *lhs), get(vals, *rhs))),
        SsaInstr::CmpEq { lhs, rhs, .. } => out.push(bool_fact(decide_eq(get(vals, *lhs), get(vals, *rhs)))),
        SsaInstr::CmpLt { lhs, rhs, .. } => out.push(bool_fact(decide_lt(get(vals, *lhs), get(vals, *rhs)))),
        SsaInstr::MakeTuple { elems, .. } => out.push(ValFact::Tuple { arity: elems.len() as u32 }),
        SsaInstr::CallDirect { dsts, callee, .. } => {
            let c = callee.0 as usize;
            let mut k = 0;
            while k < dsts.len() {
                if c < rets.len() && k < rets[c].len() {
                    out.push(rets[c][k]);
                } else {
                    out.push(ValFact::Any);
                }
                k += 1;
            }
        }
        SsaInstr::Prim { dsts, op, args, .. } => {
            let mut k = 0;
            while k < dsts.len() {
                if dsts.len() == 1 {
                    out.push(prim_fact(op, args, vals));
                } else {
                    out.push(ValFact::Any);
                }
                k += 1;
            }
        }
        SsaInstr::RecvPeek { .. } => {
            out.push(ValFact::Any);
            out.push(ValFact::Any);
        }
        SsaInstr::TupleGet { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::MakeFun { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::Send { .. } => out.push(ValFact::Any),
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
    }
}

/// Result of refining one terminator edge: feasibility plus up to three value overrides
/// (facts that hold *on this edge* for values passed as block arguments).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EdgeRefine {
    pub feasible: bool,
    pub n: usize,
    pub vals: [ValId; 3],
    pub facts: [ValFact; 3],
}

impl EdgeRefine {
    fn new() -> EdgeRefine {
        EdgeRefine { feasible: true, n: 0, vals: [ValId(u32::MAX); 3], facts: [ValFact::Any; 3] }
    }

    fn add(&mut self, v: ValId, f: ValFact) {
        if self.n < 3 {
            self.vals[self.n] = v;
            self.facts[self.n] = f;
            self.n += 1;
        }
    }
}

/// Relation established on an edge between two compared values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Rel {
    None,
    /// `x < y` holds (`true`) or `x >= y` holds (`false`).
    Lt(ValId, ValId, bool),
    /// `x == y` holds.
    Eq(ValId, ValId),
    /// `x != y` holds. The refinement only tightens the operand ranges when one side
    /// is a singleton whose value sits at the other side's lower or upper bound —
    /// a disjoint `[lo+1, hi]` / `[lo, hi-1]` interval covers the surviving case.
    Ne(ValId, ValId),
}

fn cond_relation(f: &SsaFunction, defs: &[DefSite], cond: ValId, on_then: bool) -> Rel {
    let ci = cond.0 as usize;
    if ci >= defs.len() {
        return Rel::None;
    }
    match &defs[ci] {
        DefSite::Instr { block, idx } => match &f.blocks[*block as usize].instrs[*idx as usize] {
            SsaInstr::CmpLt { lhs, rhs, .. } => Rel::Lt(*lhs, *rhs, on_then),
            SsaInstr::CmpEq { lhs, rhs, .. } => {
                if on_then {
                    Rel::Eq(*lhs, *rhs)
                } else {
                    Rel::Ne(*lhs, *rhs)
                }
            }
            SsaInstr::Prim { op: PrimOp::Cmp(c), args, .. } => {
                if args.len() != 2 {
                    Rel::None
                } else {
                    match c {
                        CmpOp::Lt => Rel::Lt(args[0], args[1], on_then),
                        CmpOp::Ge => Rel::Lt(args[0], args[1], !on_then),
                        CmpOp::EqExact | CmpOp::Eq => {
                            if on_then {
                                Rel::Eq(args[0], args[1])
                            } else {
                                Rel::Ne(args[0], args[1])
                            }
                        }
                        CmpOp::NeExact | CmpOp::Ne => {
                            if on_then {
                                Rel::Ne(args[0], args[1])
                            } else {
                                Rel::Eq(args[0], args[1])
                            }
                        }
                    }
                }
            }
            _ => Rel::None,
        },
        _ => Rel::None,
    }
}

/// Refine facts along the `then` (`on_then == true`) or `else` edge of a branch on `cond`.
pub fn refine_edge(f: &SsaFunction, defs: &[DefSite], vals: &[ValFact], cond: ValId, on_then: bool) -> EdgeRefine {
    let cf = get(vals, cond);
    let mut r = EdgeRefine::new();
    if on_then {
        match cf {
            ValFact::Atom { id } => {
                if id != ATOM_TRUE {
                    r.feasible = false;
                }
            }
            ValFact::SmallInt { .. } | ValFact::Nil | ValFact::Tuple { .. } | ValFact::Float => r.feasible = false,
            _ => r.add(cond, ValFact::Atom { id: ATOM_TRUE }),
        }
    } else {
        match cf {
            ValFact::Atom { id } => {
                if id == ATOM_TRUE {
                    r.feasible = false;
                }
            }
            ValFact::Boolean => r.add(cond, ValFact::Atom { id: ATOM_FALSE }),
            _ => {}
        }
    }
    if !r.feasible {
        return r;
    }
    match cond_relation(f, defs, cond, on_then) {
        Rel::Lt(x, y, holds) => {
            if x == y && holds {
                r.feasible = false;
            } else if let (Some((a, b)), Some((c, d))) = (int_range(get(vals, x)), int_range(get(vals, y))) {
                let (nl, nh, ml, mh) = if holds {
                    // x < y
                    let nh = if b < d - 1 { b } else { d - 1 };
                    let ml = if c > a + 1 { c } else { a + 1 };
                    (a, nh, ml, d)
                } else {
                    // x >= y
                    let nl = if a > c { a } else { c };
                    let mh = if d < b { d } else { b };
                    (nl, b, c, mh)
                };
                if nl > nh || ml > mh {
                    r.feasible = false;
                } else if x != y {
                    r.add(x, ValFact::SmallInt { lo: nl, hi: nh });
                    r.add(y, ValFact::SmallInt { lo: ml, hi: mh });
                }
            }
        }
        Rel::Eq(x, y) => {
            if let (Some((a, b)), Some((c, d))) = (int_range(get(vals, x)), int_range(get(vals, y))) {
                let lo = if a > c { a } else { c };
                let hi = if b < d { b } else { d };
                if lo > hi {
                    r.feasible = false;
                } else if x != y {
                    r.add(x, ValFact::SmallInt { lo, hi });
                    r.add(y, ValFact::SmallInt { lo, hi });
                }
            }
        }
        Rel::Ne(x, y) => {
            if x == y {
                r.feasible = false;
            } else if let (Some((a, b)), Some((c, d))) =
                (int_range(get(vals, x)), int_range(get(vals, y)))
            {
                // y is a singleton: narrow x if the excluded value borders x's range.
                if c == d {
                    let excluded = c;
                    if a > b {
                        // Empty range already — leave as-is (upstream will flag infeasible).
                    } else if excluded == a && a < b {
                        r.add(x, ValFact::SmallInt { lo: a + 1, hi: b });
                    } else if excluded == b && a < b {
                        r.add(x, ValFact::SmallInt { lo: a, hi: b - 1 });
                    } else if excluded == a && a == b {
                        r.feasible = false;
                    }
                }
                // Symmetric: x is a singleton, narrow y.
                if a == b {
                    let excluded = a;
                    if c > d {
                        // noop
                    } else if excluded == c && c < d {
                        r.add(y, ValFact::SmallInt { lo: c + 1, hi: d });
                    } else if excluded == d && c < d {
                        r.add(y, ValFact::SmallInt { lo: c, hi: d - 1 });
                    } else if excluded == c && c == d {
                        r.feasible = false;
                    }
                }
            }
        }
        Rel::None => {}
    }
    r
}

fn key_fact(k: SwitchKey) -> ValFact {
    match k {
        SwitchKey::Small(v) => match small(v, v) {
            Some(f) => f,
            None => ValFact::Any,
        },
        SwitchKey::Atom(a) => ValFact::Atom { id: a },
    }
}

/// Refine one edge (`arm`, see `ir::ARM_*`) of terminator `t`.
pub fn refine_arm(f: &SsaFunction, defs: &[DefSite], vals: &[ValFact], t: &SsaTerm, arm: u32) -> EdgeRefine {
    match t {
        SsaTerm::Branch { cond, .. } => refine_edge(f, defs, vals, *cond, arm == ir::ARM_THEN),
        SsaTerm::Switch { val, kind, cases, .. } => {
            let vf = get(vals, *val);
            let mut r = EdgeRefine::new();
            if arm == ir::ARM_DEFAULT {
                let mut k = 0;
                while k < cases.len() {
                    match kind {
                        SwitchKind::Exact => {
                            let kf = key_fact(cases[k].key);
                            let single = match vf {
                                ValFact::SmallInt { lo, hi } => lo == hi,
                                ValFact::Atom { .. } => true,
                                _ => false,
                            };
                            if single && decide_eq(vf, kf) == 1 {
                                r.feasible = false;
                            }
                        }
                        SwitchKind::TupleArity => {
                            if let (ValFact::Tuple { arity }, SwitchKey::Small(a)) = (vf, cases[k].key) {
                                if arity as i64 == a {
                                    r.feasible = false;
                                }
                            }
                        }
                    }
                    k += 1;
                }
            } else if arm >= ir::ARM_CASE0 && ((arm - ir::ARM_CASE0) as usize) < cases.len() {
                let key = cases[(arm - ir::ARM_CASE0) as usize].key;
                match kind {
                    SwitchKind::Exact => {
                        let kf = key_fact(key);
                        if decide_eq(vf, kf) == 0 {
                            r.feasible = false;
                        } else {
                            r.add(*val, meet(vf, kf));
                        }
                    }
                    SwitchKind::TupleArity => {
                        if let SwitchKey::Small(a) = key {
                            if let ValFact::Tuple { arity } = vf {
                                if arity as i64 != a {
                                    r.feasible = false;
                                }
                            }
                            if r.feasible && a >= 0 && a <= u32::MAX as i64 {
                                r.add(*val, ValFact::Tuple { arity: a as u32 });
                            }
                        }
                    }
                }
            }
            r
        }
        _ => EdgeRefine::new(),
    }
}

/// Fact of block argument `arg` along a refined edge.
pub fn edge_arg_fact(r: &EdgeRefine, vals: &[ValFact], arg: ValId) -> ValFact {
    let mut k = 0;
    let mut out = get(vals, arg);
    let mut found = false;
    while k < r.n {
        if !found && r.vals[k] == arg {
            out = r.facts[k];
            found = true;
        }
        k += 1;
    }
    out
}

/// Verified facts for the whole program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Facts {
    pub vals: Vec<Vec<ValFact>>,
    pub rets: Vec<Vec<ValFact>>,
    /// Executable blocks per function (`None` bit = proven dead).
    pub exec: Vec<BitSet>,
    /// Functions whose certificate was accepted (not downgraded to all-`Any`).
    pub accepted: BitSet,
}

impl Facts {
    pub fn all_any(p: &SsaProgram) -> Facts {
        let mut vals = Vec::with_capacity(p.functions.len());
        let mut rets = Vec::with_capacity(p.functions.len());
        let mut exec = Vec::with_capacity(p.functions.len());
        let mut i = 0;
        while i < p.functions.len() {
            let f = &p.functions[i];
            let mut v = Vec::new();
            v.resize(f.val_types.len(), ValFact::Any);
            vals.push(v);
            let mut r = Vec::new();
            r.resize(f.ret_types.len(), ValFact::Any);
            rets.push(r);
            let mut e = BitSet::new(f.blocks.len());
            let mut b = 0;
            while b < f.blocks.len() {
                e.insert(b);
                b += 1;
            }
            exec.push(e);
            i += 1;
        }
        Facts {
            vals,
            rets,
            exec,
            accepted: BitSet::new(p.functions.len()),
        }
    }

    pub fn val(&self, f: usize, v: ValId) -> ValFact {
        get(&self.vals[f], v)
    }

    /// Append a fresh value fact for function `f` (keeps `vals[f]` dense).
    pub fn push_val(&mut self, f: usize, fact: ValFact) {
        self.vals[f].push(fact);
    }

    /// After structural passes block numbering changes: treat every block as executable.
    pub fn reset_exec(&mut self, p: &SsaProgram) {
        let mut i = 0;
        while i < p.functions.len() {
            self.reset_exec_one(p, i);
            i += 1;
        }
    }

    pub fn reset_exec_one(&mut self, p: &SsaProgram, i: usize) {
        let f = &p.functions[i];
        let mut e = BitSet::new(f.blocks.len());
        let mut b = 0;
        while b < f.blocks.len() {
            e.insert(b);
            b += 1;
        }
        while self.exec.len() <= i {
            self.exec.push(BitSet::new(0));
        }
        self.exec[i] = e;
    }

    pub fn downgrade(&mut self, p: &SsaProgram, f: usize) {
        let fun = &p.functions[f];
        let mut v = 0;
        while v < self.vals[f].len() {
            self.vals[f][v] = ValFact::Any;
            v += 1;
        }
        let mut r = 0;
        while r < self.rets[f].len() {
            self.rets[f][r] = ValFact::Any;
            r += 1;
        }
        let mut e = BitSet::new(fun.blocks.len());
        let mut b = 0;
        while b < fun.blocks.len() {
            e.insert(b);
            b += 1;
        }
        self.exec[f] = e;
        self.accepted.clear_bit(f);
    }
}

/// Install the untrusted certificate and re-check it until it is inductive, downgrading
/// (to all-`Any`) every function whose claims are violated. Never fails: the worst case
/// is "no facts".
///
/// Track 8B: a worklist instead of whole-program rounds. The result is the greatest
/// fixpoint of "downgrade every violated function", which is unique because violations are
/// monotone in the downgraded set (a downgraded function only has `Any` values/returns and
/// all blocks executable, so it can only make more claims fail, never fewer). Hence the
/// output is identical to the round-based reference `check_rounds` (checked by tests), at
/// O(F + calls) instead of O(F × rounds):
///  * a function's check reads only its own claims/executable blocks and its direct
///    callees' parameter claims, return facts and acceptance, so after `g` is downgraded
///    only `g` and its direct callers (`callers_of[g]`) are re-checked;
///  * liveness only grows (executable blocks only grow), so it is extended incrementally
///    from a downgraded live function and every newly live function is queued once.
pub fn check(p: &SsaProgram, w: &[FuncFactsWitness]) -> Facts {
    let nf = p.functions.len();
    let mut calls: Vec<FunctionCalls> = Vec::with_capacity(nf);
    let mut i = 0;
    while i < nf {
        calls.push(function_calls(p, i));
        i += 1;
    }
    let info = CallInfo::new(p, calls);
    let mut facts = check_install_with(p, w, &info);
    let mut defs_all: Vec<Vec<DefSite>> = Vec::with_capacity(nf);
    i = 0;
    while i < nf {
        defs_all.push(check_defs(p, i));
        i += 1;
    }
    // Executable blocks of accepted functions depend only on their own (fixed) claims.
    i = 0;
    while i < nf {
        if let Some(e) = check_exec(p, i, &defs_all[i], &facts) {
            facts.exec[i] = e;
        }
        i += 1;
    }
    let run = CheckRun::new(p, facts, defs_all, info);
    run.finish(p)
}

/// The direct calls of one function: `(block, callee)` of every `CallDirect` (in block and
/// instruction order) and the block's `TailCallDirect`, and the `MakeFun` targets (only
/// `function_calls` makes them).
pub struct FunctionCalls {
    fi: u32,
    calls: Vec<(u32, u32)>,
    made: Vec<u32>,
}

/// `FunctionCalls` of function `fi` (reads that function only).
pub fn function_calls(p: &SsaProgram, fi: usize) -> FunctionCalls {
    let f = &p.functions[fi];
    let mut result = FunctionCalls {
        fi: fi as u32,
        calls: Vec::new(),
        made: Vec::new(),
    };
    let mut b = 0;
    while b < f.blocks.len() {
        collect_block_calls(&f.blocks[b], b as u32, &mut result);
        b += 1;
    }
    result
}

fn collect_block_calls(block: &SsaBlock, index: u32, result: &mut FunctionCalls) {
    let mut k = 0;
    while k < block.instrs.len() {
        collect_instruction_call(&block.instrs[k], index, result);
        k += 1;
    }
    collect_tail_call(&block.term, index, result);
}

fn collect_instruction_call(instr: &SsaInstr, block: u32, result: &mut FunctionCalls) {
    match instr {
        SsaInstr::CallDirect { callee, .. } => result.calls.push((block, callee.0)),
        SsaInstr::MakeFun { callee, .. } => result.made.push(callee.0),
        _ => {}
    }
}

fn collect_tail_call(term: &SsaTerm, block: u32, result: &mut FunctionCalls) {
    if let SsaTerm::TailCallDirect { callee, .. } = term {
        result.calls.push((block, callee.0));
    }
}

/// The call graph `check` reads: the direct calls of every function, their reverse graph,
/// and the address-taken roots (`callgraph::address_taken`).
pub struct CallInfo {
    calls: Vec<FunctionCalls>,
    callers: Callers,
    roots: BitSet,
}

impl CallInfo {
    /// From `calls[i] = function_calls(p, i)` (an entry for another function is recomputed).
    pub fn new(p: &SsaProgram, calls: Vec<FunctionCalls>) -> CallInfo {
        let nf = p.functions.len();
        let mut cs: Vec<FunctionCalls> = Vec::with_capacity(nf);
        let mut given = calls;
        let mut i = 0;
        while i < nf {
            let ok = i < given.len() && given[i].fi as usize == i;
            if ok {
                cs.push(core::mem::replace(
                    &mut given[i],
                    FunctionCalls {
                        fi: u32::MAX,
                        calls: Vec::new(),
                        made: Vec::new(),
                    },
                ));
            } else {
                cs.push(function_calls(p, i));
            }
            i += 1;
        }
        let mut roots = BitSet::new(nf);
        let mut k = 0;
        while k < p.exports.len() {
            let f = p.exports[k].3 .0 as usize;
            if f < nf {
                roots.insert(f);
            }
            k += 1;
        }
        k = 0;
        while k < p.on_load.len() {
            let f = p.on_load[k].0 as usize;
            if f < nf {
                roots.insert(f);
            }
            k += 1;
        }
        i = 0;
        while i < nf {
            let m = &cs[i].made;
            let mut q = 0;
            while q < m.len() {
                if (m[q] as usize) < nf {
                    roots.insert(m[q] as usize);
                }
                q += 1;
            }
            i += 1;
        }
        let callers = Callers::from_calls(nf, &cs);
        CallInfo {
            calls: cs,
            callers,
            roots,
        }
    }
}

/// Step 1 of `check`: the installed certificate (`check` documents the steps).
pub fn check_install(p: &SsaProgram, w: &[FuncFactsWitness]) -> Facts {
    install(p, w, &super::callgraph::address_taken(p))
}

/// `check_install` given the program's call graph.
pub fn check_install_with(p: &SsaProgram, w: &[FuncFactsWitness], info: &CallInfo) -> Facts {
    install(p, w, &info.roots)
}

/// Step 2 of `check`, per function (independent of every other function): the def sites of
/// function `fi`.
pub fn check_defs(p: &SsaProgram, fi: usize) -> Vec<DefSite> {
    cfg::def_sites(&p.functions[fi])
}

/// Step 2 of `check`, per function: the executable blocks of `fi` when its certificate was
/// installed (`facts` from `check_install`, `defs` from `check_defs(p, fi)`), else `None`.
/// Reads only `fi`'s own claims, so every function can be done concurrently.
pub fn check_exec(p: &SsaProgram, fi: usize, defs: &[DefSite], facts: &Facts) -> Option<BitSet> {
    if facts.accepted.contains(fi) {
        Some(executable(p, fi, defs, facts))
    } else {
        None
    }
}

/// Steps 3 and 4 of `check` (Track 11B-2): the worklist over live functions. Each step
/// checks the function at the head of the queue (`check_function`) and downgrades what it
/// marks. The marks of a function depend only on the program, the function and the current
/// facts, so a driver may compute the marks of the queued functions concurrently against
/// the facts of a given `version` (`marks`) and hand them to `step`, which uses them only
/// when they are for that very function and the facts have not changed since (else it
/// computes them itself). The result is that of `check` whatever is handed in.
pub struct CheckRun {
    facts: Facts,
    defs_all: Vec<Vec<DefSite>>,
    info: CallInfo,
    wl: Worklist,
    live: BitSet,
    marks: Marks,
    /// Bumped on every change of `facts` (a downgrade).
    version: u32,
    /// Functions whose marks may differ from those under the version-0 facts: every
    /// downgraded function and its direct callers (a function's marks read only its own
    /// facts and those of its direct callees).
    dirty: BitSet,
}

/// The marks of one function under the facts of one `CheckRun` version (only `CheckRun`
/// makes them).
pub struct FunctionMarks {
    fi: u32,
    version: u32,
    list: Vec<u32>,
}

impl CheckRun {
    /// Step 3: `facts` after step 2 (the executable blocks of accepted functions installed)
    /// and the def sites of every function; marks the address-taken roots and what they
    /// reach live and queues them.
    pub fn new(p: &SsaProgram, facts: Facts, defs_all: Vec<Vec<DefSite>>, info: CallInfo) -> CheckRun {
        let nf = p.functions.len();
        let mut wl = Worklist::new(nf);
        let mut live = BitSet::new(nf);
        let mut i = 0;
        while i < nf {
            if info.roots.contains(i) {
                make_live(&info, &facts, &mut live, &mut wl, i);
            }
            i += 1;
        }
        CheckRun {
            facts,
            defs_all,
            info,
            wl,
            live,
            marks: Marks::new(nf),
            version: 0,
            dirty: BitSet::new(nf),
        }
    }

    /// The functions queued and not yet checked, in queue order.
    pub fn pending(&self) -> &[u32] {
        &self.wl.queue[self.wl.head..]
    }

    /// The marks of function `fi` under the current facts (reads the run only).
    pub fn marks(&self, p: &SsaProgram, fi: usize) -> FunctionMarks {
        let mut m = Marks::sparse();
        if fi < p.functions.len() && fi < self.defs_all.len() {
            check_function(p, fi, &self.defs_all[fi], &self.facts, &mut m);
        }
        FunctionMarks {
            fi: fi as u32,
            version: self.version,
            list: m.list,
        }
    }

    /// Step 4, once: check the function at the head of the queue (with `pre` when it is
    /// its marks under the current facts) and downgrade what fails. `false` once the queue
    /// is empty.
    pub fn step(&mut self, p: &SsaProgram, pre: Option<FunctionMarks>) -> bool {
        if self.wl.head >= self.wl.queue.len() {
            return false;
        }
        let fi = self.wl.queue[self.wl.head] as usize;
        self.wl.head += 1;
        self.wl.in_queue.clear_bit(fi);
        self.marks.reset();
        let list = match pre {
            Some(m)
                if m.fi as usize == fi
                    && (m.version == self.version || (m.version == 0 && !self.dirty.contains(fi))) =>
            {
                m.list
            }
            _ => {
                check_function(p, fi, &self.defs_all[fi], &self.facts, &mut self.marks);
                let mut l: Vec<u32> = Vec::with_capacity(self.marks.list.len());
                let mut k = 0;
                while k < self.marks.list.len() {
                    l.push(self.marks.list[k]);
                    k += 1;
                }
                l
            }
        };
        let mut k = 0;
        while k < list.len() {
            let g = list[k] as usize;
            if self.facts.accepted.contains(g) {
                self.facts.downgrade(p, g);
                self.version += 1;
                self.dirty.insert(g);
                if self.live.contains(g) {
                    self.wl.push(g);
                    // All of `g`'s blocks are executable now: its callees become live.
                    extend_live(&self.info, &self.facts, &mut self.live, &mut self.wl, g);
                }
                let callers = &self.info.callers;
                let mut c = callers.start[g] as usize;
                let end = callers.start[g + 1] as usize;
                while c < end {
                    let caller = callers.list[c] as usize;
                    self.dirty.insert(caller);
                    if self.live.contains(caller) {
                        self.wl.push(caller);
                    }
                    c += 1;
                }
            }
            k += 1;
        }
        true
    }

    /// Steps 4 (until the queue is empty) and 5: values of non-executable blocks carry no
    /// verified meaning and are reset to `Any`.
    pub fn finish(mut self, p: &SsaProgram) -> Facts {
        let mut more = true;
        while more {
            more = self.step(p, None);
        }
        let mut i = 0;
        while i < p.functions.len() {
            clear_dead_vals(p, i, &self.defs_all[i], &mut self.facts);
            i += 1;
        }
        self.facts
    }
}

/// The original round-based checker (whole-program sweeps until no claim fails), kept as
/// the reference `check` is tested against. Cost: O(N) per round, at most `#functions + 1`
/// rounds.
pub fn check_rounds(p: &SsaProgram, w: &[FuncFactsWitness]) -> Facts {
    let nf = p.functions.len();
    let mut facts = install(p, w, &super::callgraph::address_taken(p));
    let mut defs_all: Vec<Vec<DefSite>> = Vec::with_capacity(nf);
    let mut i = 0;
    while i < nf {
        defs_all.push(cfg::def_sites(&p.functions[i]));
        i += 1;
    }
    let mut round = 0;
    let mut stable = false;
    let mut marks = Marks::new(nf);
    while !stable && round <= nf + 1 {
        marks.reset();
        i = 0;
        while i < nf {
            if facts.accepted.contains(i) {
                facts.exec[i] = executable(p, i, &defs_all[i], &facts);
            }
            i += 1;
        }
        let live = live_functions(p, &facts);
        i = 0;
        while i < nf {
            if live.contains(i) {
                check_function(p, i, &defs_all[i], &facts, &mut marks);
            }
            i += 1;
        }
        if !marks.list.is_empty() {
            i = 0;
            while i < nf {
                if marks.set.contains(i) {
                    facts.downgrade(p, i);
                }
                i += 1;
            }
        } else {
            stable = true;
        }
        round += 1;
    }
    if !stable {
        facts = Facts::all_any(p);
    }
    i = 0;
    while i < nf {
        clear_dead_vals(p, i, &defs_all[i], &mut facts);
        i += 1;
    }
    facts
}

/// Install the well-formed, non-duplicated claims of the certificate (exported functions
/// must claim `Any` parameters, NIF stubs `Any` returns); everything else is all-`Any`.
fn install(p: &SsaProgram, w: &[FuncFactsWitness], exported: &BitSet) -> Facts {
    let nf = p.functions.len();
    let mut facts = Facts::all_any(p);
    let mut seen = BitSet::new(nf);
    let mut dup = BitSet::new(nf);
    let mut k = 0;
    while k < w.len() {
        let fi = w[k].func.0 as usize;
        if fi < nf {
            if !seen.insert(fi) {
                dup.insert(fi);
            } else {
                install_claim(&p.functions[fi], &w[k], exported, fi, &mut facts);
            }
        }
        k += 1;
    }
    let mut d = 0;
    while d < nf {
        if dup.contains(d) {
            facts.downgrade(p, d);
        }
        d += 1;
    }
    facts
}

fn install_claim(
    fun: &SsaFunction,
    claim: &FuncFactsWitness,
    exported: &BitSet,
    fi: usize,
    facts: &mut Facts,
) {
    let mut ok = claim.vals.len() == fun.val_types.len() && claim.rets.len() == fun.ret_types.len();
    let mut v = 0;
    while ok && v < claim.vals.len() {
        if !well_formed(claim.vals[v]) {
            ok = false;
        }
        v += 1;
    }
    let mut r = 0;
    while ok && r < claim.rets.len() {
        if !well_formed(claim.rets[r]) {
            ok = false;
        }
        r += 1;
    }
    if ok && super::callgraph::is_nif_stub(fun) {
        // A loaded NIF replaces the body: its results are unknown.
        let mut r = 0;
        while r < claim.rets.len() {
            if claim.rets[r] != ValFact::Any {
                ok = false;
            }
            r += 1;
        }
    }
    if ok && exported.contains(fi) && !fun.blocks.is_empty() {
        let params = &fun.blocks[0].params;
        let mut q = 0;
        while q < params.len() {
            if get(&claim.vals, params[q]) != ValFact::Any {
                ok = false;
            }
            q += 1;
        }
    }
    if ok {
        facts.vals[fi] = claim.vals.clone();
        facts.rets[fi] = claim.rets.clone();
        facts.accepted.insert(fi);
    }
}

/// Functions marked violated by `check_function` (set for dedup, list in marking order).
/// A sparse instance (no set) dedups by scanning its list (marks are rare).
struct Marks {
    set: BitSet,
    dense: bool,
    list: Vec<u32>,
}

impl Marks {
    fn new(nf: usize) -> Marks {
        Marks {
            set: BitSet::new(nf),
            dense: true,
            list: Vec::new(),
        }
    }

    fn sparse() -> Marks {
        Marks {
            set: BitSet::new(0),
            dense: false,
            list: Vec::new(),
        }
    }

    fn mark(&mut self, f: usize) {
        if self.dense {
            if self.set.insert(f) {
                self.list.push(f as u32);
            }
        } else {
            let mut seen = false;
            let mut k = 0;
            while k < self.list.len() {
                if self.list[k] as usize == f {
                    seen = true;
                }
                k += 1;
            }
            if !seen {
                self.list.push(f as u32);
            }
        }
    }

    fn reset(&mut self) {
        let mut k = 0;
        while k < self.list.len() {
            self.set.clear_bit(self.list[k] as usize);
            k += 1;
        }
        self.list.clear();
    }
}

/// FIFO worklist: an append-only queue read through an index cursor (no `pop`), with an
/// `in_queue` bit so a function is pending at most once.
struct Worklist {
    queue: Vec<u32>,
    head: usize,
    in_queue: BitSet,
}

impl Worklist {
    fn new(nf: usize) -> Worklist {
        Worklist {
            queue: Vec::new(),
            head: 0,
            in_queue: BitSet::new(nf),
        }
    }

    fn push(&mut self, f: usize) {
        if self.in_queue.insert(f) {
            self.queue.push(f as u32);
        }
    }
}

/// Reverse direct-call graph in CSR form: the callers of `g` are
/// `list[start[g]..start[g + 1]]` (each caller once, in increasing order).
struct Callers {
    start: Vec<u32>,
    list: Vec<u32>,
}

impl Callers {
    /// `build` from the direct calls of every function (`calls[i]` of function `i`).
    fn from_calls(nf: usize, calls: &[FunctionCalls]) -> Callers {
        let mut count: Vec<u32> = Vec::new();
        count.resize(nf + 1, 0);
        let mut last: Vec<u32> = Vec::new();
        last.resize(nf, 0);
        let mut fi = 0;
        while fi < nf {
            let cs = &calls[fi].calls;
            let mut k = 0;
            while k < cs.len() {
                let g = cs[k].1 as usize;
                if g < nf && last[g] != fi as u32 + 1 {
                    last[g] = fi as u32 + 1;
                    count[g + 1] += 1;
                }
                k += 1;
            }
            fi += 1;
        }
        let mut g = 0;
        while g < nf {
            count[g + 1] += count[g];
            g += 1;
        }
        let mut list: Vec<u32> = Vec::new();
        list.resize(count[nf] as usize, 0);
        let mut fill: Vec<u32> = Vec::new();
        fill.resize(nf, 0);
        g = 0;
        while g < nf {
            fill[g] = count[g];
            last[g] = 0;
            g += 1;
        }
        fi = 0;
        while fi < nf {
            let cs = &calls[fi].calls;
            let mut k = 0;
            while k < cs.len() {
                let g = cs[k].1 as usize;
                if g < nf && last[g] != fi as u32 + 1 {
                    last[g] = fi as u32 + 1;
                    list[fill[g] as usize] = fi as u32;
                    fill[g] += 1;
                }
                k += 1;
            }
            fi += 1;
        }
        Callers { start: count, list }
    }
}

/// Mark `f` live (queueing it) and everything it reaches through executable blocks.
fn make_live(info: &CallInfo, facts: &Facts, live: &mut BitSet, wl: &mut Worklist, f: usize) {
    if live.insert(f) {
        wl.push(f);
        extend_live(info, facts, live, wl, f);
    }
}

/// `from` is live: mark (and queue) every function newly reachable from its executable
/// blocks, transitively, as in `live_functions` (calls in block / instruction order).
fn extend_live(info: &CallInfo, facts: &Facts, live: &mut BitSet, wl: &mut Worklist, from: usize) {
    let nf = info.calls.len();
    let mut st: Stack<u32> = Stack::new();
    st.push(from as u32);
    while !st.is_empty() {
        let fi = st.take() as usize;
        let cs = &info.calls[fi].calls;
        let mut k = 0;
        while k < cs.len() {
            let (b, c) = cs[k];
            let c = c as usize;
            if facts.exec[fi].contains(b as usize) && c < nf && live.insert(c) {
                wl.push(c);
                st.push(c as u32);
            }
            k += 1;
        }
    }
}

/// Functions that can run at all: address-taken roots plus direct callees from
/// executable blocks of live functions (closed world). Dead functions never execute, so
/// their bodies impose no constraints (their own facts are vacuous).
pub fn live_functions(p: &SsaProgram, facts: &Facts) -> BitSet {
    let nf = p.functions.len();
    let mut live = super::callgraph::address_taken(p);
    let mut st: Stack<u32> = Stack::new();
    let mut i = 0;
    while i < nf {
        if live.contains(i) {
            st.push(i as u32);
        }
        i += 1;
    }
    while !st.is_empty() {
        let fi = st.take() as usize;
        let f = &p.functions[fi];
        let mut b = 0;
        while b < f.blocks.len() {
            if facts.exec[fi].contains(b) {
                let blk = &f.blocks[b];
                let mut k = 0;
                while k < blk.instrs.len() {
                    if let SsaInstr::CallDirect { callee, .. } = &blk.instrs[k] {
                        let c = callee.0 as usize;
                        if c < nf && live.insert(c) {
                            st.push(c as u32);
                        }
                    }
                    k += 1;
                }
                if let SsaTerm::TailCallDirect { callee, .. } = &blk.term {
                    let c = callee.0 as usize;
                    if c < nf && live.insert(c) {
                        st.push(c as u32);
                    }
                }
            }
            b += 1;
        }
    }
    live
}

fn def_block(def: DefSite) -> usize {
    match def {
        DefSite::Param { block, .. } | DefSite::Instr { block, .. } => block as usize,
        _ => usize::MAX,
    }
}

fn clear_dead_vals(p: &SsaProgram, fi: usize, defs: &[DefSite], facts: &mut Facts) {
    let mut v = 0;
    while v < defs.len() && v < facts.vals[fi].len() {
        let blk = def_block(defs[v]);
        if blk == usize::MAX || !facts.exec[fi].contains(blk) {
            facts.vals[fi][v] = ValFact::Any;
        }
        v += 1;
    }
    let _ = p;
}

/// Executable blocks of function `fi` under the claimed facts.
pub fn executable(p: &SsaProgram, fi: usize, defs: &[DefSite], facts: &Facts) -> BitSet {
    let f = &p.functions[fi];
    let n = f.blocks.len();
    let mut ex = BitSet::new(n);
    if n == 0 {
        return ex;
    }
    let vals = &facts.vals[fi];
    let mut st: Stack<u32> = Stack::new();
    ex.insert(0);
    st.push(0);
    while !st.is_empty() {
        let b = st.take() as usize;
        let blk = &f.blocks[b];
        queue_executable_side_exits(&blk.instrs, n, &mut ex, &mut st);
        queue_executable_arms(f, defs, vals, &blk.term, &mut ex, &mut st);
    }
    ex
}

fn queue_executable_side_exits(instrs: &[SsaInstr], n: usize, ex: &mut BitSet, st: &mut Stack<u32>) {
    let mut i = 0;
    while i < instrs.len() {
        queue_executable_side_exit(&instrs[i], n, ex, st);
        i += 1;
    }
}

fn queue_executable_side_exit(instr: &SsaInstr, n: usize, ex: &mut BitSet, st: &mut Stack<u32>) {
    if let Some(t) = ir::instr_side_exit(instr) {
        if (t.0 as usize) < n && ex.insert(t.0 as usize) {
            st.push(t.0);
        }
    }
}

fn queue_executable_arms(
    f: &SsaFunction,
    defs: &[DefSite],
    vals: &[ValFact],
    term: &SsaTerm,
    ex: &mut BitSet,
    st: &mut Stack<u32>,
) {
    let mut arms = Vec::new();
    ir::term_arms(term, &mut arms);
    let mut k = 0;
    while k < arms.len() {
        queue_executable_arm(f, defs, vals, term, arms[k], ex, st);
        k += 1;
    }
}

fn queue_executable_arm(
    f: &SsaFunction,
    defs: &[DefSite],
    vals: &[ValFact],
    term: &SsaTerm,
    edge: (u32, BlockId),
    ex: &mut BitSet,
    st: &mut Stack<u32>,
) {
    let (arm, target) = edge;
    let index = target.0 as usize;
    if index < f.blocks.len() && refine_arm(f, defs, vals, term, arm).feasible && ex.insert(index) {
        st.push(target.0);
    }
}

fn params_ok(
    p: &SsaProgram,
    callee: usize,
    args: &[ValId],
    vals: &[ValFact],
    facts: &Facts,
) -> bool {
    let g = &p.functions[callee];
    if g.blocks.is_empty() {
        return false;
    }
    let ps = &g.blocks[0].params;
    let mut ok = ps.len() == args.len();
    let mut k = 0;
    while ok && k < args.len() {
        if !leq(get(vals, args[k]), facts.val(callee, ps[k])) {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn edge_ok(
    f: &SsaFunction,
    target: usize,
    args: &[ValId],
    r: Option<&EdgeRefine>,
    vals: &[ValFact],
) -> bool {
    if target >= f.blocks.len() {
        return false;
    }
    let ps = &f.blocks[target].params;
    let mut ok = ps.len() == args.len();
    let mut k = 0;
    while ok && k < args.len() {
        let af = match r {
            Some(rr) => edge_arg_fact(rr, vals, args[k]),
            None => get(vals, args[k]),
        };
        if !leq(af, get(vals, ps[k])) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Check one function against the claims; marks violated functions in `bad`.
/// Returns `true` when anything was marked.
fn check_function(
    p: &SsaProgram,
    fi: usize,
    defs: &[DefSite],
    facts: &Facts,
    bad: &mut Marks,
) -> bool {
    let relevant = facts.accepted.contains(fi) || any_accepted_callee(p, fi, facts);
    if !relevant {
        return false;
    }
    let n = p.functions[fi].blocks.len();
    let mut marked = false;
    let mut b = 0;
    while b < n {
        if check_block_at(p, fi, b, defs, facts, bad) {
            marked = true;
        }
        b += 1;
    }
    marked
}

/// `check_function` on block `b` of function `fi` (only when it is executable).
fn check_block_at(p: &SsaProgram, fi: usize, b: usize, defs: &[DefSite], facts: &Facts, bad: &mut Marks) -> bool {
    if facts.exec[fi].contains(b) {
        check_block_facts(p, fi, &p.functions[fi].blocks[b], defs, facts, bad)
    } else {
        false
    }
}

/// `edge_ok` of arm `arm` of terminator `t` (into block `target`), with the arm's
/// arguments (`ir::arm_args`, empty when the arm has none).
fn arm_edge_ok(f: &SsaFunction, t: &SsaTerm, arm: u32, target: usize, rf: &EdgeRefine, vals: &[ValFact]) -> bool {
    match t {
        SsaTerm::Jump { args, .. } => {
            if arm == ir::ARM_JUMP {
                edge_ok(f, target, args, Some(rf), vals)
            } else {
                no_args_edge_ok(f, target, rf, vals)
            }
        }
        SsaTerm::Branch { then_args, else_args, .. } => {
            if arm == ir::ARM_THEN {
                edge_ok(f, target, then_args, Some(rf), vals)
            } else if arm == ir::ARM_ELSE {
                edge_ok(f, target, else_args, Some(rf), vals)
            } else {
                no_args_edge_ok(f, target, rf, vals)
            }
        }
        SsaTerm::Switch { cases, default_args, .. } => {
            if arm == ir::ARM_DEFAULT {
                edge_ok(f, target, default_args, Some(rf), vals)
            } else if arm >= ir::ARM_CASE0 && ((arm - ir::ARM_CASE0) as usize) < cases.len() {
                edge_ok(f, target, &cases[(arm - ir::ARM_CASE0) as usize].args, Some(rf), vals)
            } else {
                no_args_edge_ok(f, target, rf, vals)
            }
        }
        _ => no_args_edge_ok(f, target, rf, vals),
    }
}

/// `edge_ok` with no arguments.
fn no_args_edge_ok(f: &SsaFunction, target: usize, rf: &EdgeRefine, vals: &[ValFact]) -> bool {
    let empty: Vec<ValId> = Vec::new();
    edge_ok(f, target, &empty, Some(rf), vals)
}

/// `check_function` on one executable block `blk` of function `fi`.
fn check_block_facts(
    p: &SsaProgram,
    fi: usize,
    blk: &SsaBlock,
    defs: &[DefSite],
    facts: &Facts,
    bad: &mut Marks,
) -> bool {
    let f = &p.functions[fi];
    let vals = &facts.vals[fi];
    let mut marked = false;
    let mut i = 0;
    while i < blk.instrs.len() {
        if check_instr_facts(p, fi, &blk.instrs[i], facts, bad) {
            marked = true;
        }
        i += 1;
    }
    // Normal edges (Jump / Branch / Switch), each refined.
    if facts.accepted.contains(fi) && check_edges(f, fi, &blk.term, defs, vals, bad) {
        marked = true;
    }
    if check_term_facts(p, fi, &blk.term, facts, bad) {
        marked = true;
    }
    marked
}

/// `check_function` on one instruction `ins` of function `fi`: its defs against the
/// transfer of its operands, and a direct call's arguments against the callee's parameters.
fn check_instr_facts(
    p: &SsaProgram,
    fi: usize,
    ins: &SsaInstr,
    facts: &Facts,
    bad: &mut Marks,
) -> bool {
    let f = &p.functions[fi];
    let vals = &facts.vals[fi];
    let mut marked = false;
    let mut out: Vec<ValFact> = Vec::new();
    let mut ds: Vec<ValId> = Vec::new();
    transfer(f, &p.literals, ins, vals, &facts.rets, &mut out);
    ir::instr_defs(ins, &mut ds);
    let mut k = 0;
    while k < ds.len() {
        let have = if k < out.len() { out[k] } else { ValFact::Any };
        if !leq(have, get(vals, ds[k])) && facts.accepted.contains(fi) {
            bad.mark(fi);
            marked = true;
        }
        k += 1;
    }
    if let SsaInstr::CallDirect { callee, args, .. } = ins {
        let c = callee.0 as usize;
        if c < p.functions.len()
            && facts.accepted.contains(c)
            && !params_ok(p, c, args, vals, facts)
        {
            bad.mark(c);
            marked = true;
        }
    }
    marked
}

/// `check_function` on the normal (refined) edges of terminator `t` of function `fi`.
fn check_edges(
    f: &SsaFunction,
    fi: usize,
    t: &SsaTerm,
    defs: &[DefSite],
    vals: &[ValFact],
    bad: &mut Marks,
) -> bool {
    let mut marked = false;
    let mut arms: Vec<(u32, BlockId)> = Vec::new();
    ir::term_arms(t, &mut arms);
    let mut k = 0;
    while k < arms.len() {
        let (arm, tb) = arms[k];
        let rf = refine_arm(f, defs, vals, t, arm);
        if rf.feasible && !arm_edge_ok(f, t, arm, tb.0 as usize, &rf, vals) {
            bad.mark(fi);
            marked = true;
        }
        k += 1;
    }
    marked
}

/// `check_function` on the returns of terminator `t` of function `fi`.
fn check_term_facts(
    p: &SsaProgram,
    fi: usize,
    t: &SsaTerm,
    facts: &Facts,
    bad: &mut Marks,
) -> bool {
    let vals = &facts.vals[fi];
    let mut marked = false;
    match t {
        SsaTerm::Return(vs) => {
            let mut k = 0;
            while k < vs.len() {
                if k < facts.rets[fi].len() && !leq(get(vals, vs[k]), facts.rets[fi][k]) {
                    bad.mark(fi);
                    marked = true;
                }
                k += 1;
            }
        }
        SsaTerm::TailCallApply { .. }
        | SsaTerm::TailCallFun { .. }
        | SsaTerm::TailCallBif { .. } => {
            // The result comes from code core cannot see.
            if !all_any(&facts.rets[fi]) {
                bad.mark(fi);
                marked = true;
            }
        }
        SsaTerm::TailCallDirect { callee, args } => {
            let c = callee.0 as usize;
            if c < p.functions.len() {
                if facts.accepted.contains(c) && !params_ok(p, c, args, vals, facts) {
                    bad.mark(c);
                    marked = true;
                }
                let mut k = 0;
                while k < facts.rets[fi].len() {
                    let have = if k < facts.rets[c].len() {
                        facts.rets[c][k]
                    } else {
                        ValFact::Any
                    };
                    if !leq(have, facts.rets[fi][k]) {
                        bad.mark(fi);
                        marked = true;
                    }
                    k += 1;
                }
            }
        }
        _ => {}
    }
    marked
}

fn any_accepted_callee(p: &SsaProgram, fi: usize, facts: &Facts) -> bool {
    let n = p.functions[fi].blocks.len();
    let mut found = false;
    let mut b = 0;
    while b < n {
        if block_calls_accepted(p, &p.functions[fi].blocks[b], facts) {
            found = true;
        }
        b += 1;
    }
    found
}

/// Are all of `rets` `Any`?
fn all_any(rets: &[ValFact]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < rets.len() {
        if !matches!(rets[k], ValFact::Any) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Is `c` a function of the program whose facts are accepted?
fn accepted_callee(p: &SsaProgram, facts: &Facts, c: usize) -> bool {
    c < p.functions.len() && facts.accepted.contains(c)
}

/// Is `ins` a direct call of an accepted function of the program?
fn instr_calls_accepted(p: &SsaProgram, facts: &Facts, ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::CallDirect { callee, .. } => accepted_callee(p, facts, callee.0 as usize),
        _ => false,
    }
}

/// Does `blk` call (directly or by tail call) an accepted function of the program?
fn block_calls_accepted(p: &SsaProgram, blk: &SsaBlock, facts: &Facts) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < blk.instrs.len() {
        if instr_calls_accepted(p, facts, &blk.instrs[i]) {
            found = true;
        }
        i += 1;
    }
    if let SsaTerm::TailCallDirect { callee, .. } = &blk.term {
        if accepted_callee(p, facts, callee.0 as usize) {
            found = true;
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitwise_interval_edge_cases() {
        let c = |v: i64| ValFact::SmallInt { lo: v, hi: v };
        let r = |lo: i64, hi: i64| ValFact::SmallInt { lo, hi };

        // Exact constants including negative two's complement.
        assert_eq!(bit_binary_fact(0, c(-1), c(0xFF)), c(255));
        assert_eq!(bit_binary_fact(1, c(-1), c(0xFF)), c(-1));
        assert_eq!(bit_binary_fact(2, c(-1), c(0xFF)), c(-256));

        // Masking an unknown (possibly negative or bignum) integer with a non-negative mask.
        assert_eq!(
            bit_binary_fact(0, ValFact::Any, c(0xFFFF_FFFF)),
            r(0, 0xFFFF_FFFF)
        );
        assert_eq!(
            bit_binary_fact(0, c(0xFF), ValFact::Any),
            r(0, 0xFF)
        );
        assert_eq!(
            bit_binary_fact(0, r(-10, 10), r(0, 0xFF)),
            r(0, 0xFF)
        );
        assert_eq!(
            bit_binary_fact(0, r(-10, -1), r(-5, -1)),
            FIX_RANGE
        );

        // Non-negative bor / bxor intervals (fnv1a32 & work_loop pattern).
        assert_eq!(
            bit_binary_fact(2, r(0, 0xFFFF_FFFF), r(0, 255)),
            r(0, 0xFFFF_FFFF)
        );
        assert_eq!(
            bit_binary_fact(1, r(0, 0xFFFF_FFFF), r(4, 15)),
            r(4, 0xFFFF_FFFF)
        );
        assert_eq!(
            bit_binary_fact(2, r(-1, 5), r(0, 1)),
            FIX_RANGE
        );

        // Bitwise NOT across fixnum boundaries.
        assert_eq!(bnot_fact(c(0)), c(-1));
        assert_eq!(bnot_fact(c(-1)), c(0));
        assert_eq!(bnot_fact(c(FIX_MAX)), c(FIX_MIN));
        assert_eq!(bnot_fact(c(FIX_MIN)), c(FIX_MAX));
        assert_eq!(bnot_fact(r(0, 255)), r(-256, -1));

        // Shifts: negative operands, negative shift amounts, large shifts, fixnum overflow.
        assert_eq!(shift_fact(c(-1), c(1), false), c(-1));
        assert_eq!(shift_fact(c(-1), c(1), true), c(-2));
        assert_eq!(shift_fact(c(1), c(-1), true), c(0));
        assert_eq!(shift_fact(c(1), c(-2), false), c(4));
        assert_eq!(shift_fact(c(-1), c(60), false), c(-1));
        assert_eq!(shift_fact(c(-1), c(100), false), c(-1));
        assert_eq!(shift_fact(c(100), c(60), false), c(0));
        assert_eq!(shift_fact(c(100), c(64), false), c(0));
        assert_eq!(shift_fact(r(-5, 10), c(64), false), r(-1, 0));
        assert_eq!(shift_fact(r(0, 0xFFFF_FFFF), c(13), false), r(0, 0x7_FFFF));
        assert_eq!(shift_fact(c(FIX_MAX), c(1), true), ValFact::Any);
        assert_eq!(shift_fact(c(FIX_MIN), c(1), true), ValFact::Any);
        assert_eq!(shift_fact(c(0), c(100), true), c(0));
    }
}
