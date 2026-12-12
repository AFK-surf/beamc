//! G3 value-layer normalization (workflow C, P1; rule list `g3-rules.md`, 12-11).
//!
//! `normalize(ar, nm, id)` maps a node of the shared arena to a canonical node of the same
//! value: two value nodes the rules prove equal map to the same id. The rules are algebraic
//! identities of the value layer only: they look at a node and its operand nodes and never at
//! `Facts` (rules that need facts belong to G4). Each rule is one `rule_sound` lemma over
//! `SsaSym/Denote` (`denote ar E (normalize id) = denote ar E id` whenever the right side is
//! defined).
//!
//! * The map is computed bottom-up by index: operands are interned before the nodes that use
//!   them, so when node `j` is processed its operands are already mapped; a rule's result is
//!   built only from mapped (normal) nodes and is normal itself, so one pass suffices.
//! * Word-layer nodes (`Imm`, `Add` … `Opaque`, read leaves) and the value leaves map to
//!   themselves; only `Op` / `Fails` nodes are rewritten.
//! * `hits[r]` counts the applications of rule `r` (`R_*` below), for the OTP hit counts.
//!
//! Rules (numbers as in `g3-rules.md` table A):
//! 4–6 (`norm_branch`) a branch on `>=`, `=/=`, `/=` is the branch on `<`, `=:=`, `==` with its
//!     arms swapped;
//! 1–3 commutativity of `Add` / `Mul` (every lane, with or without an exit; the failure node is
//!     ordered the same way) and `EqI64`: operands in increasing id order;
//! 7 `BoxI64(UnboxI64 t) = t`; 8 `UnboxI64(Int c) = I64C c`; U1 `UnboxI64(BoxI64 x) = x` (value
//!     where defined; its failure node stays for G4); U2 `Fails(UnboxI64, Int c) = false` for a
//!     small `c`;
//! 9–13 a term compare whose operands are boxed `I64` values or small-integer constants is the
//!     `I64` compare of the unboxed operands (`=:=`, `==` on integers: `EqI64`; `<`: `LtI64`);
//! 14 `FloatBox(FloatUnbox t) = t`; 15 `FloatUnbox(FloatBox x) = x`; 17 `FloatUnbox(FloatC b) =
//!     F64C b` (16 / 18, `FloatFromTerm`, wait until `instr_sym` gives that prim a node);
//! 19 `TupleGet(MakeTuple es, i) = es[i]` (`i < len`); 20 / 21 `ConsHead` / `ConsTail` of
//!     `MakeCons h t`; 22 hash-consing (`Arena::intern`, already).

// Aeneas-subset style (`AGENTS.md`): explicit comparisons instead of `Default` / `&&` chains.
#![allow(clippy::new_without_default, clippy::collapsible_if, clippy::collapsible_match, clippy::manual_range_contains)]

use super::ssa::{
    list_items, OP_ADD_I64, OP_ADD_I64_WRAP, OP_ADD_TERM, OP_BOX_I64, OP_CMP, OP_CONS_HEAD,
    OP_CONS_TAIL, OP_EQ_I64, OP_FLOAT_BOX, OP_FLOAT_UNBOX, OP_LT_I64, OP_MAKE_CONS, OP_MAKE_TUPLE, OP_MUL_I64,
    OP_MUL_I64_WRAP, OP_MUL_TERM, OP_TUPLE_GET, OP_UNBOX_I64,
};
use super::sym::{Arena, Node, NONE};
use alloc::vec::Vec;

pub const R_COMMUTE: usize = 0;
pub const R_BOX_UNBOX: usize = 1;
pub const R_UNBOX_CONST: usize = 2;
pub const R_CMP_BOXED: usize = 3;
pub const R_TUPLE_GET: usize = 4;
pub const R_CONS_HEAD: usize = 5;
pub const R_CONS_TAIL: usize = 6;
pub const R_BRANCH_NEG: usize = 7;
pub const R_FLOAT_BOX_UNBOX: usize = 8;
pub const R_FLOAT_UNBOX_BOX: usize = 9;
pub const R_FLOAT_UNBOX_CONST: usize = 10;
pub const R_UNBOX_BOX: usize = 11;
pub const R_UNBOX_CONST_OK: usize = 12;
pub const N_RULES: usize = 13;

/// Small-integer (fixnum) range of a boxed term: `-(2^59) <= c < 2^59`.
const SMALL_MIN: i64 = -(1i64 << 59);
const SMALL_END: i64 = 1i64 << 59;

/// `cmp_code` of `EqExact`, `Eq` and `Lt` (`ssa_sym::ssa::cmp_code`).
const CMP_EQ_EXACT: u16 = 0;
const CMP_EQ: u16 = 2;
const CMP_LT: u16 = 4;
const CMP_NE_EXACT: u16 = 1;
const CMP_NE: u16 = 3;
const CMP_GE: u16 = 5;

/// The normal form of every node below `map.len()`, and the rule counters.
pub struct Norm {
    pub map: Vec<u32>,
    pub hits: [u32; N_RULES],
}

impl Norm {
    pub fn new() -> Norm {
        Norm {
            map: Vec::new(),
            hits: [0; N_RULES],
        }
    }
}

fn commutes(op: u16) -> bool {
    op == OP_ADD_TERM
        || op == OP_ADD_I64
        || op == OP_ADD_I64_WRAP
        || op == OP_MUL_I64
        || op == OP_MUL_TERM
        || op == OP_MUL_I64_WRAP
        || op == OP_EQ_I64
}

/// The `I64` operand a boxed term operand stands for: `BoxI64 x` gives `x`, a small-integer
/// constant `Int c` gives `I64C c`; anything else `NONE`.
fn unboxed(ar: &mut Arena, t: u32) -> u32 {
    match ar.get(t) {
        Node::Op(op, x, b) => {
            if op == OP_BOX_I64 && b == NONE {
                x
            } else {
                NONE
            }
        }
        Node::Int(c) => ar.intern(Node::I64C(c)),
        _ => NONE,
    }
}

fn is_boxed(ar: &Arena, t: u32) -> bool {
    match ar.get(t) {
        Node::Op(op, _, b) => op == OP_BOX_I64 && b == NONE,
        _ => false,
    }
}

fn small_const(ar: &Arena, x: u32) -> bool {
    match ar.get(x) {
        Node::Int(c) => SMALL_MIN <= c && c < SMALL_END,
        _ => false,
    }
}

fn mapped(nm: &Norm, x: u32) -> u32 {
    if x == NONE || (x as usize) >= nm.map.len() {
        x
    } else {
        nm.map[x as usize]
    }
}

/// Order the operands of a commutative node.
fn ordered(op: u16, a: u32, b: u32) -> (u32, u32) {
    if commutes(op) && b != NONE && b < a {
        (b, a)
    } else {
        (a, b)
    }
}

/// The normal form of `Op(op, a, b)` whose operands are normal.
fn norm_op(ar: &mut Arena, nm: &mut Norm, op: u16, a: u32, b: u32) -> u32 {
    if op == OP_BOX_I64 && b == NONE {
        if let Node::Op(op2, t, b2) = ar.get(a) {
            if op2 == OP_UNBOX_I64 && b2 == NONE {
                nm.hits[R_BOX_UNBOX] += 1;
                return t;
            }
        }
    }
    if op == OP_UNBOX_I64 && b == NONE {
        match ar.get(a) {
            Node::Int(c) => {
                nm.hits[R_UNBOX_CONST] += 1;
                return ar.intern(Node::I64C(c));
            }
            Node::Op(op2, x, b2) => {
                // U1: where `UnboxI64(BoxI64 x)` is defined its value is `x`. Whether it is
                // defined (`BoxI64 x` small) needs a range fact: G4, not here.
                if op2 == OP_BOX_I64 && b2 == NONE {
                    nm.hits[R_UNBOX_BOX] += 1;
                    return x;
                }
            }
            _ => {}
        }
    }
    if op == OP_FLOAT_BOX && b == NONE {
        if let Node::Op(op2, t, b2) = ar.get(a) {
            if op2 == OP_FLOAT_UNBOX && b2 == NONE {
                nm.hits[R_FLOAT_BOX_UNBOX] += 1;
                return t;
            }
        }
    }
    if op == OP_FLOAT_UNBOX && b == NONE {
        match ar.get(a) {
            Node::Op(op2, x, b2) => {
                if op2 == OP_FLOAT_BOX && b2 == NONE {
                    nm.hits[R_FLOAT_UNBOX_BOX] += 1;
                    return x;
                }
            }
            Node::FloatC(bits) => {
                nm.hits[R_FLOAT_UNBOX_CONST] += 1;
                return ar.intern(Node::F64C(bits));
            }
            _ => {}
        }
    }
    if op == OP_CMP + CMP_EQ_EXACT || op == OP_CMP + CMP_EQ || op == OP_CMP + CMP_LT {
        if b != NONE && (is_boxed(ar, a) || is_boxed(ar, b)) {
            let x = unboxed(ar, a);
            let y = unboxed(ar, b);
            if x != NONE && y != NONE {
                nm.hits[R_CMP_BOXED] += 1;
                let iop = if op == OP_CMP + CMP_LT { OP_LT_I64 } else { OP_EQ_I64 };
                let (p, q) = ordered(iop, x, y);
                return ar.intern(Node::Op(iop, p, q));
            }
        }
    }
    if op == OP_TUPLE_GET {
        if let (Node::Op(op2, l, n), Node::Int(i)) = (ar.get(a), ar.get(b)) {
            if op2 == OP_MAKE_TUPLE {
                if let Node::Int(len) = ar.get(n) {
                    if 0 <= i && i < len {
                        let mut es: Vec<u32> = Vec::new();
                        if list_items(ar, l, &mut es) && (i as usize) < es.len() {
                            nm.hits[R_TUPLE_GET] += 1;
                            return es[i as usize];
                        }
                    }
                }
            }
        }
    }
    if (op == OP_CONS_HEAD || op == OP_CONS_TAIL) && b == NONE {
        if let Node::Op(op2, h, t) = ar.get(a) {
            if op2 == OP_MAKE_CONS {
                if op == OP_CONS_HEAD {
                    nm.hits[R_CONS_HEAD] += 1;
                    return h;
                }
                nm.hits[R_CONS_TAIL] += 1;
                return t;
            }
        }
    }
    let (p, q) = ordered(op, a, b);
    if p != a {
        nm.hits[R_COMMUTE] += 1;
    }
    ar.intern(Node::Op(op, p, q))
}

/// The normal form of node `j` whose operands are already in `nm.map`.
fn norm_node(ar: &mut Arena, nm: &mut Norm, j: u32) -> u32 {
    match ar.get(j) {
        Node::Op(op, a, b) => {
            let a2 = mapped(nm, a);
            let b2 = mapped(nm, b);
            norm_op(ar, nm, op, a2, b2)
        }
        Node::Fails(op, a, b) => {
            let a2 = mapped(nm, a);
            let b2 = mapped(nm, b);
            if op == OP_UNBOX_I64 && b2 == NONE && small_const(ar, a2) {
                // U2 (constant half): unboxing a small-integer constant never fails.
                nm.hits[R_UNBOX_CONST_OK] += 1;
                return ar.intern(Node::BoolC(false));
            }
            let (p, q) = ordered(op, a2, b2);
            if p != a2 {
                nm.hits[R_COMMUTE] += 1;
            }
            ar.intern(Node::Fails(op, p, q))
        }
        _ => j,
    }
}

/// The normal form of `id` (extends `nm.map` up to `id`; nodes interned meanwhile are mapped
/// when a later call reaches them).
pub fn normalize(ar: &mut Arena, nm: &mut Norm, id: u32) -> u32 {
    if id == NONE || ar.overflow {
        return id;
    }
    while nm.map.len() <= id as usize {
        let j = nm.map.len() as u32;
        let r = norm_node(ar, nm, j);
        nm.map.push(r);
    }
    nm.map[id as usize]
}

/// Rules 4–6: a branch on a negated term compare is the branch on the compare with its arms
/// swapped: `Branch(Cmp Ge a b, T, E) = Branch(Cmp Lt a b, E, T)`, `NeExact` → `EqExact`,
/// `Ne` → `Eq`. Returns the normal condition and whether the arms swap. `cond` is normalized
/// first.
pub fn norm_branch(ar: &mut Arena, nm: &mut Norm, cond: u32) -> (u32, bool) {
    let c = normalize(ar, nm, cond);
    if c == NONE || ar.overflow {
        return (c, false);
    }
    if let Node::Op(op, a, b) = ar.get(c) {
        let pos = if op == OP_CMP + CMP_GE {
            OP_CMP + CMP_LT
        } else if op == OP_CMP + CMP_NE_EXACT {
            OP_CMP + CMP_EQ_EXACT
        } else if op == OP_CMP + CMP_NE {
            OP_CMP + CMP_EQ
        } else {
            0
        };
        if pos != 0 {
            nm.hits[R_BRANCH_NEG] += 1;
            let n = ar.intern(Node::Op(pos, a, b));
            let n2 = normalize(ar, nm, n);
            return (n2, true);
        }
    }
    (c, false)
}

#[cfg(test)]
mod tests {
    use super::super::ssa::list;
    use super::*;

    fn op(ar: &mut Arena, o: u16, a: u32, b: u32) -> u32 {
        ar.intern(Node::Op(o, a, b))
    }

    #[test]
    fn r1_3_commutative_and_fails_ordered() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let x = ar.val(1);
        let y = ar.val(2);
        let codes = [
            OP_ADD_TERM,
            OP_ADD_I64,
            OP_ADD_I64_WRAP,
            OP_MUL_I64,
            OP_MUL_TERM,
            OP_MUL_I64_WRAP,
            OP_EQ_I64,
        ];
        let mut k = 0;
        while k < codes.len() {
            let xy = op(&mut ar, codes[k], x, y);
            let yx = op(&mut ar, codes[k], y, x);
            let n1 = normalize(&mut ar, &mut nm, xy);
            let n2 = normalize(&mut ar, &mut nm, yx);
            assert_eq!(n1, n2);
            let f1 = ar.intern(Node::Fails(codes[k], x, y));
            let f2 = ar.intern(Node::Fails(codes[k], y, x));
            assert_eq!(normalize(&mut ar, &mut nm, f1), normalize(&mut ar, &mut nm, f2));
            k += 1;
        }
        // Not commutative: SUB, LT.
        let s1 = op(&mut ar, OP_LT_I64, x, y);
        let s2 = op(&mut ar, OP_LT_I64, y, x);
        assert_ne!(normalize(&mut ar, &mut nm, s1), normalize(&mut ar, &mut nm, s2));
        assert!(nm.hits[R_COMMUTE] > 0);
    }

    #[test]
    fn r7_box_of_unbox() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let t = ar.val(3);
        let u = op(&mut ar, OP_UNBOX_I64, t, NONE);
        let bx = op(&mut ar, OP_BOX_I64, u, NONE);
        assert_eq!(normalize(&mut ar, &mut nm, bx), t);
        // U1: the other order's value is `x`; its failure node stays (G4 decides it).
        let x = ar.val(4);
        let b2 = op(&mut ar, OP_BOX_I64, x, NONE);
        let u2 = op(&mut ar, OP_UNBOX_I64, b2, NONE);
        assert_eq!(normalize(&mut ar, &mut nm, u2), x);
        let f2 = ar.intern(Node::Fails(OP_UNBOX_I64, b2, NONE));
        assert_eq!(normalize(&mut ar, &mut nm, f2), f2);
        assert_eq!(nm.hits[R_BOX_UNBOX], 1);
        assert_eq!(nm.hits[R_UNBOX_BOX], 1);
    }

    #[test]
    fn r8_unbox_const() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let c = ar.intern(Node::Int(42));
        let u = op(&mut ar, OP_UNBOX_I64, c, NONE);
        let want = ar.intern(Node::I64C(42));
        assert_eq!(normalize(&mut ar, &mut nm, u), want);
        // U2: its failure node is `false`; outside the small range it stays.
        let f = ar.intern(Node::Fails(OP_UNBOX_I64, c, NONE));
        let no = ar.intern(Node::BoolC(false));
        assert_eq!(normalize(&mut ar, &mut nm, f), no);
        let big = ar.intern(Node::Int(1i64 << 59));
        let fb = ar.intern(Node::Fails(OP_UNBOX_I64, big, NONE));
        assert_eq!(normalize(&mut ar, &mut nm, fb), fb);
    }

    #[test]
    fn r9_13_cmp_of_boxed() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let x = ar.val(1);
        let y = ar.val(2);
        let bx = op(&mut ar, OP_BOX_I64, x, NONE);
        let by = op(&mut ar, OP_BOX_I64, y, NONE);
        let eqx = op(&mut ar, OP_CMP + CMP_EQ_EXACT, bx, by);
        let eqi = op(&mut ar, OP_EQ_I64, x, y);
        assert_eq!(normalize(&mut ar, &mut nm, eqx), normalize(&mut ar, &mut nm, eqi));
        let eq = op(&mut ar, OP_CMP + CMP_EQ, by, bx);
        assert_eq!(normalize(&mut ar, &mut nm, eq), normalize(&mut ar, &mut nm, eqi));
        let lt = op(&mut ar, OP_CMP + CMP_LT, bx, by);
        let lti = op(&mut ar, OP_LT_I64, x, y);
        assert_eq!(normalize(&mut ar, &mut nm, lt), normalize(&mut ar, &mut nm, lti));
        // A small constant on one side.
        let c = ar.intern(Node::Int(7));
        let ltc = op(&mut ar, OP_CMP + CMP_LT, bx, c);
        let c64 = ar.intern(Node::I64C(7));
        let ltci = op(&mut ar, OP_LT_I64, x, c64);
        assert_eq!(normalize(&mut ar, &mut nm, ltc), normalize(&mut ar, &mut nm, ltci));
        // No boxed operand: unchanged (two constants are G4's or folding's business).
        let t = ar.val(9);
        let plain = op(&mut ar, OP_CMP + CMP_LT, t, c);
        assert_eq!(normalize(&mut ar, &mut nm, plain), plain);
        // `/=` and `>=` are not rewritten here.
        let ne = op(&mut ar, OP_CMP + 1, bx, by);
        assert_eq!(normalize(&mut ar, &mut nm, ne), ne);
    }

    #[test]
    fn r19_tuple_get_of_make_tuple() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let a = ar.val(1);
        let b = ar.val(2);
        let l = list(&mut ar, &[a, b]);
        let n = ar.intern(Node::Int(2));
        let t = op(&mut ar, OP_MAKE_TUPLE, l, n);
        let i1 = ar.intern(Node::Int(1));
        let g = op(&mut ar, OP_TUPLE_GET, t, i1);
        assert_eq!(normalize(&mut ar, &mut nm, g), b);
        let i2 = ar.intern(Node::Int(2));
        let g2 = op(&mut ar, OP_TUPLE_GET, t, i2);
        assert_eq!(normalize(&mut ar, &mut nm, g2), g2);
    }

    #[test]
    fn r20_21_cons() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let h = ar.val(1);
        let t = ar.val(2);
        let c = op(&mut ar, OP_MAKE_CONS, h, t);
        let hd = op(&mut ar, OP_CONS_HEAD, c, NONE);
        let tl = op(&mut ar, OP_CONS_TAIL, c, NONE);
        assert_eq!(normalize(&mut ar, &mut nm, hd), h);
        assert_eq!(normalize(&mut ar, &mut nm, tl), t);
    }

    #[test]
    fn r4_6_branch_on_negated_compare() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let a = ar.val(1);
        let b = ar.val(2);
        let ge = op(&mut ar, OP_CMP + CMP_GE, a, b);
        let lt = op(&mut ar, OP_CMP + CMP_LT, a, b);
        assert_eq!(norm_branch(&mut ar, &mut nm, ge), (lt, true));
        assert_eq!(norm_branch(&mut ar, &mut nm, lt), (lt, false));
        let ne = op(&mut ar, OP_CMP + CMP_NE_EXACT, a, b);
        let eq = op(&mut ar, OP_CMP + CMP_EQ_EXACT, a, b);
        assert_eq!(norm_branch(&mut ar, &mut nm, ne), (eq, true));
        let ne2 = op(&mut ar, OP_CMP + CMP_NE, a, b);
        let eq2 = op(&mut ar, OP_CMP + CMP_EQ, a, b);
        assert_eq!(norm_branch(&mut ar, &mut nm, ne2), (eq2, true));
        // Ge of boxed operands: swap, then the boxed-compare rule.
        let bx = op(&mut ar, OP_BOX_I64, a, NONE);
        let by = op(&mut ar, OP_BOX_I64, b, NONE);
        let geb = op(&mut ar, OP_CMP + CMP_GE, bx, by);
        let lti = op(&mut ar, OP_LT_I64, a, b);
        assert_eq!(norm_branch(&mut ar, &mut nm, geb), (lti, true));
    }

    #[test]
    fn nested_rewrites_compose() {
        // Add(TupleGet(MakeTuple [y, x], 1), y) and Add(y, x) are equal.
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let x = ar.val(1);
        let y = ar.val(2);
        let l = list(&mut ar, &[y, x]);
        let n = ar.intern(Node::Int(2));
        let t = op(&mut ar, OP_MAKE_TUPLE, l, n);
        let i1 = ar.intern(Node::Int(1));
        let g = op(&mut ar, OP_TUPLE_GET, t, i1);
        let s1 = op(&mut ar, OP_ADD_TERM, g, y);
        let s2 = op(&mut ar, OP_ADD_TERM, y, x);
        assert_eq!(normalize(&mut ar, &mut nm, s1), normalize(&mut ar, &mut nm, s2));
    }

    #[test]
    fn r14_15_17_float_box_unbox() {
        let mut ar = Arena::new();
        let mut nm = Norm::new();
        let t = ar.intern(Node::Val(1));
        let x = ar.intern(Node::Val(2));
        let u = op(&mut ar, OP_FLOAT_UNBOX, t, NONE);
        let bx = op(&mut ar, OP_FLOAT_BOX, u, NONE);
        assert_eq!(normalize(&mut ar, &mut nm, bx), t);
        let b2 = op(&mut ar, OP_FLOAT_BOX, x, NONE);
        let u2 = op(&mut ar, OP_FLOAT_UNBOX, b2, NONE);
        assert_eq!(normalize(&mut ar, &mut nm, u2), x);
        let c = ar.intern(Node::FloatC(0x4000_0000_0000_0000));
        let u3 = op(&mut ar, OP_FLOAT_UNBOX, c, NONE);
        let want = ar.intern(Node::F64C(0x4000_0000_0000_0000));
        assert_eq!(normalize(&mut ar, &mut nm, u3), want);
        assert_eq!(nm.hits[R_FLOAT_BOX_UNBOX], 1);
        assert_eq!(nm.hits[R_FLOAT_UNBOX_BOX], 1);
        assert_eq!(nm.hits[R_FLOAT_UNBOX_CONST], 1);
    }
}

#[cfg(test)]
mod bif_code_tests {
    use super::super::ssa::{bif_code, OP_BIF, OP_CMP};
    use crate::ssa::InlineBif as B;

    #[test]
    fn bif_call_key_pairs_call_and_inline_form() {
        use super::super::ssa::bif_call_key;
        use crate::ssa::{BlockId, PrimOp, SsaInstr, ValId};
        let call = SsaInstr::CallBif { dst: ValId(5), mod_atom: 1, fun_atom: 2, args: alloc::vec![ValId(3), ValId(4)], exc: Some(BlockId(7)) };
        let prim = SsaInstr::Prim {
            dsts: alloc::vec![ValId(6)],
            op: PrimOp::Bif { bif: B::Band, mod_atom: 1, fun_atom: 2 },
            args: alloc::vec![ValId(3), ValId(4)],
            fail: Some(BlockId(7)),
        };
        assert_eq!(bif_call_key(&call), bif_call_key(&prim));
        assert!(bif_call_key(&call).is_some());
        let other = SsaInstr::Prim {
            dsts: alloc::vec![ValId(6)],
            op: PrimOp::Bif { bif: B::Band, mod_atom: 1, fun_atom: 2 },
            args: alloc::vec![ValId(3), ValId(4)],
            fail: None,
        };
        assert_ne!(bif_call_key(&call), bif_call_key(&other));
    }

    #[test]
    fn bif_codes_distinct_and_in_segment() {
        let all = [
            B::Band, B::Bor, B::Bxor, B::Bnot, B::Bsl, B::Bsr, B::Div, B::Rem, B::Element,
            B::Hd, B::Tl, B::TupleSize, B::ByteSize, B::BitSize, B::Trunc, B::MathSqrt,
        ];
        const _: () = assert!(OP_CMP + 100 <= OP_BIF);
        let mut i = 0;
        while i < all.len() {
            assert_eq!(bif_code(all[i]) as usize, i);
            assert!(OP_BIF + bif_code(all[i]) < OP_BIF + 100);
            i += 1;
        }
    }
}
