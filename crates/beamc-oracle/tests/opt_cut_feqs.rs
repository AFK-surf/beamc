//! Reverse pairs (`CutInv.feqs`, P1 r2 §4c, 12-12): a loop phi that unbox carries unboxed with
//! no fixnum fact on `f`'s term (its own CU induction, `opt/unbox.rs`) is related as
//! `f v = BoxI64(g u)`. Hand-built loop: the engine (`sim`) and the small checker (`certcheck`)
//! accept the certificate `cert_same_blocks` gives it, and reject when the relation is broken or
//! the pair is missing / malformed.

use beamc_core::certcheck::{check_ssa, CC_FORMAT};
use beamc_core::opt_verify::cut::{self, CutCert, ValExpr};
use beamc_core::opt_verify::{cert, emit, sim, VALID};
use beamc_core::ssa::{
    BlockId, CallConv, CmpOp, FuncId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType,
};

fn v(x: u32) -> ValId {
    ValId(x)
}

fn blk(id: u32, params: Vec<u32>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
    SsaBlock { id: BlockId(id), params: params.into_iter().map(v).collect(), instrs, term }
}

fn fun(blocks: Vec<SsaBlock>, val_types: Vec<ValType>) -> SsaFunction {
    SsaFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity: 1,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term],
        ret_types: vec![ValType::Term],
        blocks,
        val_types,
    }
}

fn cmp(dst: u32, a: u32, b: u32) -> SsaInstr {
    SsaInstr::Prim { dsts: vec![v(dst)], op: PrimOp::Cmp(CmpOp::EqExact), args: vec![v(a), v(b)], fail: None }
}

/// Values: a = 0 (Term arg), z = 1 (I64 0), t0 = 2 (BoxI64 z), v = 3 (loop phi, Term),
/// c = 4 (a =:= v), t1 = 5 (BoxI64 z, the back-edge value); `g` adds u = 6 (I64 phi).
const TY: [ValType; 6] = [ValType::Term, ValType::I64, ValType::Term, ValType::Term, ValType::Bool, ValType::Term];

/// `f`: the loop carries the boxed term.
fn src() -> SsaFunction {
    fun(
        vec![
            blk(0, vec![0], vec![SsaInstr::ConstSmall { dst: v(1), val: 0 }, SsaInstr::BoxI64 { dst: v(2), src: v(1) }], SsaTerm::Jump { target: BlockId(1), args: vec![v(2)] }),
            blk(
                1,
                vec![3],
                vec![cmp(4, 0, 3), SsaInstr::BoxI64 { dst: v(5), src: v(1) }],
                SsaTerm::Branch { cond: v(4), then_bb: BlockId(2), then_args: vec![], else_bb: BlockId(1), else_args: vec![v(5)] },
            ),
            blk(2, vec![], vec![], SsaTerm::Return(vec![v(3)])),
        ],
        TY.to_vec(),
    )
}

/// `g` (unbox): the loop carries `u`, re-boxed into `v` at the head; `back` is what the back
/// edge passes (`z` is right).
fn tgt(back: u32, extra: Vec<SsaInstr>) -> SsaFunction {
    let mut ty = TY.to_vec();
    ty.push(ValType::I64);
    ty.push(ValType::I64);
    let mut b0 = vec![SsaInstr::ConstSmall { dst: v(1), val: 0 }];
    b0.extend(extra);
    fun(
        vec![
            blk(0, vec![0], b0, SsaTerm::Jump { target: BlockId(1), args: vec![v(1)] }),
            blk(
                1,
                vec![6],
                vec![SsaInstr::BoxI64 { dst: v(3), src: v(6) }, cmp(4, 0, 3)],
                SsaTerm::Branch { cond: v(4), then_bb: BlockId(2), then_args: vec![], else_bb: BlockId(1), else_args: vec![v(back)] },
            ),
            blk(2, vec![], vec![], SsaTerm::Return(vec![v(3)])),
        ],
        ty,
    )
}

fn engine(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u8 {
    let s = cut::check_structure(f, g, c);
    if s != VALID {
        return s;
    }
    sim::check_paths(f, g, c)
}

fn loop_cut(c: &CutCert) -> usize {
    c.cuts.iter().position(|x| x.0 == 1).expect("loop head is a cut")
}

#[test]
fn reverse_pair_loop_phi_accepted() {
    let f = src();
    let g = tgt(1, vec![]);
    let c = cert::cert_same_blocks(&f, &g, None).expect("certificate");
    let k = loop_cut(&c);
    assert_eq!(c.inv[k].feqs, vec![(3, 6)], "reverse pair at the loop cut");
    assert!(c.inv[k].eqs.iter().all(|e| e.0 != 6), "no UnboxI64 eq for u");
    assert_eq!(engine(&f, &g, &c), VALID);
    let (e, x) = emit::emit_cert(&f, &g, &c);
    assert_eq!(e, VALID);
    let x = x.expect("emitted");
    assert!(x.contracts[k].live.contains(&6), "u listed live");
    assert!(!x.contracts[k].avail.contains(&3), "v not listed available");
    assert_eq!(check_ssa(&f, &g, &x), VALID);
}

#[test]
fn reverse_pair_rejects_wrong_back_edge() {
    // The back edge passes 1 instead of 0: `f` passes BoxI64(0), so the pair fails at the end.
    let f = src();
    let g = tgt(7, vec![SsaInstr::ConstSmall { dst: v(7), val: 1 }]);
    let c = cert::cert_same_blocks(&f, &g, None).expect("certificate");
    assert_eq!(c.inv[loop_cut(&c)].feqs, vec![(3, 6)]);
    assert_ne!(engine(&f, &g, &c), VALID);
    // The checker on its own: the certificate of the right `g`, checked against the wrong one.
    let ok = tgt(1, vec![]);
    let good = cert::cert_same_blocks(&f, &ok, None).expect("certificate");
    let (_, x) = emit::emit_cert(&f, &ok, &good);
    let x = x.expect("emitted");
    assert_ne!(check_ssa(&f, &g, &x), VALID);
}

#[test]
fn reverse_pair_required_and_well_formed() {
    let f = src();
    let g = tgt(1, vec![]);
    let c = cert::cert_same_blocks(&f, &g, None).expect("certificate");
    let k = loop_cut(&c);
    let (_, x) = emit::emit_cert(&f, &g, &c);
    let x = x.expect("emitted");

    // Without the pair, `u` has no relation: both reject.
    let mut c0 = c.clone();
    c0.inv[k].feqs.clear();
    assert_ne!(engine(&f, &g, &c0), VALID);
    let mut x0 = x.clone();
    x0.cut.inv[k].feqs.clear();
    assert_ne!(check_ssa(&f, &g, &x0), VALID);

    // The old form `u = UnboxI64(v)` with no fixnum fact: rejected (code 19 in the engine).
    let mut c1 = c0.clone();
    c1.inv[k].eqs.push((6, ValExpr::UnboxI64(3)));
    c1.inv[k].eqs.sort_by_key(|e| e.0);
    assert_ne!(engine(&f, &g, &c1), VALID);

    // Malformed: `v` listed available, `u` not listed live (format), `u` also in `eqs`, a pair
    // at the entry cut, wrong types (structure).
    let mut x2 = x.clone();
    x2.contracts[k].avail.push(3);
    x2.contracts[k].avail.sort();
    assert_eq!(check_ssa(&f, &g, &x2), CC_FORMAT);
    let mut x3 = x.clone();
    x3.contracts[k].live.retain(|u| *u != 6);
    assert_eq!(check_ssa(&f, &g, &x3), CC_FORMAT);
    let mut c4 = c.clone();
    c4.inv[k].eqs.push((6, ValExpr::Val(1)));
    c4.inv[k].eqs.sort_by_key(|e| e.0);
    assert_ne!(cut::check_structure(&f, &g, &c4), VALID);
    let mut c5 = c.clone();
    let e0 = c.cuts.iter().position(|x| x.0 == 0).expect("entry cut");
    c5.inv[e0].feqs.push((0, 1));
    assert_ne!(cut::check_structure(&f, &g, &c5), VALID);
    let mut c6 = c.clone();
    c6.inv[k].feqs = vec![(1, 6)]; // `f` value 1 is I64, not a term
    assert_ne!(cut::check_structure(&f, &g, &c6), VALID);
}
