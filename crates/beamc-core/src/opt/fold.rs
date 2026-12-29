//! SCCP application on verified facts: local fact re-derivation (meet with transfer),
//! branch pruning, overflow-edge elimination, constant materialisation; plus fact-guarded
//! peepholes: `UnboxI64(BoxI64 x) -> x`, `BoxI64(UnboxI64 t) -> t`, Term arithmetic and
//! comparisons on boxed operands -> unboxed `I64`, `TupleGet(MakeTuple ..)` and
//! `ConsHead/ConsTail(MakeCons ..)` forwarding (local SROA), and the float box/unbox
//! cancellations `FloatUnbox(FloatBox x) -> x`, `FloatBox(FloatUnbox t) -> t`,
//! `FloatFromTerm(FloatBox x) -> x`, `FloatUnbox(float literal) -> ConstFloatBits`.
//! `CallBif`s of BIFs with an inline machine-code fast path (`erlang:element/2`,
//! `tuple_size/1`, `hd/1`, `tl/1`, `byte_size/1`, `bit_size/1`, `math:sqrt/1`) become
//! `PrimOp::Bif` with the same operands, result and exception edge (`exc` -> `fail`).

use super::cfg::{self, DefSite};
use super::facts::{self, Facts};
use super::ir;
use super::rewrite;
use crate::ssa::{BlockId, CmpOp, FloatOp, InlineBif, LitNode, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use crate::witness::ValFact;
use alloc::string::String;
use alloc::vec::Vec;

/// Greatest lower bound when both facts are sound for the same value.
pub fn meet(a: ValFact, b: ValFact) -> ValFact {
    facts::meet(a, b)
}

/// One RPO sweep: every fact becomes `meet(old, transfer(current facts))`; non-entry
/// block params become `meet(old, join of feasible incoming edge facts)`. Sound because
/// all current facts are sound (they are verified or derived by the trusted transfer).
pub fn rederive(p: &SsaProgram, fi: usize, fx: &mut Facts) {
    let f = &p.functions[fi];
    let g = cfg::build(f);
    let defs = cfg::def_sites(f);
    let edges = rewrite::in_edges(f);
    let mut out: Vec<ValFact> = Vec::new();
    let mut ds: Vec<ValId> = Vec::new();
    let mut r = 0;
    while r < g.rpo.len() {
        let b = g.rpo[r] as usize;
        let blk = &f.blocks[b];
        if b != 0 {
            let mut k = 0;
            while k < blk.params.len() {
                let mut acc: Option<ValFact> = None;
                let es = &edges[b];
                let mut e = 0;
                while e < es.len() {
                    let (pred, arm) = es[e];
                    if g.reachable(pred as usize) {
                        if let Some(a) = rewrite::edge_arg(f, pred, arm, k) {
                            let af = edge_fact(f, &defs, &fx.vals[fi], pred, arm, a);
                            if let Some(x) = af {
                                acc = Some(match acc {
                                    None => x,
                                    Some(y) => facts::join(x, y),
                                });
                            }
                        }
                    }
                    e += 1;
                }
                if let Some(x) = acc {
                    let pv = blk.params[k].0 as usize;
                    fx.vals[fi][pv] = meet(fx.vals[fi][pv], x);
                }
                k += 1;
            }
        }
        let mut i = 0;
        while i < blk.instrs.len() {
            out.resize(0, ValFact::Any);
            ds.resize(0, ValId(0));
            facts::transfer(f, &p.literals, &blk.instrs[i], &fx.vals[fi], &fx.rets, &mut out);
            ir::instr_defs(&blk.instrs[i], &mut ds);
            let mut k = 0;
            while k < ds.len() && k < out.len() {
                let d = ds[k].0 as usize;
                fx.vals[fi][d] = meet(fx.vals[fi][d], out[k]);
                k += 1;
            }
            i += 1;
        }
        r += 1;
    }
}

/// Fact of `arg` along edge `(pred, arm)`; `None` when the edge is infeasible.
fn edge_fact(f: &SsaFunction, defs: &[DefSite], vals: &[ValFact], pred: u32, arm: u32, arg: ValId) -> Option<ValFact> {
    let r = facts::refine_arm(f, defs, vals, &f.blocks[pred as usize].term, arm);
    if r.feasible {
        Some(facts::edge_arg_fact(&r, vals, arg))
    } else {
        None
    }
}

fn ty(f: &SsaFunction, v: ValId) -> ValType {
    f.val_types[v.0 as usize]
}

fn is_int(fx: &Facts, fi: usize, v: ValId) -> bool {
    facts::int_range(fx.val(fi, v)).is_some()
}

fn arith_op(i: &SsaInstr) -> u8 {
    match i {
        SsaInstr::Add { .. } => 0,
        SsaInstr::Sub { .. } => 1,
        _ => 2,
    }
}

/// Fold one function with its facts. When `exec` is given, blocks proven
/// non-executable by the verified certificate are replaced by `Unreachable`.
pub fn fold_function(p: &mut SsaProgram, fi: usize, fx: &mut Facts, use_exec: bool) {
    rederive(p, fi, fx);
    let defs = cfg::def_sites(&p.functions[fi]);
    let nb = p.functions[fi].blocks.len();
    let mut b = 0;
    while b < nb {
        if use_exec && !fx.exec[fi].contains(b) {
            let blk = &mut p.functions[fi].blocks[b];
            blk.instrs = Vec::new();
            blk.term = SsaTerm::Unreachable;
        } else {
            let ni = p.functions[fi].blocks[b].instrs.len();
            let mut i = 0;
            while i < ni {
                let mut ins = p.functions[fi].blocks[b].instrs[i].clone();
                if let Some(bif) = inline_bif(&p.atom_table, &ins) {
                    p.functions[fi].blocks[b].instrs[i] = bif.clone();
                    ins = bif;
                }
                let new = fold_instr(&p.functions[fi], fi, fx, &ins);
                if let Some(n) = new {
                    p.functions[fi].blocks[b].instrs[i] = n;
                }
                i += 1;
            }
            let t = p.functions[fi].blocks[b].term.clone();
            let nt = prune_term(&p.functions[fi], &defs, &fx.vals[fi], &t);
            if let Some(x) = nt {
                p.functions[fi].blocks[b].term = x;
            }
        }
        b += 1;
    }
    fold_dom_branches(&mut p.functions[fi]);
}

fn atom_is(atoms: &[String], id: u32, name: &str) -> bool {
    match atoms.get(id as usize) {
        Some(atom) => atom == name,
        None => false,
    }
}

fn erlang_binary_bif(atoms: &[String], atom: u32) -> Option<InlineBif> {
    if atom_is(atoms, atom, "element") {
        Some(InlineBif::Element)
    } else if atom_is(atoms, atom, "rem") {
        Some(InlineBif::Rem)
    } else if atom_is(atoms, atom, "div") {
        Some(InlineBif::Div)
    } else if atom_is(atoms, atom, "band") {
        Some(InlineBif::Band)
    } else if atom_is(atoms, atom, "bor") {
        Some(InlineBif::Bor)
    } else if atom_is(atoms, atom, "bxor") {
        Some(InlineBif::Bxor)
    } else if atom_is(atoms, atom, "bsl") {
        Some(InlineBif::Bsl)
    } else if atom_is(atoms, atom, "bsr") {
        Some(InlineBif::Bsr)
    } else {
        None
    }
}

fn erlang_unary_bif(atoms: &[String], atom: u32) -> Option<InlineBif> {
    if atom_is(atoms, atom, "bnot") {
        Some(InlineBif::Bnot)
    } else if atom_is(atoms, atom, "tuple_size") {
        Some(InlineBif::TupleSize)
    } else if atom_is(atoms, atom, "hd") {
        Some(InlineBif::Hd)
    } else if atom_is(atoms, atom, "tl") {
        Some(InlineBif::Tl)
    } else if atom_is(atoms, atom, "byte_size") {
        Some(InlineBif::ByteSize)
    } else if atom_is(atoms, atom, "bit_size") {
        Some(InlineBif::BitSize)
    } else if atom_is(atoms, atom, "trunc") {
        Some(InlineBif::Trunc)
    } else {
        None
    }
}

/// The `InlineBif` of `mod_atom:fun_atom/arity`, if any.
pub fn inline_bif_of(atoms: &[String], mod_atom: u32, fun_atom: u32, arity: usize) -> Option<InlineBif> {
    if atom_is(atoms, mod_atom, "erlang") {
        match arity {
            1 => erlang_unary_bif(atoms, fun_atom),
            2 => erlang_binary_bif(atoms, fun_atom),
            _ => None,
        }
    } else if arity == 1 && atom_is(atoms, mod_atom, "math") && atom_is(atoms, fun_atom, "sqrt") {
        Some(InlineBif::MathSqrt)
    } else {
        None
    }
}

/// `CallBif` of an `InlineBif` -> `PrimOp::Bif` (same operands, result and exception edge).
#[allow(clippy::manual_map)] // explicit `match` (Aeneas subset)
fn inline_bif(atoms: &[String], ins: &SsaInstr) -> Option<SsaInstr> {
    match ins {
        SsaInstr::CallBif {
            dst,
            mod_atom,
            fun_atom,
            args,
            exc,
        } => match inline_bif_of(atoms, *mod_atom, *fun_atom, args.len()) {
            Some(bif) => {
                let mut dsts = Vec::with_capacity(1);
                dsts.push(*dst);
                Some(SsaInstr::Prim {
                    dsts,
                    op: PrimOp::Bif {
                        bif,
                        mod_atom: *mod_atom,
                        fun_atom: *fun_atom,
                    },
                    args: args.clone(),
                    fail: *exc,
                })
            }
            None => None,
        },
        _ => None,
    }
}

fn arm_arguments(t: &SsaTerm, arm: u32) -> Vec<ValId> {
    match ir::arm_args(t, arm) {
        Some(args) => args.clone(),
        None => Vec::new(),
    }
}

fn branch_cond(t: &SsaTerm) -> Option<ValId> {
    match t {
        SsaTerm::Branch { cond, .. } => Some(*cond),
        _ => None,
    }
}

fn branch_targets(t: &SsaTerm) -> Option<(ValId, BlockId, BlockId)> {
    match t {
        SsaTerm::Branch {
            cond,
            then_bb,
            else_bb,
            ..
        } => Some((*cond, *then_bb, *else_bb)),
        _ => None,
    }
}

fn fold_branch_term(t: &SsaTerm, truth: bool) -> SsaTerm {
    match t {
        SsaTerm::Branch {
            then_bb,
            then_args,
            else_bb,
            else_args,
            ..
        } => {
            if truth {
                SsaTerm::Jump {
                    target: *then_bb,
                    args: then_args.clone(),
                }
            } else {
                SsaTerm::Jump {
                    target: *else_bb,
                    args: else_args.clone(),
                }
            }
        }
        _ => SsaTerm::Unreachable,
    }
}

/// Fold `Branch { cond, .. }` whose condition is already decided by a dominating
/// single-predecessor arm of an earlier `Branch` on the exact same SSA value (e.g.
/// after GVN merges repeated `TypeTest::Float(X)` guards across peeled loop iterations).
pub fn fold_dom_branches(f: &mut SsaFunction) -> u32 {
    let nv = f.val_types.len();
    let nb = f.blocks.len();
    let mut bcount: Vec<u32> = Vec::new();
    bcount.resize(nv, 0);
    let mut any_multi = false;
    let mut b = 0;
    while b < nb {
        if let Some(cond) = branch_cond(&f.blocks[b].term) {
            let ci = cond.0 as usize;
            if ci < nv {
                let c = bcount[ci] + 1;
                bcount[ci] = c;
                any_multi = any_multi || c >= 2;
            }
        }
        b += 1;
    }
    if !any_multi {
        return 0;
    }
    let g = cfg::build(f);
    let preds = rewrite::pred_counts(f);
    // `(cond, pred_block, arm_block, truth)` where `arm_block` has `pred_block` as its
    // sole predecessor (`preds[arm_block] == 1 && arm_block != 0`).
    let mut known: Vec<(ValId, usize, usize, bool)> = Vec::new();
    b = 0;
    while b < nb {
        if g.reachable(b) {
            if let Some((cond, then_bb, else_bb)) = branch_targets(&f.blocks[b].term) {
                let ci = cond.0 as usize;
                if ci < nv && bcount[ci] >= 2 && then_bb.0 != else_bb.0 {
                    let tb = then_bb.0 as usize;
                    let eb = else_bb.0 as usize;
                    if tb != 0 && tb < nb && preds[tb] == 1 {
                        known.push((cond, b, tb, true));
                    }
                    if eb != 0 && eb < nb && preds[eb] == 1 {
                        known.push((cond, b, eb, false));
                    }
                }
            }
        }
        b += 1;
    }
    if known.is_empty() {
        return 0;
    }
    let mut folded: u32 = 0;
    b = 0;
    while b < nb {
        if g.reachable(b) {
            if let Some(cond) = branch_cond(&f.blocks[b].term) {
                let mut decided: Option<bool> = None;
                let mut k = 0;
                while k < known.len() && decided.is_none() {
                    let (kc, kp, karm, ktruth) = known[k];
                    if kc == cond && kp != b && g.dominates(karm, b) {
                        decided = Some(ktruth);
                    }
                    k += 1;
                }
                if let Some(truth) = decided {
                    let replacement = fold_branch_term(&f.blocks[b].term, truth);
                    f.blocks[b].term = replacement;
                    folded += 1;
                }
            }
        }
        b += 1;
    }
    folded
}

/// Drop infeasible edges of a `Branch` / `Switch`; collapse to `Jump` when one remains.
fn prune_term(f: &SsaFunction, defs: &[DefSite], vals: &[ValFact], t: &SsaTerm) -> Option<SsaTerm> {
    let mut arms: Vec<(u32, BlockId)> = Vec::new();
    ir::term_arms(t, &mut arms);
    if arms.len() < 2 {
        return None;
    }
    let mut feas: Vec<bool> = Vec::with_capacity(arms.len());
    let mut nfeas = 0;
    let mut k = 0;
    while k < arms.len() {
        let ok = facts::refine_arm(f, defs, vals, t, arms[k].0).feasible;
        feas.push(ok);
        if ok {
            nfeas += 1;
        }
        k += 1;
    }
    if nfeas == arms.len() {
        return None;
    }
    if nfeas == 0 {
        return Some(SsaTerm::Unreachable);
    }
    if nfeas == 1 {
        k = 0;
        while !feas[k] {
            k += 1;
        }
        let (arm, target) = arms[k];
        return Some(SsaTerm::Jump { target, args: arm_arguments(t, arm) });
    }
    // Several feasible switch cases remain: drop the infeasible ones (default stays).
    match t {
        SsaTerm::Switch { val, kind, cases, default, default_args } => {
            let mut nc = Vec::with_capacity(cases.len());
            let mut c = 0;
            while c < cases.len() {
                let mut q = 0;
                let mut keep = true;
                while q < arms.len() {
                    if arms[q].0 == ir::ARM_CASE0 + c as u32 && !feas[q] {
                        keep = false;
                    }
                    q += 1;
                }
                if keep {
                    nc.push(cases[c].clone());
                }
                c += 1;
            }
            Some(SsaTerm::Switch { val: *val, kind: *kind, cases: nc, default: *default, default_args: default_args.clone() })
        }
        _ => None,
    }
}

fn fold_instr(f: &SsaFunction, fi: usize, fx: &Facts, ins: &SsaInstr) -> Option<SsaInstr> {
    match without_overflow(fi, fx, ins) {
        Some(cur) => match materialize_constant(f, fi, fx, &cur) {
            Some(constant) => Some(constant),
            None => Some(cur),
        },
        None => materialize_constant(f, fi, fx, ins),
    }
}

fn without_overflow(fi: usize, fx: &Facts, ins: &SsaInstr) -> Option<SsaInstr> {
    let (lhs, rhs) = match ins {
        SsaInstr::Add { lhs, rhs, overflow: Some(_), .. }
        | SsaInstr::Sub { lhs, rhs, overflow: Some(_), .. }
        | SsaInstr::Mul { lhs, rhs, overflow: Some(_), .. } => (*lhs, *rhs),
        _ => return None,
    };
    if facts::arith_proven_small(arith_op(ins), fx.val(fi, lhs), fx.val(fi, rhs)).is_some() {
        match ins {
            SsaInstr::Add { dst, .. } => Some(SsaInstr::Add {
                dst: *dst,
                lhs,
                rhs,
                overflow: None,
            }),
            SsaInstr::Sub { dst, .. } => Some(SsaInstr::Sub {
                dst: *dst,
                lhs,
                rhs,
                overflow: None,
            }),
            SsaInstr::Mul { dst, .. } => Some(SsaInstr::Mul {
                dst: *dst,
                lhs,
                rhs,
                overflow: None,
            }),
            _ => None,
        }
    } else {
        None
    }
}

// Constant materialisation for non-raising instructions with singleton facts.
fn materialize_constant(
    f: &SsaFunction,
    fi: usize,
    fx: &Facts,
    ins: &SsaInstr,
) -> Option<SsaInstr> {
    let (dst, can_fold) = match ins {
        SsaInstr::Add {
            dst,
            lhs,
            rhs,
            overflow: None,
        }
        | SsaInstr::Sub {
            dst,
            lhs,
            rhs,
            overflow: None,
        }
        | SsaInstr::Mul {
            dst,
            lhs,
            rhs,
            overflow: None,
        } => (
            Some(*dst),
            matches!(ty(f, *dst), ValType::I64) || (is_int(fx, fi, *lhs) && is_int(fx, fi, *rhs)),
        ),
        SsaInstr::BoxI64 { dst, .. }
        | SsaInstr::CmpEq { dst, .. }
        | SsaInstr::CmpLt { dst, .. } => (Some(*dst), true),
        SsaInstr::UnboxI64 { dst, src, .. } => (Some(*dst), is_int(fx, fi, *src)),
        _ => (None, false),
    };
    if can_fold {
        if let Some(d) = dst {
            let df = fx.val(fi, d);
            let t = ty(f, d);
            if let Some(v) = facts::singleton_int(df) {
                if matches!(t, ValType::Term | ValType::I64) {
                    return Some(SsaInstr::ConstSmall { dst: d, val: v });
                }
            }
            if let ValFact::Atom { id } = df {
                if matches!(t, ValType::Term) {
                    return Some(SsaInstr::ConstAtom {
                        dst: d,
                        atom_id: id,
                    });
                }
            }
        }
    }
    None
}

/// Local knowledge about how a value was produced (for peepholes).
#[derive(Debug, Clone, PartialEq, Eq)]
enum Origin {
    Unknown,
    Boxed(ValId),
    SmallTerm(i64),
    Unboxed(ValId),
    Tuple(Vec<ValId>),
    Cons(ValId, ValId),
    /// `Term` = `FloatBox(x)` (`x: F64`).
    FloatBoxed(ValId),
    /// `F64` = `FloatUnbox(t)`: `t` is a boxed float.
    FloatUnboxed(ValId),
    /// `Term` float literal with these IEEE-754 bits.
    FloatLit(u64),
    /// `F64` constant with these IEEE-754 bits.
    FloatConst(u64),
}

fn origin(o: &[Origin], v: ValId) -> Origin {
    let i = v.0 as usize;
    if i < o.len() {
        o[i].clone()
    } else {
        Origin::Unknown
    }
}

fn set_origin(o: &mut Vec<Origin>, v: ValId, x: Origin) {
    let i = v.0 as usize;
    if i >= o.len() {
        o.resize(i + 1, Origin::Unknown);
    }
    o[i] = x;
}

fn subst1(s: &[ValId], v: ValId) -> ValId {
    let mut cur = v;
    let mut steps = 0;
    while (cur.0 as usize) < s.len() && s[cur.0 as usize] != cur && steps < s.len() {
        cur = s[cur.0 as usize];
        steps += 1;
    }
    cur
}

/// Integer (`I64`) operand for a Term value known to be a boxed integer, materialising
/// a constant if needed. Returns `None` when unknown.
fn int_operand(
    f: &mut SsaFunction,
    fx: &mut Facts,
    fi: usize,
    o: &mut Vec<Origin>,
    out: &mut Vec<SsaInstr>,
    v: ValId,
) -> Option<ValId> {
    match origin(o, v) {
        Origin::Boxed(x) => Some(x),
        Origin::SmallTerm(c) => {
            let nv = rewrite::new_val(f, fx, fi, ValType::I64, ValFact::SmallInt { lo: c, hi: c });
            out.push(SsaInstr::ConstSmall { dst: nv, val: c });
            set_origin(o, nv, Origin::Unknown);
            Some(nv)
        }
        _ => None,
    }
}

struct PeepholeState {
    subst: Vec<ValId>,
    origins: Vec<Origin>,
}

fn arith_origin_available(origin: Origin) -> bool {
    match origin {
        Origin::Unknown | Origin::Unboxed(_) | Origin::Tuple(_) | Origin::Cons(_, _) => false,
        _ => true,
    }
}

#[inline]
fn peephole_instr(
    f: &mut SsaFunction,
    fx: &mut Facts,
    fi: usize,
    lits: &[LitNode],
    mut ins: SsaInstr,
    state: &mut PeepholeState,
    out: &mut Vec<SsaInstr>,
) {
    let PeepholeState { subst, origins: o } = state;
    ir::instr_subst_uses(&mut ins, subst);
    let mut keep = true;
    match &ins {
        SsaInstr::ConstSmall { dst, val } => {
            if ty(f, *dst) == ValType::Term {
                set_origin(o, *dst, Origin::SmallTerm(*val));
            }
        }
        SsaInstr::BoxI64 { dst, src } => match origin(o, *src) {
            Origin::Unboxed(t) => {
                subst_set(subst, *dst, t);
                keep = false;
            }
            _ => set_origin(o, *dst, Origin::Boxed(*src)),
        },
        SsaInstr::UnboxI64 { dst, src, .. } => match origin(o, *src) {
            Origin::Boxed(x) => {
                if is_int(fx, fi, x) {
                    subst_set(subst, *dst, x);
                    keep = false;
                } else {
                    set_origin(o, *dst, Origin::Unboxed(*src));
                }
            }
            Origin::SmallTerm(c) => {
                ins = SsaInstr::ConstSmall { dst: *dst, val: c };
            }
            _ => set_origin(o, *dst, Origin::Unboxed(*src)),
        },
        SsaInstr::Add {
            dst,
            lhs,
            rhs,
            overflow: None,
        }
        | SsaInstr::Sub {
            dst,
            lhs,
            rhs,
            overflow: None,
        }
        | SsaInstr::Mul {
            dst,
            lhs,
            rhs,
            overflow: None,
        } => {
            let op = arith_op(&ins);
            let (d, l, rr) = (*dst, *lhs, *rhs);
            if ty(f, d) == ValType::Term && is_int(fx, fi, l) && is_int(fx, fi, rr) {
                let lf = fx.val(fi, l);
                let rf = fx.val(fi, rr);
                let fits = match (facts::int_range(lf), facts::int_range(rf)) {
                    (Some(a), Some(c)) => facts::arith_interval(op, a, c).is_some(),
                    _ => false,
                };
                let lo = origin(o, l);
                let ro = origin(o, rr);
                let known = arith_origin_available(lo) && arith_origin_available(ro);
                if fits && known {
                    let xl = int_operand(f, fx, fi, o, out, l);
                    let xr = int_operand(f, fx, fi, o, out, rr);
                    if let (Some(x), Some(y)) = (xl, xr) {
                        let rfact = match facts::arith_proven_small(op, lf, rf) {
                            Some(q) => q,
                            None => ValFact::Any,
                        };
                        let t = rewrite::new_val(f, fx, fi, ValType::I64, rfact);
                        let ni = if op == 0 {
                            SsaInstr::Add {
                                dst: t,
                                lhs: x,
                                rhs: y,
                                overflow: None,
                            }
                        } else if op == 1 {
                            SsaInstr::Sub {
                                dst: t,
                                lhs: x,
                                rhs: y,
                                overflow: None,
                            }
                        } else {
                            SsaInstr::Mul {
                                dst: t,
                                lhs: x,
                                rhs: y,
                                overflow: None,
                            }
                        };
                        out.push(ni);
                        set_origin(o, t, Origin::Unknown);
                        ins = SsaInstr::BoxI64 { dst: d, src: t };
                        set_origin(o, d, Origin::Boxed(t));
                    }
                }
            }
        }
        SsaInstr::CmpEq { dst, lhs, rhs } | SsaInstr::CmpLt { dst, lhs, rhs } => {
            let is_eq = matches!(ins, SsaInstr::CmpEq { .. });
            let (d, l, rr) = (*dst, *lhs, *rhs);
            if ty(f, l) == ValType::Term {
                let lo = origin(o, l);
                let ro = origin(o, rr);
                let known_l = matches!(lo, Origin::Boxed(_) | Origin::SmallTerm(_));
                let known_r = matches!(ro, Origin::Boxed(_) | Origin::SmallTerm(_));
                if known_l && known_r {
                    let xl = int_operand(f, fx, fi, o, out, l);
                    let xr = int_operand(f, fx, fi, o, out, rr);
                    if let (Some(x), Some(y)) = (xl, xr) {
                        ins = if is_eq {
                            SsaInstr::CmpEq {
                                dst: d,
                                lhs: x,
                                rhs: y,
                            }
                        } else {
                            SsaInstr::CmpLt {
                                dst: d,
                                lhs: x,
                                rhs: y,
                            }
                        };
                    }
                }
            }
        }
        SsaInstr::Prim { dsts, op: PrimOp::Cmp(c), args, fail: None }
            if dsts.len() == 1
                && args.len() == 2
                && matches!(c, CmpOp::Lt | CmpOp::EqExact | CmpOp::Eq) =>
        {
            let (d, l, rr, is_lt) = (dsts[0], args[0], args[1], *c == CmpOp::Lt);
            let known_l = matches!(origin(o, l), Origin::Boxed(_) | Origin::SmallTerm(_));
            let known_r = matches!(origin(o, rr), Origin::Boxed(_) | Origin::SmallTerm(_));
            if known_l && known_r {
                let xl = int_operand(f, fx, fi, o, out, l);
                let xr = int_operand(f, fx, fi, o, out, rr);
                if let (Some(x), Some(y)) = (xl, xr) {
                    ins = if is_lt {
                        SsaInstr::CmpLt { dst: d, lhs: x, rhs: y }
                    } else {
                        SsaInstr::CmpEq { dst: d, lhs: x, rhs: y }
                    };
                }
            }
        }
        SsaInstr::ConstFloatBits { dst, bits } => {
            if ty(f, *dst) == ValType::F64 {
                set_origin(o, *dst, Origin::FloatConst(*bits));
            }
        }
        SsaInstr::ConstLiteral { dst, lit } => {
            if let Some(LitNode::FloatBits(bits)) = lits.get(*lit as usize) {
                set_origin(o, *dst, Origin::FloatLit(*bits));
            }
        }
        // `FloatBox(FloatUnbox t) -> t`: `t` is a boxed float with the same value (box
        // identity is unobservable in Erlang).
        SsaInstr::Prim { dsts, op: PrimOp::FloatBox, args, fail: None }
            if dsts.len() == 1 && args.len() == 1 =>
        {
            let (d, x) = (dsts[0], args[0]);
            match origin(o, x) {
                Origin::FloatUnboxed(t) => {
                    subst_set(subst, d, t);
                    keep = false;
                }
                _ => set_origin(o, d, Origin::FloatBoxed(x)),
            }
        }
        // `FloatUnbox(FloatBox x) -> x`, `FloatFromTerm(FloatBox x) -> x` (cannot fail),
        // and both on a float literal -> `ConstFloatBits`. Also drop redundant `fail` edges
        // when `fx` proves the operand cannot raise `badarith` (enabling LICM hoisting).
        SsaInstr::Prim { dsts, op: PrimOp::FloatUnbox | PrimOp::FloatFromTerm, args, fail }
            if dsts.len() == 1 && args.len() == 1 =>
        {
            let (d, t) = (dsts[0], args[0]);
            let is_unbox = matches!(ins, SsaInstr::Prim { op: PrimOp::FloatUnbox, .. });
            match origin(o, t) {
                Origin::FloatBoxed(x) => {
                    subst_set(subst, d, x);
                    keep = false;
                }
                Origin::FloatLit(bits) => {
                    ins = SsaInstr::ConstFloatBits { dst: d, bits };
                    set_origin(o, d, Origin::FloatConst(bits));
                }
                _ => {
                    if is_unbox {
                        set_origin(o, d, Origin::FloatUnboxed(t));
                    }
                    if fail.is_some() {
                        let tf = fx.val(fi, t);
                        let safe = if is_unbox {
                            tf == ValFact::Float
                        } else {
                            facts::int_range(tf).is_some() || tf == ValFact::Float
                        };
                        if safe {
                            ins = SsaInstr::Prim {
                                dsts: dsts.clone(),
                                op: if is_unbox {
                                    PrimOp::FloatUnbox
                                } else {
                                    PrimOp::FloatFromTerm
                                },
                                args: args.clone(),
                                fail: None,
                            };
                        }
                    }
                }
            }
        }
        // Exact IEEE-754 division by a normal power of 2 (`±2^k`, `-1022 <= k <= 1022`):
        // multiplying by the exact normal reciprocal `±2^-k` is bit-for-bit identical for all
        // `2^64` inputs (finite, subnormal, ±0.0, ±Inf, NaN, overflow and underflow).
        SsaInstr::Prim { dsts, op: PrimOp::FloatArith(FloatOp::Div), args, fail }
            if dsts.len() == 1 && args.len() == 2 =>
        {
            if let Origin::FloatConst(bits) = origin(o, args[1]) {
                let exp = (bits >> 52) & 0x7FF;
                let mant = bits & ((1u64 << 52) - 1);
                #[allow(clippy::manual_range_contains)]
                if mant == 0 && exp >= 1 && exp <= 2045 {
                    let recip = (bits & (1u64 << 63)) | ((2046 - exp) << 52);
                    let rc = rewrite::new_val(f, fx, fi, ValType::F64, ValFact::Float);
                    out.push(SsaInstr::ConstFloatBits { dst: rc, bits: recip });
                    set_origin(o, rc, Origin::FloatConst(recip));
                    let mut nargs = Vec::with_capacity(2);
                    nargs.push(args[0]);
                    nargs.push(rc);
                    ins = SsaInstr::Prim {
                        dsts: dsts.clone(),
                        op: PrimOp::FloatArith(FloatOp::Mul),
                        args: nargs,
                        fail: *fail,
                    };
                }
            }
        }
        SsaInstr::MakeTuple { dst, elems, .. } => {
            set_origin(o, *dst, Origin::Tuple(elems.clone()))
        }
        SsaInstr::MakeCons { dst, head, tail } => {
            set_origin(o, *dst, Origin::Cons(*head, *tail))
        }
        SsaInstr::TupleGet { dst, tuple, idx } => {
            if let Origin::Tuple(es) = origin(o, *tuple) {
                if (*idx as usize) < es.len() {
                    let to = subst1(subst, es[*idx as usize]);
                    subst_set(subst, *dst, to);
                    keep = false;
                }
            }
        }
        SsaInstr::ConsHead { dst, list } => {
            if let Origin::Cons(h, _) = origin(o, *list) {
                let to = subst1(subst, h);
                subst_set(subst, *dst, to);
                keep = false;
            }
        }
        SsaInstr::ConsTail { dst, list } => {
            if let Origin::Cons(_, t) = origin(o, *list) {
                let to = subst1(subst, t);
                subst_set(subst, *dst, to);
                keep = false;
            }
        }
        _ => {}
    }
    if keep {
        out.push(ins);
    }
}

/// Peephole pass over one function (RPO order so defs are seen before uses).
#[allow(clippy::mem_replace_with_default)] // Vec::new is modeled by Aeneas.
pub fn peephole(p: &mut SsaProgram, fi: usize, fx: &mut Facts) {
    let g = cfg::build(&p.functions[fi]);
    let lits = &p.literals;
    let f = &mut p.functions[fi];
    let subst = rewrite::identity_subst(f.val_types.len());
    let mut origins: Vec<Origin> = Vec::new();
    origins.resize(f.val_types.len(), Origin::Unknown);
    let mut state = PeepholeState { subst, origins };
    let mut r = 0;
    while r < g.rpo.len() {
        let b = g.rpo[r] as usize;
        let old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
        let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len());
        let mut i = 0;
        while i < old.len() {
            peephole_instr(f, fx, fi, lits, old[i].clone(), &mut state, &mut out);
            i += 1;
        }
        f.blocks[b].instrs = out;
        ir::term_subst_uses(&mut f.blocks[b].term, &state.subst);
        r += 1;
    }
    let mut k = state.subst.len();
    while k < f.val_types.len() {
        state.subst.push(ValId(k as u32));
        k += 1;
    }
    rewrite::apply_subst(f, &mut state.subst);
}

fn subst_set(s: &mut Vec<ValId>, from: ValId, to: ValId) {
    let i = from.0 as usize;
    if i >= s.len() {
        let mut k = s.len();
        while k <= i {
            s.push(ValId(k as u32));
            k += 1;
        }
    }
    s[i] = to;
}

fn repair_local_values(
    known: &mut super::util::BitSet,
    cv: &mut [ValFact],
    values: &[ValId],
    replacement: ValFact,
) -> bool {
    let mut fixed = false;
    let mut i = 0;
    while i < values.len() {
        let index = values[i].0 as usize;
        if known.insert(index) {
            cv[index] = replacement;
            fixed = true;
        }
        i += 1;
    }
    fixed
}

#[inline]
fn repair_local_block(
    blk: &crate::ssa::SsaBlock,
    known: &mut super::util::BitSet,
    cv: &mut [ValFact],
    defs: &mut Vec<ValId>,
) -> bool {
    let mut fixed = repair_local_values(known, cv, &blk.params, ValFact::Any);
    let mut i = 0;
    while i < blk.instrs.len() {
        defs.resize(0, ValId(0));
        ir::instr_defs(&blk.instrs[i], defs);
        fixed |= repair_local_values(known, cv, defs, ValFact::Any);
        i += 1;
    }
    fixed
}

/// Intraprocedural optimistic fixpoint (with widening) for function `fi`, assuming the
/// current — sound — facts of its entry parameters, of every call result and of every
/// other function. The candidate is adopted (by `meet` with the current facts) only if
/// `local_inductive` confirms it is a post-fixpoint on its own executable blocks, so the
/// solver itself is outside the trusted argument.
pub fn local_fixpoint(p: &SsaProgram, fi: usize, fx: &mut Facts) -> bool {
    let f = &p.functions[fi];
    let nv = f.val_types.len();
    let nb = f.blocks.len();
    if nb == 0 {
        return false;
    }
    let g = cfg::build(f);
    let defs = cfg::def_sites(f);
    let mut cv: Vec<ValFact> = Vec::new();
    cv.resize(nv, ValFact::Any);
    let mut known = super::util::BitSet::new(nv);
    let mut counts: Vec<u32> = Vec::new();
    counts.resize(nv, 0);
    let mut exec = super::util::BitSet::new(nb);
    exec.insert(0);
    let mut k = 0;
    while k < f.blocks[0].params.len() {
        let pv = f.blocks[0].params[k];
        cv[pv.0 as usize] = fx.val(fi, pv);
        known.insert(pv.0 as usize);
        k += 1;
    }
    let th = local_thresholds(f);
    let mut out: Vec<ValFact> = Vec::new();
    let mut ds: Vec<ValId> = Vec::new();
    let mut us: Vec<ValId> = Vec::new();
    let mut repair_round = 0;
    let mut outer = true;
    while outer {
        let mut changed = true;
        let mut iter = 0;
        while changed && iter < 64 + 8 * nb {
            changed = false;
            iter += 1;
            let mut r = 0;
            while r < g.rpo.len() {
                let b = g.rpo[r] as usize;
                if exec.contains(b) {
                    let blk = &f.blocks[b];
                    let mut i = 0;
                    while i < blk.instrs.len() {
                        let ins = &blk.instrs[i];
                        if let Some(t) = ir::instr_side_exit(ins) {
                            if exec.insert(t.0 as usize) {
                                changed = true;
                            }
                        }
                        us.resize(0, ValId(0));
                        ir::instr_uses(ins, &mut us);
                        if all_known(&known, &us) {
                            out.resize(0, ValFact::Any);
                            ds.resize(0, ValId(0));
                            facts::transfer(f, &p.literals, ins, &cv, &fx.rets, &mut out);
                            ir::instr_defs(ins, &mut ds);
                            let mut q = 0;
                            while q < ds.len() && q < out.len() {
                                if upd(&mut cv, &mut known, &mut counts, ds[q], out[q], &th) {
                                    changed = true;
                                }
                                q += 1;
                            }
                        }
                        i += 1;
                    }
                    // Normal edges: decided by the branch condition / switch value.
                    let guard = match &blk.term {
                        SsaTerm::Branch { cond, .. } => known.contains(cond.0 as usize),
                        SsaTerm::Switch { val, .. } => known.contains(val.0 as usize),
                        _ => true,
                    };
                    if guard {
                        let mut arms: Vec<(u32, BlockId)> = Vec::new();
                        ir::term_arms(&blk.term, &mut arms);
                        let mut ak = 0;
                        while ak < arms.len() {
                            let (arm, tb) = arms[ak];
                            let rf = facts::refine_arm(f, &defs, &cv, &blk.term, arm);
                            if rf.feasible {
                                if exec.insert(tb.0 as usize) {
                                    changed = true;
                                }
                                let targs = arm_arguments(&blk.term, arm);
                                if all_known(&known, &targs) {
                                    let ps = f.blocks[tb.0 as usize].params.clone();
                                    let mut q = 0;
                                    while q < targs.len() && q < ps.len() {
                                        let x = facts::edge_arg_fact(&rf, &cv, targs[q]);
                                        if upd(&mut cv, &mut known, &mut counts, ps[q], x, &th) {
                                            changed = true;
                                        }
                                        q += 1;
                                    }
                                }
                            }
                            ak += 1;
                        }
                    }
                }
                r += 1;
            }
        }
        // Repair: unknown values in executable blocks become `Any`, then continue.
        let mut fixed = false;
        let mut b = 0;
        while b < nb {
            if exec.contains(b) {
                fixed |= repair_local_block(&f.blocks[b], &mut known, &mut cv, &mut ds);
            }
            b += 1;
        }
        repair_round += 1;
        outer = fixed && repair_round < 8;
    }
    // Unknown (dead) values: Any.
    let mut v = 0;
    while v < nv {
        if !known.contains(v) {
            cv[v] = ValFact::Any;
        }
        v += 1;
    }
    if !local_inductive(f, &p.literals, &defs, &cv, &fx.rets) {
        return false;
    }
    v = 0;
    while v < nv {
        fx.vals[fi][v] = meet(fx.vals[fi][v], cv[v]);
        v += 1;
    }
    true
}

fn all_known(known: &super::util::BitSet, vs: &[ValId]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < vs.len() {
        if !known.contains(vs[k].0 as usize) {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn upd(
    cv: &mut [ValFact],
    known: &mut super::util::BitSet,
    counts: &mut [u32],
    v: ValId,
    x: ValFact,
    th: &[i64],
) -> bool {
    let i = v.0 as usize;
    if known.insert(i) {
        cv[i] = x;
        return true;
    }
    let old = cv[i];
    if facts::leq(x, old) {
        return false;
    }
    counts[i] += 1;
    cv[i] = if counts[i] > 2 {
        facts::widen(old, x, th)
    } else {
        facts::join(old, x)
    };
    cv[i] != old
}

fn local_thresholds(f: &SsaFunction) -> Vec<i64> {
    let mut t: Vec<i64> = Vec::new();
    t.push(facts::FIX_MIN);
    t.push(-1);
    t.push(0);
    t.push(1);
    t.push(facts::FIX_MAX);
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            if let SsaInstr::ConstSmall { val, .. } = f.blocks[b].instrs[i] {
                t.push(val);
                if val > facts::FIX_MIN {
                    t.push(val - 1);
                }
                if val < facts::FIX_MAX {
                    t.push(val + 1);
                }
            }
            i += 1;
        }
        b += 1;
    }
    t
}

/// Local post-fixpoint check: on the blocks executable under `cv`, every def is `⊒` its
/// transfer and every (refined) edge argument is `⊑` the target parameter. Entry params,
/// call results (`rets`) and all other functions' facts are assumed sound.
pub fn local_inductive(
    f: &SsaFunction,
    lits: &[crate::ssa::LitNode],
    defs: &[DefSite],
    cv: &[ValFact],
    rets: &[Vec<ValFact>],
) -> bool {
    let nb = f.blocks.len();
    // Executable set under cv.
    let mut ex = super::util::BitSet::new(nb);
    let mut st: super::util::Stack<u32> = super::util::Stack::new();
    ex.insert(0);
    st.push(0);
    while !st.is_empty() {
        let b = st.take() as usize;
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            if let Some(t) = ir::instr_side_exit(&blk.instrs[i]) {
                if ex.insert(t.0 as usize) {
                    st.push(t.0);
                }
            }
            i += 1;
        }
        let mut arms: Vec<(u32, BlockId)> = Vec::new();
        ir::term_arms(&blk.term, &mut arms);
        let mut k = 0;
        while k < arms.len() {
            let (arm, tb) = arms[k];
            if facts::refine_arm(f, defs, cv, &blk.term, arm).feasible && ex.insert(tb.0 as usize) {
                st.push(tb.0);
            }
            k += 1;
        }
    }
    let mut ok = true;
    let mut out: Vec<ValFact> = Vec::new();
    let mut ds: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < nb {
        if ex.contains(b) {
            let blk = &f.blocks[b];
            let mut i = 0;
            while i < blk.instrs.len() {
                out.resize(0, ValFact::Any);
                ds.resize(0, ValId(0));
                facts::transfer(f, lits, &blk.instrs[i], cv, rets, &mut out);
                ir::instr_defs(&blk.instrs[i], &mut ds);
                let mut q = 0;
                while q < ds.len() {
                    let have = if q < out.len() { out[q] } else { ValFact::Any };
                    if !facts::leq(have, cv[ds[q].0 as usize]) {
                        ok = false;
                    }
                    q += 1;
                }
                i += 1;
            }
            let mut arms: Vec<(u32, BlockId)> = Vec::new();
            ir::term_arms(&blk.term, &mut arms);
            let mut k = 0;
            while k < arms.len() {
                let (arm, tb) = arms[k];
                let rf = facts::refine_arm(f, defs, cv, &blk.term, arm);
                if rf.feasible {
                    let ps = &f.blocks[tb.0 as usize].params;
                    if let Some(targs) = ir::arm_args(&blk.term, arm) {
                        let mut q = 0;
                        while q < targs.len() && q < ps.len() {
                            if !facts::leq(facts::edge_arg_fact(&rf, cv, targs[q]), cv[ps[q].0 as usize]) {
                                ok = false;
                            }
                            q += 1;
                        }
                    }
                }
                k += 1;
            }
        }
        b += 1;
    }
    ok
}

/// Rewrite `Prim Cmp(Ge | NeExact | Ne)` whose result only feeds one `Branch` into the
/// positive comparison (`Lt` / `EqExact` / `Eq`) with the branch arms swapped, so the
/// peephole can turn it into an unboxed `CmpLt` / `CmpEq`. The value's fact is negated.
pub fn canon_cmps(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let uses = cfg::use_counts(&p.functions[fi]);
    let f = &mut p.functions[fi];
    let mut n: u32 = 0;
    let nb = f.blocks.len();
    let mut b = 0;
    while b < nb {
        let t = f.blocks[b].term.clone();
        if let SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } = t {
            if (cond.0 as usize) < uses.len() && uses[cond.0 as usize] == 1 {
                let mut i = 0;
                let mut hit = false;
                while i < f.blocks[b].instrs.len() {
                    if let SsaInstr::Prim { dsts, op: PrimOp::Cmp(c), args, fail: None } = &mut f.blocks[b].instrs[i] {
                        if dsts.len() == 1 && dsts[0] == cond && args.len() == 2 {
                            let pos = match c {
                                CmpOp::Ge => Some(CmpOp::Lt),
                                CmpOp::NeExact => Some(CmpOp::EqExact),
                                CmpOp::Ne => Some(CmpOp::Eq),
                                _ => None,
                            };
                            if let Some(pc) = pos {
                                *c = pc;
                                hit = true;
                            }
                        }
                    }
                    i += 1;
                }
                if hit {
                    f.blocks[b].term = SsaTerm::Branch {
                        cond,
                        then_bb: else_bb,
                        then_args: else_args,
                        else_bb: then_bb,
                        else_args: then_args,
                    };
                    let old = fx.val(fi, cond);
                    let nf = match old {
                        ValFact::Atom { id } => {
                            if id == crate::abi::ATOM_TRUE {
                                ValFact::Atom { id: crate::abi::ATOM_FALSE }
                            } else if id == crate::abi::ATOM_FALSE {
                                ValFact::Atom { id: crate::abi::ATOM_TRUE }
                            } else {
                                ValFact::Any
                            }
                        }
                        ValFact::Boolean => ValFact::Boolean,
                        _ => ValFact::Any,
                    };
                    fx.vals[fi][cond.0 as usize] = nf;
                    n += 1;
                }
            }
        }
        b += 1;
    }
    n
}
