//! SCCP application on verified facts: local fact re-derivation (meet with transfer),
//! branch pruning, overflow-edge elimination, constant materialisation; plus fact-guarded
//! peepholes: `UnboxI64(BoxI64 x) -> x`, `BoxI64(UnboxI64 t) -> t`, Term arithmetic and
//! comparisons on boxed operands -> unboxed `I64`, `TupleGet(MakeTuple ..)` and
//! `ConsHead/ConsTail(MakeCons ..)` forwarding (local SROA).

use super::cfg::{self, DefSite};
use super::facts::{self, Facts};
use super::ir;
use super::rewrite;
use crate::ssa::{SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use crate::witness::ValFact;
use alloc::vec::Vec;

/// Greatest lower bound when both facts are sound for the same value.
pub fn meet(a: ValFact, b: ValFact) -> ValFact {
    if facts::leq(a, b) {
        a
    } else if facts::leq(b, a) {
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
            out.clear();
            ds.clear();
            facts::transfer(f, &blk.instrs[i], &fx.vals[fi], &fx.rets, &mut out);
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
fn edge_fact(
    f: &SsaFunction,
    defs: &[DefSite],
    vals: &[ValFact],
    pred: u32,
    arm: u8,
    arg: ValId,
) -> Option<ValFact> {
    match &f.blocks[pred as usize].term {
        SsaTerm::Branch { cond, .. } => {
            let r = facts::refine_edge(f, defs, vals, *cond, arm == 1);
            if r.feasible {
                Some(facts::edge_arg_fact(&r, vals, arg))
            } else {
                None
            }
        }
        _ => {
            let i = arg.0 as usize;
            Some(if i < vals.len() {
                vals[i]
            } else {
                ValFact::Any
            })
        }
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
                let ins = p.functions[fi].blocks[b].instrs[i].clone();
                let new = fold_instr(&p.functions[fi], fi, fx, &ins);
                if let Some(n) = new {
                    p.functions[fi].blocks[b].instrs[i] = n;
                }
                i += 1;
            }
            let t = p.functions[fi].blocks[b].term.clone();
            if let SsaTerm::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } = t
            {
                let f = &p.functions[fi];
                let rt = facts::refine_edge(f, &defs, &fx.vals[fi], cond, true);
                let re = facts::refine_edge(f, &defs, &fx.vals[fi], cond, false);
                let nt = if rt.feasible && !re.feasible {
                    Some(SsaTerm::Jump {
                        target: then_bb,
                        args: then_args,
                    })
                } else if !rt.feasible && re.feasible {
                    Some(SsaTerm::Jump {
                        target: else_bb,
                        args: else_args,
                    })
                } else if !rt.feasible && !re.feasible {
                    Some(SsaTerm::Unreachable)
                } else {
                    None
                };
                if let Some(x) = nt {
                    p.functions[fi].blocks[b].term = x;
                }
            }
        }
        b += 1;
    }
}

fn fold_instr(f: &SsaFunction, fi: usize, fx: &Facts, ins: &SsaInstr) -> Option<SsaInstr> {
    let mut cur = ins.clone();
    // 1. Overflow edges proven dead.
    match &mut cur {
        SsaInstr::Add {
            lhs, rhs, overflow, ..
        }
        | SsaInstr::Sub {
            lhs, rhs, overflow, ..
        }
        | SsaInstr::Mul {
            lhs, rhs, overflow, ..
        } => {
            if overflow.is_some()
                && facts::arith_proven_small(arith_op(ins), fx.val(fi, *lhs), fx.val(fi, *rhs))
                    .is_some()
            {
                *overflow = None;
            }
        }
        _ => {}
    }
    // 2. Constant materialisation for non-raising instructions with singleton facts.
    let (dst, can_fold) = match &cur {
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
            ty(f, *dst) == ValType::I64 || (is_int(fx, fi, *lhs) && is_int(fx, fi, *rhs)),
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
                if t == ValType::Term || t == ValType::I64 {
                    return Some(SsaInstr::ConstSmall { dst: d, val: v });
                }
            }
            if let ValFact::Atom { id } = df {
                if t == ValType::Term {
                    return Some(SsaInstr::ConstAtom {
                        dst: d,
                        atom_id: id,
                    });
                }
            }
        }
    }
    if cur != *ins {
        Some(cur)
    } else {
        None
    }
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

/// Peephole pass over one function (RPO order so defs are seen before uses).
pub fn peephole(p: &mut SsaProgram, fi: usize, fx: &mut Facts) {
    let g = cfg::build(&p.functions[fi]);
    let f = &mut p.functions[fi];
    let mut subst = rewrite::identity_subst(f.val_types.len());
    let mut o: Vec<Origin> = Vec::new();
    o.resize(f.val_types.len(), Origin::Unknown);
    let mut r = 0;
    while r < g.rpo.len() {
        let b = g.rpo[r] as usize;
        let old = core::mem::take(&mut f.blocks[b].instrs);
        let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len());
        let mut i = 0;
        while i < old.len() {
            let mut ins = old[i].clone();
            ir::instr_subst_uses(&mut ins, &subst);
            let mut keep = true;
            match &ins {
                SsaInstr::ConstSmall { dst, val } => {
                    if ty(f, *dst) == ValType::Term {
                        set_origin(&mut o, *dst, Origin::SmallTerm(*val));
                    }
                }
                SsaInstr::BoxI64 { dst, src } => match origin(&o, *src) {
                    Origin::Unboxed(t) => {
                        subst_set(&mut subst, *dst, t);
                        keep = false;
                    }
                    _ => set_origin(&mut o, *dst, Origin::Boxed(*src)),
                },
                SsaInstr::UnboxI64 { dst, src, .. } => match origin(&o, *src) {
                    Origin::Boxed(x) => {
                        if is_int(fx, fi, x) {
                            subst_set(&mut subst, *dst, x);
                            keep = false;
                        } else {
                            set_origin(&mut o, *dst, Origin::Unboxed(*src));
                        }
                    }
                    Origin::SmallTerm(c) => {
                        ins = SsaInstr::ConstSmall { dst: *dst, val: c };
                    }
                    _ => set_origin(&mut o, *dst, Origin::Unboxed(*src)),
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
                        let lo = origin(&o, l);
                        let ro = origin(&o, rr);
                        let known = !matches!(
                            lo,
                            Origin::Unknown
                                | Origin::Unboxed(_)
                                | Origin::Tuple(_)
                                | Origin::Cons(_, _)
                        ) && !matches!(
                            ro,
                            Origin::Unknown
                                | Origin::Unboxed(_)
                                | Origin::Tuple(_)
                                | Origin::Cons(_, _)
                        );
                        if fits && known {
                            let xl = int_operand(f, fx, fi, &mut o, &mut out, l);
                            let xr = int_operand(f, fx, fi, &mut o, &mut out, rr);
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
                                set_origin(&mut o, t, Origin::Unknown);
                                ins = SsaInstr::BoxI64 { dst: d, src: t };
                                set_origin(&mut o, d, Origin::Boxed(t));
                            }
                        }
                    }
                }
                SsaInstr::CmpEq { dst, lhs, rhs } | SsaInstr::CmpLt { dst, lhs, rhs } => {
                    let is_eq = matches!(ins, SsaInstr::CmpEq { .. });
                    let (d, l, rr) = (*dst, *lhs, *rhs);
                    if ty(f, l) == ValType::Term {
                        let lo = origin(&o, l);
                        let ro = origin(&o, rr);
                        let known_l = matches!(lo, Origin::Boxed(_) | Origin::SmallTerm(_));
                        let known_r = matches!(ro, Origin::Boxed(_) | Origin::SmallTerm(_));
                        if known_l && known_r {
                            let xl = int_operand(f, fx, fi, &mut o, &mut out, l);
                            let xr = int_operand(f, fx, fi, &mut o, &mut out, rr);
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
                SsaInstr::MakeTuple { dst, elems, .. } => {
                    set_origin(&mut o, *dst, Origin::Tuple(elems.clone()))
                }
                SsaInstr::MakeCons { dst, head, tail } => {
                    set_origin(&mut o, *dst, Origin::Cons(*head, *tail))
                }
                SsaInstr::TupleGet { dst, tuple, idx } => {
                    if let Origin::Tuple(es) = origin(&o, *tuple) {
                        if (*idx as usize) < es.len() {
                            let to = subst1(&subst, es[*idx as usize]);
                            subst_set(&mut subst, *dst, to);
                            keep = false;
                        }
                    }
                }
                SsaInstr::ConsHead { dst, list } => {
                    if let Origin::Cons(h, _) = origin(&o, *list) {
                        let to = subst1(&subst, h);
                        subst_set(&mut subst, *dst, to);
                        keep = false;
                    }
                }
                SsaInstr::ConsTail { dst, list } => {
                    if let Origin::Cons(_, t) = origin(&o, *list) {
                        let to = subst1(&subst, t);
                        subst_set(&mut subst, *dst, to);
                        keep = false;
                    }
                }
                _ => {}
            }
            if keep {
                out.push(ins);
            }
            i += 1;
        }
        f.blocks[b].instrs = out;
        ir::term_subst_uses(&mut f.blocks[b].term, &subst);
        r += 1;
    }
    let mut k = subst.len();
    while k < f.val_types.len() {
        subst.push(ValId(k as u32));
        k += 1;
    }
    rewrite::apply_subst(f, &mut subst);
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
                        us.clear();
                        ir::instr_uses(ins, &mut us);
                        if all_known(&known, &us) {
                            out.clear();
                            ds.clear();
                            facts::transfer(f, ins, &cv, &fx.rets, &mut out);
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
                    match &blk.term {
                        SsaTerm::Jump { target, args } => {
                            if exec.insert(target.0 as usize) {
                                changed = true;
                            }
                            if all_known(&known, args) {
                                let ps = &f.blocks[target.0 as usize].params;
                                let mut q = 0;
                                while q < args.len() {
                                    let x = cv[args[q].0 as usize];
                                    if upd(&mut cv, &mut known, &mut counts, ps[q], x, &th) {
                                        changed = true;
                                    }
                                    q += 1;
                                }
                            }
                        }
                        SsaTerm::Branch {
                            cond,
                            then_bb,
                            then_args,
                            else_bb,
                            else_args,
                        } => {
                            if known.contains(cond.0 as usize) {
                                let mut arm = 0;
                                while arm < 2 {
                                    let (tb, targs) = if arm == 0 {
                                        (then_bb, then_args)
                                    } else {
                                        (else_bb, else_args)
                                    };
                                    let rf = facts::refine_edge(f, &defs, &cv, *cond, arm == 0);
                                    if rf.feasible {
                                        if exec.insert(tb.0 as usize) {
                                            changed = true;
                                        }
                                        if all_known(&known, targs) {
                                            let ps = &f.blocks[tb.0 as usize].params;
                                            let mut q = 0;
                                            while q < targs.len() {
                                                let x = facts::edge_arg_fact(&rf, &cv, targs[q]);
                                                if upd(
                                                    &mut cv,
                                                    &mut known,
                                                    &mut counts,
                                                    ps[q],
                                                    x,
                                                    &th,
                                                ) {
                                                    changed = true;
                                                }
                                                q += 1;
                                            }
                                        }
                                    }
                                    arm += 1;
                                }
                            }
                        }
                        _ => {}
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
                let blk = &f.blocks[b];
                let mut q = 0;
                while q < blk.params.len() {
                    if known.insert(blk.params[q].0 as usize) {
                        cv[blk.params[q].0 as usize] = ValFact::Any;
                        fixed = true;
                    }
                    q += 1;
                }
                let mut i = 0;
                while i < blk.instrs.len() {
                    ds.clear();
                    ir::instr_defs(&blk.instrs[i], &mut ds);
                    let mut q2 = 0;
                    while q2 < ds.len() {
                        if known.insert(ds[q2].0 as usize) {
                            cv[ds[q2].0 as usize] = ValFact::Any;
                            fixed = true;
                        }
                        q2 += 1;
                    }
                    i += 1;
                }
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
    if !local_inductive(f, &defs, &cv, &fx.rets) {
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
        match &blk.term {
            SsaTerm::Jump { target, .. } => {
                if ex.insert(target.0 as usize) {
                    st.push(target.0);
                }
            }
            SsaTerm::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } => {
                if facts::refine_edge(f, defs, cv, *cond, true).feasible
                    && ex.insert(then_bb.0 as usize)
                {
                    st.push(then_bb.0);
                }
                if facts::refine_edge(f, defs, cv, *cond, false).feasible
                    && ex.insert(else_bb.0 as usize)
                {
                    st.push(else_bb.0);
                }
            }
            _ => {}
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
                out.clear();
                ds.clear();
                facts::transfer(f, &blk.instrs[i], cv, rets, &mut out);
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
            match &blk.term {
                SsaTerm::Jump { target, args } => {
                    let ps = &f.blocks[target.0 as usize].params;
                    let mut q = 0;
                    while q < args.len() {
                        if !facts::leq(cv[args[q].0 as usize], cv[ps[q].0 as usize]) {
                            ok = false;
                        }
                        q += 1;
                    }
                }
                SsaTerm::Branch {
                    cond,
                    then_bb,
                    then_args,
                    else_bb,
                    else_args,
                } => {
                    let mut arm = 0;
                    while arm < 2 {
                        let (tb, targs) = if arm == 0 {
                            (then_bb, then_args)
                        } else {
                            (else_bb, else_args)
                        };
                        let rf = facts::refine_edge(f, defs, cv, *cond, arm == 0);
                        if rf.feasible {
                            let ps = &f.blocks[tb.0 as usize].params;
                            let mut q = 0;
                            while q < targs.len() {
                                if !facts::leq(
                                    facts::edge_arg_fact(&rf, cv, targs[q]),
                                    cv[ps[q].0 as usize],
                                ) {
                                    ok = false;
                                }
                                q += 1;
                            }
                        }
                        arm += 1;
                    }
                }
                _ => {}
            }
        }
        b += 1;
    }
    ok
}
