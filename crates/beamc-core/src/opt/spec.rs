//! Speculative integer loop versioning with overflow deoptimisation.
//!
//! For an outermost natural loop `L` (header `H`, preheader `P`) whose body only contains
//! *replayable* instructions (no calls, sends, receives or effectful primitives), integer
//! loop state that static ranges cannot bound (e.g. an accumulator `Acc + I`) is carried as
//! raw `I64`:
//!  * `Term` `Add/Sub/Mul` (`overflow: None`) on speculated operands become `I64` ops with
//!    `overflow: Some(D)` (`jo` / `b.vs`), unless verified facts already exclude overflow;
//!  * loop-entry inputs that are not statically integers are checked once in `P`
//!    (`UnboxI64`, failure -> `P_fail`);
//!  * `D` and `P_fail` re-box the loop state *as of the start of the current iteration*
//!    and tail-call `g_H`, a generic `Term` clone of the region reachable from `H` whose
//!    entry receives `H`'s parameters plus every value from outside the region it uses.
//!
//! Correctness: shadows hold the exact integer values of their `Term` counterparts; an
//! `I64` op that does not overflow computes the exact Erlang result (`BoxI64` re-creates a
//! bignum if needed). On overflow the iteration is restarted in `g_H` from `H`: everything
//! the iteration executed so far is replayable (pure / deterministic, `RedsCheck` only
//! double-counts reductions), so the observable behaviour is unchanged. `g_H` keeps the
//! loop's `RedsCheck`s, so soft real-time is preserved on both versions.

use alloc::vec::Vec;
use crate::ssa::{
    BlockId, CallConv, FuncId, InlineBif, IntBitOp, PrimOp, SsaBlock, SsaFunction, SsaInstr,
    SsaProgram, SsaTerm, ValId, ValType,
};
use crate::witness::ValFact;
use super::cfg::{self, DefSite};
use super::facts::{self, Facts};
use super::ir;
use super::rewrite;
use super::util::{BitSet, Stack};

pub const SPEC_MAX_REGION_INSTRS: usize = 512;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    No,
    Box(ValId),
    Const(i64),
    Arith(u8, ValId, ValId),
    BitBin(IntBitOp, ValId, ValId),
    BitUn(IntBitOp, ValId),
    Param,
    /// A `Term` defined in the body by any other instruction (e.g. a `bs_get` integer) whose
    /// verified fact is a fixnum range: shadowed by `UnboxI64` right after its definition.
    Fix,
}

fn is_int_bit_bif(op: &PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Bif {
            bif: InlineBif::Band
                | InlineBif::Bor
                | InlineBif::Bxor
                | InlineBif::Bnot
                | InlineBif::Bsl
                | InlineBif::Bsr,
            ..
        }
    )
}

fn singleton(value: ValId) -> Vec<ValId> {
    let mut values = Vec::with_capacity(1);
    values.resize(1, value);
    values
}

fn pair(first: ValId, second: ValId) -> Vec<ValId> {
    let mut values = Vec::with_capacity(2);
    values.push(first);
    values.resize(2, second);
    values
}

fn replayable(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove => false,
        SsaInstr::Prim { op, fail, .. } => {
            fail.is_none() && (ir::is_pure_prim(op) || is_int_bit_bif(op))
        }
        _ => true,
    }
}

fn def_block(defs: &[DefSite], v: ValId) -> usize {
    let i = v.0 as usize;
    if i >= defs.len() {
        return usize::MAX;
    }
    match &defs[i] {
        DefSite::Param { block, .. } | DefSite::Instr { block, .. } => *block as usize,
        _ => usize::MAX,
    }
}

fn reach_from(g: &cfg::Cfg, h: usize, n: usize) -> BitSet {
    let mut r = BitSet::new(n);
    let mut st: Stack<u32> = Stack::new();
    r.insert(h);
    st.push(h as u32);
    while !st.is_empty() {
        let x = st.take() as usize;
        let mut k = 0;
        while k < g.succs[x].len() {
            let s = g.succs[x][k] as usize;
            if r.insert(s) {
                st.push(s as u32);
            }
            k += 1;
        }
    }
    r
}

fn arith_kind(i: &SsaInstr, tys: &[ValType], fx: &Facts, fi: usize) -> Kind {
    match i {
        SsaInstr::Add { dst, lhs, rhs, overflow: None } if tys[dst.0 as usize] == ValType::Term => Kind::Arith(0, *lhs, *rhs),
        SsaInstr::Sub { dst, lhs, rhs, overflow: None } if tys[dst.0 as usize] == ValType::Term => Kind::Arith(1, *lhs, *rhs),
        SsaInstr::Mul { dst, lhs, rhs, overflow: None } if tys[dst.0 as usize] == ValType::Term => Kind::Arith(2, *lhs, *rhs),
        SsaInstr::BoxI64 { src, .. } => Kind::Box(*src),
        SsaInstr::ConstSmall { dst, val } if tys[dst.0 as usize] == ValType::Term => Kind::Const(*val),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::Bif { bif, .. },
            args,
            fail: None,
        } if dsts.len() == 1 && tys[dsts[0].0 as usize] == ValType::Term => match bif {
            InlineBif::Band if args.len() == 2 => Kind::BitBin(IntBitOp::Band, args[0], args[1]),
            InlineBif::Bor if args.len() == 2 => Kind::BitBin(IntBitOp::Bor, args[0], args[1]),
            InlineBif::Bxor if args.len() == 2 => Kind::BitBin(IntBitOp::Bxor, args[0], args[1]),
            InlineBif::Bnot if args.len() == 1 => Kind::BitUn(IntBitOp::Bnot, args[0]),
            InlineBif::Bsl | InlineBif::Bsr if args.len() == 2 => {
                let is_left = matches!(bif, InlineBif::Bsl);
                match facts::int_range(fx.val(fi, args[1])) {
                    Some((k, k2)) if k == k2 => {
                        let sh = if is_left { k } else { -k };
                        if sh <= 0 {
                            let r = if -sh > 63 { 63u8 } else { (-sh) as u8 };
                            Kind::BitUn(IntBitOp::Sar(r), args[0])
                        } else if sh <= 58 {
                            Kind::BitUn(IntBitOp::Shl(sh as u8), args[0])
                        } else {
                            Kind::No
                        }
                    }
                    _ => Kind::No,
                }
            }
            _ => Kind::No,
        },
        _ => Kind::No,
    }
}

/// Speculate the loops of function `fi`. Returns the ids of created resume functions.
pub fn spec_loops(p: &mut SsaProgram, fi: usize, fx: &mut Facts, no_spec: &BitSet) -> Vec<usize> {
    let mut created: Vec<usize> = Vec::new();
    if no_spec.contains(fi) || super::callgraph::is_nif_stub(&p.functions[fi]) {
        return created;
    }
    let g0 = cfg::build(&p.functions[fi]);
    let l0 = cfg::natural_loops(&p.functions[fi], &g0);
    let mut k = 0;
    while k < l0.headers.len() {
        if let Some(id) = spec_one(p, fi, fx, l0.headers[k] as usize) {
            created.push(id);
        }
        k += 1;
    }
    created
}

#[allow(clippy::mem_replace_with_default, clippy::question_mark)]
fn spec_one(p: &mut SsaProgram, fi: usize, fx: &mut Facts, h: usize) -> Option<usize> {
    if h == 0 {
        return None;
    }
    // Loop body + preheader (created first so the analysis sees the final CFG).
    let body = {
        let f = &p.functions[fi];
        let g = cfg::build(f);
        let loops = cfg::natural_loops(f, &g);
        let mut li = usize::MAX;
        let mut q = 0;
        while q < loops.headers.len() {
            if loops.headers[q] as usize == h {
                li = q;
            }
            q += 1;
        }
        if li == usize::MAX {
            return None;
        }
        loops.bodies[li].clone()
    };
    // Cheap pre-checks before touching the function.
    let mut all_replayable = true;
    {
        let f = &p.functions[fi];
        let mut b = 0;
        while b < f.blocks.len() && all_replayable {
            if body.contains(b) {
                let mut i = 0;
                while i < f.blocks[b].instrs.len() {
                    let ins = &f.blocks[b].instrs[i];
                    if !replayable(ins) && !bs_readonly(ins) && bs_mutated_ctx(ins).is_none() {
                        all_replayable = false;
                    }
                    i += 1;
                }
            }
            b += 1;
        }
    }
    if !all_replayable {
        return None;
    }
    let Some(ph) = super::licm::preheader(p, fi, fx, h, &body) else {
        return None;
    };
    let f = &p.functions[fi];
    let n = f.blocks.len();
    let g = cfg::build(f);
    let region = reach_from(&g, h, n);
    // Outermost: nothing reachable from H strictly dominates H.
    let mut b = 0;
    let mut instrs_in_region = 0usize;
    let mut nested = false;
    while b < n {
        if region.contains(b) {
            if b != h && g.dominates(b, h) {
                nested = true;
            }
            instrs_in_region += f.blocks[b].instrs.len() + 1;
        }
        b += 1;
    }
    if nested || instrs_in_region > SPEC_MAX_REGION_INSTRS || region.contains(ph) {
        return None;
    }
    let defs = cfg::def_sites(f);
    let edges = rewrite::in_edges(f);
    let nv = f.val_types.len();
    // Match contexts advanced by the body must be the same object on every iteration (a
    // header param passed back unchanged, or a value from outside the loop): the deopt path
    // rewinds them to their position at the start of the iteration before replaying it.
    let Some(restore) = restorable_ctxs(f, &defs, &edges, &body, h) else {
        return None;
    };
    // Candidate kinds for Term values defined in the loop body.
    let mut kind: Vec<Kind> = Vec::new();
    kind.resize(nv, Kind::No);
    b = 0;
    while b < n {
        if body.contains(b) {
            classify_spec_block(f, fi, fx, &body, &f.blocks[b], &mut kind);
        }
        b += 1;
    }
    let mut s = BitSet::new(nv);
    let mut v = 0;
    while v < nv {
        if kind[v] != Kind::No {
            s.insert(v);
        }
        v += 1;
    }
    let mut changed = true;
    while changed {
        changed = false;
        v = 0;
        while v < nv {
            if s.contains(v) {
                let keep = match kind[v] {
                    Kind::Arith(_, l, r) | Kind::BitBin(_, l, r) => {
                        ok_operand(f, &defs, &body, &s, l) && ok_operand(f, &defs, &body, &s, r)
                    }
                    Kind::BitUn(_, x) => ok_operand(f, &defs, &body, &s, x),
                    Kind::Param => {
                        let (blk, idx) = match &defs[v] {
                            DefSite::Param { block, idx } => (*block as usize, *idx as usize),
                            _ => (0, 0),
                        };
                        let es = &edges[blk];
                        let mut ok = !es.is_empty();
                        let mut e = 0;
                        while e < es.len() {
                            match rewrite::edge_arg(f, es[e].0, es[e].1, idx) {
                                Some(a) => {
                                    if !ok_operand(f, &defs, &body, &s, a) {
                                        ok = false;
                                    }
                                }
                                None => ok = false,
                            }
                            e += 1;
                        }
                        ok
                    }
                    _ => true,
                };
                if !keep {
                    s.clear_bit(v);
                    changed = true;
                }
            }
            v += 1;
        }
    }
    // Profitability: a speculated loop-carried header param and an unproven arith op.
    let mut has_param = false;
    let hp = f.blocks[h].params.clone();
    let mut q = 0;
    while q < hp.len() {
        if s.contains(hp[q].0 as usize) {
            has_param = true;
        }
        q += 1;
    }
    let mut has_unproven = false;
    v = 0;
    while v < nv {
        if s.contains(v) {
            match kind[v] {
                Kind::Arith(op, l, r) => {
                    if !proven(fx, fi, op, l, r) {
                        has_unproven = true;
                    }
                }
                Kind::BitBin(_, l, r) => {
                    if !bit_bin_proven(fx, fi, l, r) {
                        has_unproven = true;
                    }
                }
                Kind::BitUn(bop, x) => {
                    if !bit_un_proven(fx, fi, bop, x) {
                        has_unproven = true;
                    }
                }
                _ => {}
            }
        }
        v += 1;
    }
    if !has_param || !has_unproven {
        return None;
    }
    // Outside inputs that need a dynamic check in P: Term values defined outside the body
    // (not Box/Const) used by speculated arith, as speculated-param entry args, or compared
    // against a speculated value inside the body.
    let mut checked = BitSet::new(nv);
    v = 0;
    while v < nv {
        if s.contains(v) {
            match kind[v] {
                Kind::Arith(_, l, r) | Kind::BitBin(_, l, r) => {
                    mark_input(f, &defs, &body, &mut checked, l);
                    mark_input(f, &defs, &body, &mut checked, r);
                }
                Kind::BitUn(_, x) => {
                    mark_input(f, &defs, &body, &mut checked, x);
                }
                Kind::Param => {
                    if let DefSite::Param { block, idx } = &defs[v] {
                        let es = &edges[*block as usize];
                        let mut e = 0;
                        while e < es.len() {
                            if let Some(a) = rewrite::edge_arg(f, es[e].0, es[e].1, *idx as usize) {
                                mark_input(f, &defs, &body, &mut checked, a);
                            }
                            e += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        v += 1;
    }
    b = 0;
    while b < n {
        if body.contains(b) {
            let mut i = 0;
            while i < f.blocks[b].instrs.len() {
                mark_comparison_inputs(f, &defs, &body, &s, &mut checked, &f.blocks[b].instrs[i]);
                i += 1;
            }
        }
        b += 1;
    }
    // Values used inside the region but defined outside it (resume-function inputs).
    let mut outer = BitSet::new(nv);
    let mut uses: Vec<ValId> = Vec::new();
    b = 0;
    while b < n {
        if region.contains(b) {
            mark_block_outer(&f.blocks[b], &defs, &region, &mut outer, &mut uses);
        }
        b += 1;
    }
    let mut outer_list: Vec<ValId> = Vec::new();
    v = 0;
    while v < nv {
        if outer.contains(v) {
            outer_list.push(ValId(v as u32));
        }
        v += 1;
    }
    // Entry args of H from the preheader.
    let entry_args: Vec<ValId> = match &f.blocks[ph].term {
        SsaTerm::Jump { target, args } => {
            if target.0 as usize == h {
                args.clone()
            } else {
                return None;
            }
        }
        _ => return None,
    };
    // Header params that are advanced match contexts travel to the resume function as their
    // remaining tail.
    let mut ctx_idx: Vec<usize> = Vec::new();
    q = 0;
    while q < f.blocks[h].params.len() {
        let pv = f.blocks[h].params[q];
        let mut r = 0;
        while r < restore.len() {
            if restore[r] == pv {
                ctx_idx.push(q);
            }
            r += 1;
        }
        q += 1;
    }
    let gid = build_resume(p, fi, fx, h, &region, &outer_list, &ctx_idx);
    // ---------------- Rewrite the fast version ----------------
    let f = &mut p.functions[fi];
    let mut shadow: Vec<ValId> = Vec::new();
    shadow.resize(nv, ValId(u32::MAX));
    v = 0;
    while v < nv {
        if s.contains(v) {
            shadow[v] = match kind[v] {
                Kind::Box(x) => x,
                _ => {
                    let fact = fx.val(fi, ValId(v as u32));
                    rewrite::new_val(f, fx, fi, ValType::I64, int_or_any(fact))
                }
            };
        }
        v += 1;
    }
    // Deopt and preheader-failure blocks.
    let d_blk = f.blocks.len() as u32;
    let pf_blk = d_blk + 1;
    {
        let mut di: Vec<SsaInstr> = Vec::new();
        let mut dargs: Vec<ValId> = Vec::with_capacity(hp.len() + outer_list.len());
        q = 0;
        while q < hp.len() {
            let hv = hp[q];
            if s.contains(hv.0 as usize) {
                let bx = rewrite::new_val(f, fx, fi, ValType::Term, ValFact::Any);
                di.push(SsaInstr::BoxI64 { dst: bx, src: shadow[hv.0 as usize] });
                dargs.push(bx);
            } else {
                dargs.push(hv);
            }
            q += 1;
        }
        append(&mut dargs, &outer_list);
        f.blocks.push(SsaBlock {
            id: BlockId(d_blk),
            params: Vec::new(),
            instrs: di,
            term: SsaTerm::TailCallDirect { callee: FuncId(gid as u32), args: dargs },
        });
        let mut pargs = entry_args.clone();
        append(&mut pargs, &outer_list);
        f.blocks.push(SsaBlock {
            id: BlockId(pf_blk),
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::TailCallDirect { callee: FuncId(gid as u32), args: pargs },
        });
    }
    // Preheader: checked inputs, constant / boxed outside shadows.
    let mut pairs: Vec<(ValId, ValId)> = Vec::new();
    v = 0;
    while v < nv {
        if checked.contains(v) {
            let fact = facts::meet(fx.val(fi, ValId(v as u32)), facts::FIX_RANGE);
            let so = rewrite::new_val(f, fx, fi, ValType::I64, fact);
            let ob = rewrite::new_val(f, fx, fi, ValType::Term, fact);
            f.blocks[ph].instrs.push(SsaInstr::UnboxI64 { dst: so, src: ValId(v as u32), fail: BlockId(pf_blk) });
            f.blocks[ph].instrs.push(SsaInstr::BoxI64 { dst: ob, src: so });
            shadow[v] = so;
            pairs.push((ValId(v as u32), ob));
        } else if !s.contains(v) && def_block(&defs, ValId(v as u32)) != usize::MAX && !body.contains(def_block(&defs, ValId(v as u32))) {
            // Outside Box / Const operands used by speculated code.
            if let DefSite::Instr { block, idx } = &defs[v] {
                match arith_kind(&f.blocks[*block as usize].instrs[*idx as usize], &f.val_types, fx, fi) {
                    Kind::Box(x) => shadow[v] = x,
                    Kind::Const(c) => {
                        if used_by_spec(&kind, &s, &defs, &edges, f, ValId(v as u32)) {
                            let sc = rewrite::new_val(f, fx, fi, ValType::I64, ValFact::SmallInt { lo: c, hi: c });
                            f.blocks[ph].instrs.push(SsaInstr::ConstSmall { dst: sc, val: c });
                            shadow[v] = sc;
                        }
                    }
                    _ => {}
                }
            }
        }
        v += 1;
    }
    // Edge arguments into speculated params (body back edges and the preheader edge),
    // computed on the original arguments before any substitution.
    b = 0;
    while b < n {
        if body.contains(b) || b == ph {
            let mut arms: Vec<(u32, BlockId)> = Vec::new();
            ir::term_arms(&f.blocks[b].term, &mut arms);
            let mut ak = 0;
            while ak < arms.len() {
                let (arm, tb) = arms[ak];
                if body.contains(tb.0 as usize) {
                    let tps = f.blocks[tb.0 as usize].params.clone();
                    if let Some(args) = ir::arm_args_mut(&mut f.blocks[b].term, arm) {
                        let mut x = 0;
                        while x < args.len() && x < tps.len() {
                            if s.contains(tps[x].0 as usize) {
                                let sh = shadow[args[x].0 as usize];
                                if sh.0 != u32::MAX {
                                    args[x] = sh;
                                }
                            }
                            x += 1;
                        }
                    }
                }
                ak += 1;
            }
        }
        b += 1;
    }
    let mut in_subst = rewrite::identity_subst(f.val_types.len());
    let mut pk = 0;
    while pk < pairs.len() {
        in_subst[pairs[pk].0 .0 as usize] = pairs[pk].1;
        pk += 1;
    }
    // Body rewrite.
    b = 0;
    while b < n {
        if body.contains(b) {
            let old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
            let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 4);
            let ps = f.blocks[b].params.clone();
            let mut np: Vec<ValId> = Vec::with_capacity(ps.len());
            q = 0;
            while q < ps.len() {
                let pv = ps[q].0 as usize;
                if s.contains(pv) {
                    np.push(shadow[pv]);
                    out.push(SsaInstr::BoxI64 { dst: ps[q], src: shadow[pv] });
                } else {
                    np.push(ps[q]);
                }
                q += 1;
            }
            f.blocks[b].params = np;
            let mut i = 0;
            while i < old.len() {
                let mut ins = old[i].clone();
                ir::instr_subst_uses(&mut ins, &in_subst);
                let mut ds: Vec<ValId> = Vec::new();
                ir::instr_defs(&old[i], &mut ds);
                let mut handled = false;
                if ds.len() == 1 && s.contains(ds[0].0 as usize) {
                    let d = ds[0].0 as usize;
                    match kind[d] {
                        Kind::Fix => {
                            out.push(ins.clone());
                            out.push(SsaInstr::UnboxI64 { dst: shadow[d], src: ds[0], fail: BlockId(d_blk) });
                            handled = true;
                        }
                        Kind::Const(c) => {
                            out.push(ins.clone());
                            out.push(SsaInstr::ConstSmall { dst: shadow[d], val: c });
                            handled = true;
                        }
                        Kind::Arith(op, l, r) => {
                            let (sl, sr) = (shadow[l.0 as usize], shadow[r.0 as usize]);
                            let ovf = if proven(fx, fi, op, l, r) { None } else { Some(BlockId(d_blk)) };
                            out.push(if op == 0 {
                                SsaInstr::Add { dst: shadow[d], lhs: sl, rhs: sr, overflow: ovf }
                            } else if op == 1 {
                                SsaInstr::Sub { dst: shadow[d], lhs: sl, rhs: sr, overflow: ovf }
                            } else {
                                SsaInstr::Mul { dst: shadow[d], lhs: sl, rhs: sr, overflow: ovf }
                            });
                            out.push(SsaInstr::BoxI64 { dst: ds[0], src: shadow[d] });
                            handled = true;
                        }
                        Kind::BitBin(bop, l, r) => {
                            let (sl, sr) = (shadow[l.0 as usize], shadow[r.0 as usize]);
                            out.push(SsaInstr::Prim {
                                dsts: singleton(shadow[d]),
                                op: PrimOp::IntBitOp(bop),
                                args: pair(sl, sr),
                                fail: None,
                            });
                            out.push(SsaInstr::BoxI64 { dst: ds[0], src: shadow[d] });
                            handled = true;
                        }
                        Kind::BitUn(bop, x) => {
                            let sx = shadow[x.0 as usize];
                            let need_ovf_shift = match bop {
                                IntBitOp::Shl(k) => k > 0 && !bit_un_proven(fx, fi, bop, x),
                                _ => false,
                            };
                            if need_ovf_shift {
                                let k = match bop {
                                    IntBitOp::Shl(amt) => amt,
                                    _ => 0,
                                };
                                let mult = 1i64 << (k as u32);
                                let mc = rewrite::new_val(
                                    f,
                                    fx,
                                    fi,
                                    ValType::I64,
                                    ValFact::SmallInt { lo: mult, hi: mult },
                                );
                                out.push(SsaInstr::ConstSmall { dst: mc, val: mult });
                                out.push(SsaInstr::Mul {
                                    dst: shadow[d],
                                    lhs: sx,
                                    rhs: mc,
                                    overflow: Some(BlockId(d_blk)),
                                });
                            } else {
                                out.push(SsaInstr::Prim {
                                    dsts: singleton(shadow[d]),
                                    op: PrimOp::IntBitOp(bop),
                                    args: singleton(sx),
                                    fail: None,
                                });
                            }
                            out.push(SsaInstr::BoxI64 { dst: ds[0], src: shadow[d] });
                            handled = true;
                        }
                        _ => {}
                    }
                }
                if !handled {
                    if let Some(cmp_i64) = rewrite_spec_cmp(&old[i], &shadow) {
                        out.push(cmp_i64);
                    } else {
                        out.push(ins);
                    }
                }
                i += 1;
            }
            f.blocks[b].instrs = out;
            ir::term_subst_uses(&mut f.blocks[b].term, &in_subst);
        }
        b += 1;
    }
    // Rewind advanced match contexts on deopt: positions read at the top of the header.
    q = 0;
    while q < restore.len() {
        let c = restore[q];
        let existing = header_position_read(f, h, c);
        let pos = if existing.0 != u32::MAX {
            existing
        } else {
            let pv = rewrite::new_val(f, fx, fi, ValType::Term, ValFact::Any);
            insert_position_read(f, h, c, pv);
            pv
        };
        f.blocks[d_blk as usize].instrs.push(SsaInstr::Prim {
            dsts: Vec::new(),
            op: PrimOp::BsSetPosition,
            args: pair(c, pos),
            fail: None,
        });
        q += 1;
    }
    // Contexts passed to the resume function as tails (after the rewind).
    q = 0;
    while q < ctx_idx.len() {
        let k = ctx_idx[q];
        let mut bi = 0;
        while bi < 2 {
            let blk = if bi == 0 { d_blk as usize } else { pf_blk as usize };
            let cur = match &f.blocks[blk].term {
                SsaTerm::TailCallDirect { args, .. } => args[k],
                _ => ValId(u32::MAX),
            };
            if cur.0 != u32::MAX {
                let t = rewrite::new_val(f, fx, fi, ValType::Term, ValFact::Any);
                f.blocks[blk].instrs.push(SsaInstr::Prim {
                    dsts: singleton(t),
                    op: PrimOp::BsGetTail,
                    args: singleton(cur),
                    fail: None,
                });
                if let SsaTerm::TailCallDirect { args, .. } = &mut f.blocks[blk].term {
                    args[k] = t;
                }
            }
            bi += 1;
        }
        q += 1;
    }
    Some(gid)
}

fn classify_spec_block(
    f: &SsaFunction, fi: usize, fx: &Facts, body: &BitSet, block: &SsaBlock, kinds: &mut [Kind],
) {
    let mut i = 0;
    while i < block.params.len() {
        mark_param_kind(f, block.params[i], kinds);
        i += 1;
    }
    i = 0;
    while i < block.instrs.len() {
        classify_spec_instr(f, fi, fx, body, &block.instrs[i], kinds);
        i += 1;
    }
}

fn comparison_operands(instr: &SsaInstr) -> (ValId, ValId) {
    match instr {
        SsaInstr::CmpLt { lhs, rhs, .. } | SsaInstr::CmpEq { lhs, rhs, .. } => (*lhs, *rhs),
        SsaInstr::Prim { op: PrimOp::Cmp(_), args, .. } if args.len() == 2 => (args[0], args[1]),
        _ => (ValId(u32::MAX), ValId(u32::MAX)),
    }
}

fn rewrite_spec_cmp(instr: &SsaInstr, shadow: &[ValId]) -> Option<SsaInstr> {
    let (dst, lhs, rhs, is_lt) = match instr {
        SsaInstr::CmpLt { dst, lhs, rhs } => (*dst, *lhs, *rhs, true),
        SsaInstr::CmpEq { dst, lhs, rhs } => (*dst, *lhs, *rhs, false),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::Cmp(c),
            args,
            fail: None,
        } if dsts.len() == 1
            && args.len() == 2
            && matches!(
                c,
                crate::ssa::CmpOp::Lt | crate::ssa::CmpOp::EqExact | crate::ssa::CmpOp::Eq
            ) =>
        {
            (dsts[0], args[0], args[1], *c == crate::ssa::CmpOp::Lt)
        }
        _ => return None,
    };
    let li = lhs.0 as usize;
    let ri = rhs.0 as usize;
    if li < shadow.len() && ri < shadow.len() {
        let sl = shadow[li];
        let sr = shadow[ri];
        if sl.0 != u32::MAX && sr.0 != u32::MAX {
            return Some(if is_lt {
                SsaInstr::CmpLt {
                    dst,
                    lhs: sl,
                    rhs: sr,
                }
            } else {
                SsaInstr::CmpEq {
                    dst,
                    lhs: sl,
                    rhs: sr,
                }
            });
        }
    }
    None
}

fn mark_comparison_inputs(
    f: &SsaFunction, defs: &[DefSite], body: &BitSet, speculated: &BitSet, checked: &mut BitSet,
    instr: &SsaInstr,
) {
    let (lhs, rhs) = comparison_operands(instr);
    if lhs.0 != u32::MAX {
        if speculated.contains(rhs.0 as usize) {
            mark_input(f, defs, body, checked, lhs);
        }
        if speculated.contains(lhs.0 as usize) {
            mark_input(f, defs, body, checked, rhs);
        }
    }
}

fn classify_spec_instr(
    f: &SsaFunction, fi: usize, fx: &Facts, body: &BitSet, instr: &SsaInstr, kinds: &mut [Kind],
) {
    let mut defs = Vec::new();
    ir::instr_defs(instr, &mut defs);
    if defs.len() == 1 {
        let dst = defs[0];
        let slot = dst.0 as usize;
        let kind = arith_kind(instr, &f.val_types, fx, fi);
        kinds[slot] = if kind == Kind::No
            && f.val_types[slot] == ValType::Term
            && facts::int_range(fx.val(fi, dst)).is_some()
            && arith_operand_in_body(f, fx, fi, body, dst)
        {
            Kind::Fix
        } else {
            kind
        };
    }
}

fn mark_param_kind(f: &SsaFunction, param: ValId, kind: &mut [Kind]) {
    let slot = param.0 as usize;
    if f.val_types[slot] == ValType::Term && !used_as_prim_operand(f, param) {
        kind[slot] = Kind::Param;
    }
}

/// Is `v` an operand of a primitive other than a comparison or integer bitwise op
/// (e.g. a match context)? Such a param is not an integer worth carrying unboxed.
fn used_as_prim_operand(f: &SsaFunction, v: ValId) -> bool {
    let mut hit = false;
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            if let SsaInstr::Prim { op, args, .. } = &f.blocks[b].instrs[i] {
                let ok_prim = matches!(op, PrimOp::Cmp(_) | PrimOp::IntBitOp(_))
                    || is_int_bit_bif(op);
                if !ok_prim {
                    let mut k = 0;
                    while k < args.len() {
                        if args[k] == v {
                            hit = true;
                        }
                        k += 1;
                    }
                }
            }
            i += 1;
        }
        b += 1;
    }
    hit
}

/// Insert `pos = BsGetPosition(c)` at the top of header `h`, after its re-boxed params.
#[allow(clippy::mem_replace_with_default)]
fn insert_position_read(f: &mut SsaFunction, h: usize, c: ValId, pos: ValId) {
    let old = core::mem::replace(&mut f.blocks[h].instrs, Vec::new());
    let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len() + 1);
    let mut k = 0;
    let mut lead = true;
    while k < old.len() {
        let is_box = match old[k] {
            SsaInstr::BoxI64 { .. } => true,
            _ => false,
        };
        if lead && !is_box {
            ni.push(SsaInstr::Prim {
                dsts: singleton(pos),
                op: PrimOp::BsGetPosition,
                args: singleton(c),
                fail: None,
            });
            lead = false;
        }
        ni.push(old[k].clone());
        k += 1;
    }
    if lead {
        ni.push(SsaInstr::Prim {
            dsts: singleton(pos),
            op: PrimOp::BsGetPosition,
            args: singleton(c),
            fail: None,
        });
    }
    f.blocks[h].instrs = ni;
}

/// A `BsGetPosition(c)` of header `h` executed before anything in `h` can move `c`
/// (`ValId(u32::MAX)` when none).
fn header_position_read(f: &SsaFunction, h: usize, c: ValId) -> ValId {
    let mut found = ValId(u32::MAX);
    let mut clean = true;
    let mut k = 0;
    while k < f.blocks[h].instrs.len() {
        let ins = &f.blocks[h].instrs[k];
        if clean && found.0 == u32::MAX {
            found = position_result(ins, c);
        }
        clean &= preserves_position(ins);
        k += 1;
    }
    found
}

fn position_result(instr: &SsaInstr, ctx: ValId) -> ValId {
    match instr {
        SsaInstr::Prim { op: PrimOp::BsGetPosition, dsts, args, .. }
            if args.len() == 1 && args[0] == ctx && dsts.len() == 1 => dsts[0],
        _ => ValId(u32::MAX),
    }
}

fn preserves_position(instr: &SsaInstr) -> bool {
    match instr {
        SsaInstr::Prim { .. } => bs_readonly(instr) || ir::is_pure(instr),
        SsaInstr::RedsCheck { .. } | SsaInstr::Line { .. } | SsaInstr::BoxI64 { .. } => true,
        _ => ir::is_pure(instr),
    }
}

/// Binary-match primitives that read but never change a match context.
fn bs_readonly(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::Prim { op, fail: None, .. } => matches!(
            op,
            PrimOp::BsGetPosition
                | PrimOp::BsEnsureAtLeast { .. }
                | PrimOp::BsEnsureExactly { .. }
                | PrimOp::BsTestTail { .. }
                | PrimOp::BsTestUnit { .. }
        ),
        _ => false,
    }
}

/// The match context a `bs_get` / `bs_skip` (no failure edge) advances.
fn bs_mutated_ctx(i: &SsaInstr) -> Option<ValId> {
    match i {
        SsaInstr::Prim {
            op: PrimOp::BsGet { .. } | PrimOp::BsSkip { .. },
            args,
            fail: None,
            ..
        } => {
            if args.is_empty() {
                None
            } else {
                Some(args[0])
            }
        }
        _ => None,
    }
}

/// Contexts advanced in the loop body, each either defined outside the body or a header
/// param whose every back edge passes the param itself. `None` when some is neither.
fn restorable_ctxs(
    f: &SsaFunction,
    defs: &[DefSite],
    edges: &[Vec<(u32, u32)>],
    body: &BitSet,
    h: usize,
) -> Option<Vec<ValId>> {
    let mut out: Vec<ValId> = Vec::new();
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        if body.contains(b) {
            let mut i = 0;
            while i < f.blocks[b].instrs.len() {
                if let Some(c) = bs_mutated_ctx(&f.blocks[b].instrs[i]) {
                    let mut seen = false;
                    let mut k = 0;
                    while k < out.len() {
                        if out[k] == c {
                            seen = true;
                        }
                        k += 1;
                    }
                    if !seen {
                        if can_restore_context(f, defs, edges, body, h, c) {
                            out.push(c);
                        } else {
                            ok = false;
                        }
                    }
                }
                i += 1;
            }
        }
        b += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

fn can_restore_context(
    f: &SsaFunction, defs: &[DefSite], edges: &[Vec<(u32, u32)>],
    body: &BitSet, header: usize, ctx: ValId,
) -> bool {
    let block = def_block(defs, ctx);
    if block == usize::MAX {
        return false;
    }
    if !body.contains(block) {
        return true;
    }
    match &defs[ctx.0 as usize] {
        DefSite::Param { block, idx } if *block as usize == header =>
            self_carried(f, edges, body, header, *idx as usize, ctx),
        _ => false,
    }
}

fn edge_arg_is(f: &SsaFunction, pred: u32, arm: u32, index: usize, value: ValId) -> bool {
    match rewrite::edge_arg(f, pred, arm, index) {
        Some(arg) => arg == value,
        None => false,
    }
}

/// Does every back edge (from the loop body) into `h` pass `c` itself at position `idx`?
fn self_carried(f: &SsaFunction, edges: &[Vec<(u32, u32)>], body: &BitSet, h: usize, idx: usize, c: ValId) -> bool {
    let es = &edges[h];
    let mut ok = true;
    let mut e = 0;
    while e < es.len() {
        if body.contains(es[e].0 as usize) && !edge_arg_is(f, es[e].0, es[e].1, idx, c) {
            ok = false;
        }
        e += 1;
    }
    ok
}

/// Is `v` an operand of a `Term` `Add/Sub/Mul` or bitwise op in the loop body?
fn arith_operand_in_body(
    f: &SsaFunction,
    fx: &Facts,
    fi: usize,
    body: &BitSet,
    v: ValId,
) -> bool {
    let mut hit = false;
    let mut b = 0;
    while b < f.blocks.len() {
        if body.contains(b) {
            let mut i = 0;
            while i < f.blocks[b].instrs.len() {
                match arith_kind(&f.blocks[b].instrs[i], &f.val_types, fx, fi) {
                    Kind::Arith(_, l, r) | Kind::BitBin(_, l, r) => {
                        if l == v || r == v {
                            hit = true;
                        }
                    }
                    Kind::BitUn(_, x) => {
                        if x == v {
                            hit = true;
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
        }
        b += 1;
    }
    hit
}

fn kind_uses_value(
    f: &SsaFunction, kind: &Kind, def: &DefSite, edges: &[Vec<(u32, u32)>], value: ValId,
) -> bool {
    match kind {
        Kind::Arith(_, lhs, rhs) | Kind::BitBin(_, lhs, rhs) => *lhs == value || *rhs == value,
        Kind::BitUn(_, x) => *x == value,
        Kind::Param => match def {
            DefSite::Param { block, idx } => param_receives(f, &edges[*block as usize], *idx as usize, value),
            _ => false,
        },
        _ => false,
    }
}

fn param_receives(f: &SsaFunction, edges: &[(u32, u32)], index: usize, value: ValId) -> bool {
    let mut seen = false;
    let mut e = 0;
    while e < edges.len() {
        let (pred, arm) = edges[e];
        seen |= edge_arg_is(f, pred, arm, index, value);
        e += 1;
    }
    seen
}

fn used_by_spec(kind: &[Kind], s: &BitSet, defs: &[DefSite], edges: &[Vec<(u32, u32)>], f: &SsaFunction, v: ValId) -> bool {
    let mut used = false;
    let mut x = 0;
    while x < kind.len() {
        if s.contains(x) {
            used |= kind_uses_value(f, &kind[x], &defs[x], edges, v);
        }
        x += 1;
    }
    used
}

fn append(dst: &mut Vec<ValId>, src: &[ValId]) {
    let mut k = 0;
    while k < src.len() {
        dst.push(src[k]);
        k += 1;
    }
}

fn int_or_any(f: ValFact) -> ValFact {
    if facts::int_range(f).is_some() {
        f
    } else {
        ValFact::Any
    }
}

fn proven(fx: &Facts, fi: usize, op: u8, l: ValId, r: ValId) -> bool {
    match (facts::int_range(fx.val(fi, l)), facts::int_range(fx.val(fi, r))) {
        (Some(a), Some(b)) => facts::arith_interval(op, a, b).is_some(),
        _ => false,
    }
}

fn bit_bin_proven(fx: &Facts, fi: usize, l: ValId, r: ValId) -> bool {
    facts::int_range(fx.val(fi, l)).is_some() && facts::int_range(fx.val(fi, r)).is_some()
}

fn bit_un_proven(fx: &Facts, fi: usize, bop: IntBitOp, x: ValId) -> bool {
    let xf = fx.val(fi, x);
    match bop {
        IntBitOp::Shl(k) => {
            facts::int_range(facts::shift_fact(
                xf,
                ValFact::SmallInt {
                    lo: k as i64,
                    hi: k as i64,
                },
                true,
            ))
            .is_some()
        }
        _ => facts::int_range(xf).is_some(),
    }
}

/// Speculated value, or a `Term` value defined outside the loop body.
fn ok_operand(f: &SsaFunction, defs: &[DefSite], body: &BitSet, s: &BitSet, v: ValId) -> bool {
    let i = v.0 as usize;
    if s.contains(i) {
        return true;
    }
    let db = def_block(defs, v);
    db != usize::MAX && !body.contains(db) && f.val_types[i] == ValType::Term
}

fn mark_input(f: &SsaFunction, defs: &[DefSite], body: &BitSet, checked: &mut BitSet, v: ValId) {
    let db = def_block(defs, v);
    if db == usize::MAX || body.contains(db) || f.val_types[v.0 as usize] != ValType::Term {
        return;
    }
    if !free_input(f, &defs[v.0 as usize]) {
        checked.insert(v.0 as usize);
    }
}

fn free_input(f: &SsaFunction, def: &DefSite) -> bool {
    match def {
        DefSite::Instr { block, idx } => is_box_or_const(&f.blocks[*block as usize].instrs[*idx as usize], &f.val_types),
        _ => false,
    }
}

fn is_box_or_const(instr: &SsaInstr, types: &[ValType]) -> bool {
    match instr {
        SsaInstr::BoxI64 { .. } => true,
        SsaInstr::ConstSmall { dst, .. } => types[dst.0 as usize] == ValType::Term,
        _ => false,
    }
}

fn mark_outer(defs: &[DefSite], region: &BitSet, outer: &mut BitSet, uses: &[ValId]) {
    let mut k = 0;
    while k < uses.len() {
        let db = def_block(defs, uses[k]);
        if db != usize::MAX && !region.contains(db) {
            outer.insert(uses[k].0 as usize);
        }
        k += 1;
    }
}

fn mark_block_outer(
    block: &SsaBlock, defs: &[DefSite], region: &BitSet, outer: &mut BitSet, uses: &mut Vec<ValId>,
) {
    let mut i = 0;
    while i < block.instrs.len() {
        uses.resize(0, ValId(0));
        ir::instr_uses(&block.instrs[i], uses);
        mark_outer(defs, region, outer, uses);
        i += 1;
    }
    uses.resize(0, ValId(0));
    ir::term_uses(&block.term, uses);
    mark_outer(defs, region, outer, uses);
}

/// Generic resume function: entry `(H params', outer values)` -> clone of the region.
fn build_resume(
    p: &mut SsaProgram,
    fi: usize,
    fx: &mut Facts,
    h: usize,
    region: &BitSet,
    outer: &[ValId],
    ctx_params: &[usize],
) -> usize {
    let f = &p.functions[fi];
    let n = f.blocks.len();
    let gid = p.functions.len();
    let mut map: Vec<u32> = Vec::new();
    map.resize(n, 0);
    let mut next: u32 = 1;
    let mut b = 0;
    while b < n {
        if region.contains(b) {
            map[b] = next;
            next += 1;
        }
        b += 1;
    }
    let mut val_types = f.val_types.clone();
    let mut vals = fx.vals[fi].clone();
    let hp = f.blocks[h].params.clone();
    let mut fresh: Vec<ValId> = Vec::with_capacity(hp.len());
    let mut q = 0;
    while q < hp.len() {
        fresh.push(ValId(val_types.len() as u32));
        val_types.push(f.val_types[hp[q].0 as usize]);
        vals.push(fx.val(fi, hp[q]));
        q += 1;
    }
    let mut params = fresh.clone();
    append(&mut params, outer);
    let mut ptypes: Vec<ValType> = Vec::with_capacity(params.len());
    q = 0;
    while q < params.len() {
        ptypes.push(val_types[params[q].0 as usize]);
        q += 1;
    }
    // Match contexts arrive as the remaining tail (a bitstring) and are started again here,
    // so no context crosses the function boundary (see the deopt block of `spec_one`).
    let mut entry: Vec<SsaInstr> = Vec::new();
    let mut jargs = fresh.clone();
    let unreach = next;
    q = 0;
    while q < ctx_params.len() {
        let k = ctx_params[q];
        let c2 = ValId(val_types.len() as u32);
        val_types.push(ValType::Term);
        vals.push(ValFact::Any);
        entry.push(SsaInstr::Prim {
            dsts: singleton(c2),
            op: PrimOp::BsStartMatch,
            args: singleton(fresh[k]),
            fail: Some(BlockId(unreach)),
        });
        jargs[k] = c2;
        q += 1;
    }
    let mut blocks: Vec<SsaBlock> = Vec::with_capacity(next as usize + 1);
    blocks.push(SsaBlock {
        id: BlockId(0),
        params: params.clone(),
        instrs: entry,
        term: SsaTerm::Jump { target: BlockId(map[h]), args: jargs },
    });
    b = 0;
    while b < n {
        if region.contains(b) {
            let mut blk = f.blocks[b].clone();
            blk.id = BlockId(map[b]);
            let mut i = 0;
            while i < blk.instrs.len() {
                ir::instr_remap_blocks(&mut blk.instrs[i], &map);
                i += 1;
            }
            ir::term_remap_blocks(&mut blk.term, &map);
            blocks.push(blk);
        }
        b += 1;
    }
    if !ctx_params.is_empty() {
        blocks.push(SsaBlock {
            id: BlockId(unreach),
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::Unreachable,
        });
    }
    let nf = SsaFunction {
        id: FuncId(gid as u32),
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: params.len() as u16,
        conv: CallConv::UnboxedWorker,
        param_types: ptypes,
        ret_types: f.ret_types.clone(),
        blocks,
        val_types,
    };
    let rets = fx.rets[fi].clone();
    p.functions.push(nf);
    fx.vals.push(vals);
    fx.rets.push(rets);
    fx.exec.push(BitSet::new(0));
    fx.reset_exec_one(p, gid);
    gid
}

// ---------------------------------------------------------------------------------
// Counted-loop unrolling of speculative `I64` loops.
//
// A single-block body `B` of a speculated loop with header
// `H(n, ..) { RedsCheck{c}; t = CmpEq(n, c0); Branch t -> exit | B }` whose instructions are
// plain `I64` arithmetic (side exits only to one deopt block `D` that reads nothing but
// `H`'s parameters and values from outside the loop) and that steps by a nonzero constant
// delta is
// given an unrolled copy in front of it:
//
//   H4(n, ..) { guard n and the exit value; Branch remainder -> H(n, ..) | B4 }
//   B4        { RedsCheck{c * K}; B[iter 0]; ..; B[iter K-1]; Jump H4(..) }
//   D4        { Jump H(n, ..) }   (binary-match loops: D with H's parameters replaced by H4's)
//
// * For a descending counter, `n >= c0 - K*delta` puts the entire group at or above
//   `c0`, with equality permitted only after the final step. The ascending guard is
//   `n <= c0 - K*delta`. Both guards make the omitted tests false and the steps safe.
//   Other checked ops keep their overflow exits to `D4`.
// * `D4` restarts the whole group in the scalar loop `H` from the state at the start of the
//   group: the body is pure arithmetic, so the replay is unobservable except for charging
//   up to `K` reductions twice (same argument as the speculation itself); the scalar loop
//   re-runs the iterations before the failing one and fails into `D` with that iteration's
//   state, as the input does, so the exit needs nothing of `D` (for the cut validator it is a
//   silent stutter path back to `H`).
// * Reductions: one `RedsCheck{c * K}` per group charges exactly what the `K` original
//   iterations charge, so preemption points (`yields`) are preserved; every cycle through
//   `B4` passes the check, the remainder loop keeps `H`'s own check.
// * Inside `B4` the counter of copy `j` is `n + j*delta` computed from the group start (no chain
//   of dependent steps), and loop-carried sums `acc' = acc + x` (`reductions`) add their `K`
//   addends pairwise and the total once (`tree_sum`): with checked adds any intermediate
//   overflow deopts to the group start (exact), with unchecked ones two's-complement addition
//   is associative. The last counter step is placed last, once the group-start counter is dead.
// * Binary-match loops (`bs_loop`): the header test is `bs_ensure_at_least(c, b, u)` on a
//   context the body advances by fixed-size integer `bs_get`s (`S` bits per iteration); the
//   group test `bs_ensure_at_least(c, (K-1)*S + b, u)` implies the `K` per-iteration ones
//   (`S` a multiple of `u`); their `D4` is `D` from the group start, which rewinds `c` to the
//   group start like `D` rewinds it to the iteration start (restarting at `H` would need that
//   rewind first).
//
// Runs in the final, fact-independent stage (`rewrite::forward_single_pred_params`).

/// Unroll factor of counted speculative loops.
pub const UNROLL_K: i64 = 4;

/// Value of `v` when it is defined by an `I64` `ConstSmall`.
fn i64_const(f: &SsaFunction, defs: &[DefSite], v: ValId) -> Option<i64> {
    let i = v.0 as usize;
    if i >= defs.len() || f.val_types[i] != ValType::I64 {
        return None;
    }
    match &defs[i] {
        DefSite::Instr { block, idx } => match &f.blocks[*block as usize].instrs[*idx as usize] {
            SsaInstr::ConstSmall { val, .. } => Some(*val),
            _ => None,
        },
        _ => None,
    }
}

/// Instructions allowed in an unrollable body (pure `I64` arithmetic).
fn unroll_instr_ok(f: &SsaFunction, i: &SsaInstr) -> bool {
    match i {
        SsaInstr::Line { .. } | SsaInstr::ConstSmall { .. } => true,
        SsaInstr::Add { dst, .. } | SsaInstr::Sub { dst, .. } | SsaInstr::Mul { dst, .. } => {
            f.val_types[dst.0 as usize] == ValType::I64
        }
        SsaInstr::Prim {
            op: PrimOp::IntBitOp(_),
            fail: None,
            ..
        } => true,
        _ => false,
    }
}

fn map_val(map: &[ValId], v: ValId) -> ValId {
    let i = v.0 as usize;
    if i < map.len() {
        map[i]
    } else {
        v
    }
}

/// Does `v` belong to the loop (defined in `body`) without being one of `allowed`?
fn loop_val_outside(defs: &[DefSite], body: &BitSet, allowed: &[ValId], v: ValId) -> bool {
    let db = def_block(defs, v);
    if db == usize::MAX || !body.contains(db) {
        return false;
    }
    let mut k = 0;
    let mut ok = false;
    while k < allowed.len() {
        if allowed[k] == v {
            ok = true;
        }
        k += 1;
    }
    !ok
}

/// Every loop value read by block `d` is one of `allowed` (the header parameters).
fn deopt_reads_ok(f: &SsaFunction, defs: &[DefSite], body: &BitSet, allowed: &[ValId], d: usize) -> bool {
    let blk = &f.blocks[d];
    let mut uses: Vec<ValId> = Vec::new();
    let mut i = 0;
    while i < blk.instrs.len() {
        ir::instr_uses(&blk.instrs[i], &mut uses);
        i += 1;
    }
    ir::term_uses(&blk.term, &mut uses);
    let mut ok = blk.params.is_empty();
    let mut k = 0;
    while k < uses.len() {
        if loop_val_outside(defs, body, allowed, uses[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// The analysis of an unrollable counted loop.
struct Counted {
    h: usize,
    b: usize,
    /// Index of the counter among `H`'s parameters.
    j: usize,
    /// Boundary at which the entire group can still execute.
    group_limit: i64,
    descending: bool,
    /// Operand of the original addition or subtraction.
    step_amount: i64,
    /// `H`'s `RedsCheck` cost.
    cost: u32,
    /// Counter step instruction index in `B`.
    step: usize,
    /// Deopt block (`usize::MAX` = none).
    d: usize,
    /// Binary-match loops (`bs_ctx != usize::MAX`): `H` tests `bs_ensure_at_least(ctx, bits,
    /// unit)` on its parameter `bs_ctx`, the body takes `bs_step` bits per iteration.
    bs_ctx: usize,
    bs_bits: u64,
    bs_unit: u32,
    bs_step: u64,
}

/// Header of a loop candidate: `RedsCheck{cost}` first, the loop test last, constants, line
/// markers and (`bs_ok`) match-position reads in between. Returns the cost.
fn header_ok(f: &SsaFunction, h: usize, bs_ok: bool) -> Option<u32> {
    let hb = &f.blocks[h];
    let ni = hb.instrs.len();
    if ni < 2 {
        return None;
    }
    let cost = header_reduction_cost(&hb.instrs[0]);
    if cost > 0 && cost <= 64 && allowed_header_body(&hb.instrs, bs_ok) {
        Some(cost)
    } else {
        None
    }
}

fn header_reduction_cost(instr: &SsaInstr) -> u32 {
    match instr {
        SsaInstr::RedsCheck { cost } => *cost,
        _ => 0,
    }
}

fn allowed_header_body(instrs: &[SsaInstr], bs_ok: bool) -> bool {
    let mut ok = true;
    let mut i = 1;
    while i + 1 < instrs.len() {
        ok &= allowed_header_instr(&instrs[i], bs_ok);
        i += 1;
    }
    ok
}

fn allowed_header_instr(instr: &SsaInstr, bs_ok: bool) -> bool {
    match instr {
        SsaInstr::ConstSmall { .. } | SsaInstr::Line { .. } => true,
        SsaInstr::Prim { op: PrimOp::BsGetPosition, fail: None, .. } => bs_ok,
        _ => false,
    }
}

fn count_blocks(body: &BitSet, n: usize) -> usize {
    let mut c = 0;
    let mut q = 0;
    while q < n {
        if body.contains(q) {
            c += 1;
        }
        q += 1;
    }
    c
}

fn last_index(values: &[ValId], value: ValId) -> usize {
    let mut index = 0;
    let mut found = usize::MAX;
    while index < values.len() {
        found = if values[index] == value { index } else { found };
        index += 1;
    }
    found
}

/// Values defined by `H` between its `RedsCheck` and its test (readable by the deopt block).
fn header_defs(f: &SsaFunction, h: usize) -> Vec<ValId> {
    let hb = &f.blocks[h];
    let mut out = hb.params.clone();
    let mut q = 1;
    while q + 1 < hb.instrs.len() {
        ir::instr_defs(&hb.instrs[q], &mut out);
        q += 1;
    }
    out
}

fn reads_position(instr: &SsaInstr, ctx: ValId, position: ValId) -> bool {
    match instr {
        SsaInstr::Prim { op: PrimOp::BsGetPosition, args, dsts, .. } =>
            args.len() == 1 && args[0] == ctx && dsts.len() == 1 && dsts[0] == position,
        _ => false,
    }
}

/// Does deopt block `d` rewind context `c` to a position read in `H` (`BsGetPosition(c)`)?
fn deopt_rewinds(f: &SsaFunction, h: usize, d: usize, c: ValId) -> bool {
    let hb = &f.blocks[h];
    let db = &f.blocks[d];
    let mut found = false;
    let mut i = 0;
    while i < db.instrs.len() {
        found |= rewinds_to_header_read(&db.instrs[i], &hb.instrs, c);
        i += 1;
    }
    found
}

fn rewinds_to_header_read(instr: &SsaInstr, header: &[SsaInstr], ctx: ValId) -> bool {
    match instr {
        SsaInstr::Prim { op: PrimOp::BsSetPosition, args, .. }
            if args.len() == 2 && args[0] == ctx => {
                let position = args[1];
                let mut found = false;
                let mut i = 0;
                while i < header.len() {
                    found |= reads_position(&header[i], ctx, position);
                    i += 1;
                }
                found
            }
        _ => false,
    }
}

/// A binary-match loop: `H(.., c, ..) { RedsCheck; [pos = bs_get_position(c)]; ok =
/// bs_ensure_at_least(c, b, u); Branch ok -> B | exit }`, `B` = fixed-size integer `bs_get`s
/// on `c` (no failure edge: the ensure covers them) and `I64` arithmetic / unboxing with side
/// exits to one deopt block that rewinds `c` to `pos`, then `Jump H(.., c, ..)`.
/// The group guard `bs_ensure_at_least(c, (K-1)*S + b, u)` (`S` bits per iteration, `S % u ==
/// 0`) implies the `K` per-iteration ensures, which the copies therefore drop.
#[allow(clippy::question_mark)]
fn bs_loop(f: &SsaFunction, defs: &[DefSite], body: &BitSet, h: usize) -> Option<Counted> {
    let Some(cost) = header_ok(f, h, true) else {
        return None;
    };
    let hb = &f.blocks[h];
    let ni = hb.instrs.len();
    let (t, c, bits, unit) = match &hb.instrs[ni - 1] {
        SsaInstr::Prim { op: PrimOp::BsEnsureAtLeast { bits, unit }, dsts, args, fail: None } => {
            if dsts.len() != 1 || args.len() != 1 {
                return None;
            }
            (dsts[0], args[0], *bits, *unit)
        }
        _ => return None,
    };
    let b = match &hb.term {
        SsaTerm::Branch { cond, then_bb, then_args, else_bb, .. } => {
            if *cond != t || !body.contains(then_bb.0 as usize) || body.contains(else_bb.0 as usize) || !then_args.is_empty() {
                return None;
            }
            then_bb.0 as usize
        }
        _ => return None,
    };
    if b == h || !f.blocks[b].params.is_empty() || count_blocks(body, f.blocks.len()) != 2 || unit == 0 {
        return None;
    }
    let pc = last_index(&hb.params, c);
    if pc == usize::MAX {
        return None;
    }
    let bb = &f.blocks[b];
    match &bb.term {
        SsaTerm::Jump { target, args } => {
            if target.0 as usize != h || args.len() != hb.params.len() || args[pc] != c {
                return None;
            }
        }
        _ => return None,
    }
    let mut d = usize::MAX;
    let mut step: u64 = 0;
    let mut ok = true;
    let mut i = 0;
    while i < bb.instrs.len() {
        let ins = &bb.instrs[i];
        match bs_body_step(f, defs, ins, c) {
            Some(n) => step += n,
            None => ok = false,
        }
        if let Some(e) = ir::instr_side_exit(ins) {
            let e = e.0 as usize;
            if body.contains(e) || (d != usize::MAX && d != e) {
                ok = false;
            }
            d = e;
        }
        let mut uses: Vec<ValId> = Vec::new();
        ir::instr_uses(ins, &mut uses);
        if count_in(t, &uses) != 0 {
            ok = false;
        }
        i += 1;
    }
    if !ok || step == 0 || !step.is_multiple_of(unit as u64) || bits > step || d == usize::MAX {
        return None;
    }
    let allowed = header_defs(f, h);
    if !deopt_reads_ok(f, defs, body, &allowed, d) || !deopt_rewinds(f, h, d, c) {
        return None;
    }
    Some(Counted {
        h,
        b,
        j: pc,
        group_limit: 0,
        descending: false,
        step_amount: 1,
        cost,
        step: usize::MAX,
        d,
        bs_ctx: pc,
        bs_bits: bits,
        bs_unit: unit,
        bs_step: step,
    })
}

fn bs_body_step(f: &SsaFunction, defs: &[DefSite], instr: &SsaInstr, ctx: ValId) -> Option<u64> {
    match instr {
        SsaInstr::Prim {
            op: PrimOp::BsGet { kind: crate::ssa::BsKind::Integer, unit, .. },
            args, dsts, fail: None,
        } => {
            if args.len() != 2 {
                return None;
            }
            let size = i64_const_any(f, defs, args[1]);
            match size {
                Some(n) if args[0] == ctx && dsts.len() == 1 && n > 0 && n <= 64 && *unit == 1 =>
                    Some(n as u64),
                _ => None,
            }
        }
        SsaInstr::UnboxI64 { .. } => Some(0),
        _ if unroll_instr_ok(f, instr) => Some(0),
        _ => None,
    }
}

/// Value of a `ConstSmall` of any type (the size operand of `bs_get` is a `Term`).
fn i64_const_any(f: &SsaFunction, defs: &[DefSite], v: ValId) -> Option<i64> {
    let i = v.0 as usize;
    if i >= defs.len() {
        return None;
    }
    match &defs[i] {
        DefSite::Instr { block, idx } => match &f.blocks[*block as usize].instrs[*idx as usize] {
            SsaInstr::ConstSmall { val, .. } => Some(*val),
            _ => None,
        },
        _ => None,
    }
}

#[allow(clippy::question_mark)]
fn counted_loop(f: &SsaFunction, defs: &[DefSite], body: &BitSet, h: usize) -> Option<Counted> {
    let hb = &f.blocks[h];
    let ni = hb.instrs.len();
    if ni < 2 {
        return None;
    }
    let cost = match &hb.instrs[0] {
        SsaInstr::RedsCheck { cost } => *cost,
        _ => return None,
    };
    let (t, x, y) = match &hb.instrs[ni - 1] {
        SsaInstr::CmpEq { dst, lhs, rhs } => (*dst, *lhs, *rhs),
        _ => return None,
    };
    // In between: constants (cloned into H4) and line markers only.
    let mut q = 1;
    let mut hdr_ok = true;
    while q + 1 < ni {
        match &hb.instrs[q] {
            SsaInstr::ConstSmall { .. } | SsaInstr::Line { .. } => {}
            _ => hdr_ok = false,
        }
        q += 1;
    }
    if !hdr_ok {
        return None;
    }
    let (cond, then_bb, then_args, else_bb, else_args) = match &hb.term {
        SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } => {
            (*cond, then_bb.0 as usize, then_args, else_bb.0 as usize, else_args)
        }
        _ => return None,
    };
    if cond != t || cost == 0 || cost > 64 {
        return None;
    }
    // Exactly one arm stays in the loop, into a parameterless body block.
    // (`then` = the counter reached its exit value.)
    if !body.contains(else_bb) || body.contains(then_bb) || !else_args.is_empty() {
        return None;
    }
    let _ = then_args;
    let b = else_bb;
    if b == h || !f.blocks[b].params.is_empty() {
        return None;
    }
    // Two-block loop.
    let mut nbody = 0;
    let mut q = 0;
    while q < f.blocks.len() {
        if body.contains(q) {
            nbody += 1;
        }
        q += 1;
    }
    if nbody != 2 {
        return None;
    }
    // Counter: a header parameter compared with an outer `I64` constant.
    let (n, c0) = match i64_const(f, defs, y) {
        Some(c) => (x, c),
        None => match i64_const(f, defs, x) {
            Some(c) => (y, c),
            None => return None,
        },
    };
    let mut j = usize::MAX;
    q = 0;
    while q < hb.params.len() {
        if hb.params[q] == n {
            j = q;
        }
        q += 1;
    }
    if j == usize::MAX || f.val_types[n.0 as usize] != ValType::I64 {
        return None;
    }
    let bb = &f.blocks[b];
    let jargs = match &bb.term {
        SsaTerm::Jump { target, args } => {
            if target.0 as usize != h || args.len() != hb.params.len() {
                return None;
            }
            args
        }
        _ => return None,
    };
    // Body: pure I64 arithmetic with side exits to a single deopt block.
    let mut d = usize::MAX;
    let mut step = usize::MAX;
    let mut step_amount = 0;
    let mut subtract = false;
    let mut ok = true;
    let mut i = 0;
    while i < bb.instrs.len() {
        let ins = &bb.instrs[i];
        if !unroll_instr_ok(f, ins) {
            ok = false;
        }
        if let Some(e) = ir::instr_side_exit(ins) {
            let e = e.0 as usize;
            if body.contains(e) || (d != usize::MAX && d != e) {
                ok = false;
            }
            d = e;
        }
        let mut uses: Vec<ValId> = Vec::new();
        ir::instr_uses(ins, &mut uses);
        ok &= count_in(t, &uses) == 0;
        let (is_subtract, amount) = counter_step(f, defs, ins, jargs[j], n);
        subtract |= is_subtract;
        if let Some(amount) = amount {
            step = i;
            step_amount = amount;
        }
        i += 1;
    }
    if !ok || step == usize::MAX || step_amount == 0 {
        return None;
    }
    let Some(group_step) = step_amount.checked_mul(UNROLL_K) else {
        return None;
    };
    let limit = if subtract { c0.checked_add(group_step) } else { c0.checked_sub(group_step) };
    let Some(group_limit) = limit else {
        return None;
    };
    let descending = if group_step > 0 { subtract } else if group_step < 0 { !subtract } else { false };
    let mut allowed = hb.params.clone();
    q = 1;
    while q + 1 < ni {
        ir::instr_defs(&hb.instrs[q], &mut allowed);
        q += 1;
    }
    if d != usize::MAX && !deopt_reads_ok(f, defs, body, &allowed, d) {
        return None;
    }
    Some(Counted {
        h, b, j, group_limit, descending, step_amount, cost, step, d,
        bs_ctx: usize::MAX, bs_bits: 0, bs_unit: 0, bs_step: 0,
    })
}

/// A fresh value of type `ty`. Unrolling runs after all fact-driven passes (see
/// `unroll_counted`), so no fact is recorded: missing facts read as `ValFact::Any`.
fn counter_step(
    f: &SsaFunction, defs: &[DefSite], instr: &SsaInstr, next: ValId, counter: ValId,
) -> (bool, Option<i64>) {
    match instr {
        SsaInstr::Sub { dst, lhs, rhs, .. } if *dst == next && *lhs == counter =>
            (true, i64_const(f, defs, *rhs)),
        SsaInstr::Add { dst, lhs, rhs, .. } if *dst == next => {
            let amount = if *lhs == counter {
                i64_const(f, defs, *rhs)
            } else if *rhs == counter {
                i64_const(f, defs, *lhs)
            } else {
                None
            };
            (false, amount)
        }
        _ => (false, None),
    }
}

fn push_val(f: &mut SsaFunction, ty: ValType) -> ValId {
    let v = ValId(f.val_types.len() as u32);
    f.val_types.push(ty);
    v
}

fn fresh_like(f: &mut SsaFunction, v: ValId) -> ValId {
    let ty = f.val_types[v.0 as usize];
    push_val(f, ty)
}

/// Clone instruction `ins` with fresh defs, recording them in `map`.
fn clone_with_fresh_defs(f: &mut SsaFunction, ins: &SsaInstr, map: &mut [ValId]) -> SsaInstr {
    let mut c = ins.clone();
    ir::instr_subst_uses(&mut c, map);
    let mut defs: Vec<ValId> = Vec::new();
    ir::instr_defs(ins, &mut defs);
    let mut k = 0;
    while k < defs.len() {
        let nv = fresh_like(f, defs[k]);
        map[defs[k].0 as usize] = nv;
        k += 1;
    }
    ir::instr_subst_defs(&mut c, map);
    c
}

/// Loop-carried reductions of the body: `red[r] = k` when `H` parameter `r` is only read by
/// body instruction `k`, an `Add` of it and a value not derived from it, whose result is
/// passed back as parameter `r` and read nowhere else (`usize::MAX` = not a reduction).
fn reductions(f: &SsaFunction, h: usize, b: usize, j: usize) -> Vec<usize> {
    let hp = &f.blocks[h].params;
    let bb = &f.blocks[b];
    let jargs: &[ValId] = match &bb.term {
        SsaTerm::Jump { args, .. } => args,
        _ => &[],
    };
    let mut red: Vec<usize> = Vec::new();
    red.resize(hp.len(), usize::MAX);
    let mut r = 0;
    while r < hp.len() && jargs.len() == hp.len() {
        if r != j {
            red[r] = reduction_of(bb, jargs, hp[r], jargs[r]);
        }
        r += 1;
    }
    red
}

fn count_in(v: ValId, xs: &[ValId]) -> usize {
    let mut n = 0;
    let mut k = 0;
    while k < xs.len() {
        if xs[k] == v {
            n += 1;
        }
        k += 1;
    }
    n
}

fn is_reduction_add(instr: &SsaInstr, input: ValId, result: ValId) -> bool {
    match instr {
        SsaInstr::Add { dst, lhs, rhs, .. } => *dst == result && (*lhs == input) != (*rhs == input),
        _ => false,
    }
}

fn reduction_of(bb: &SsaBlock, jargs: &[ValId], a: ValId, a2: ValId) -> usize {
    let mut site = usize::MAX;
    let mut a_uses = 0;
    let mut a2_uses = 0;
    let mut i = 0;
    while i < bb.instrs.len() {
        let mut uses: Vec<ValId> = Vec::new();
        ir::instr_uses(&bb.instrs[i], &mut uses);
        a_uses += count_in(a, &uses);
        a2_uses += count_in(a2, &uses);
        site = if is_reduction_add(&bb.instrs[i], a, a2) { i } else { site };
        i += 1;
    }
    if site == usize::MAX || a_uses != 1 || a2_uses != 0 || count_in(a, jargs) != 0 || count_in(a2, jargs) != 1 {
        usize::MAX
    } else {
        site
    }
}

/// `true` when the instruction index `i` is one of `red`'s sites.
fn is_red_site(red: &[usize], i: usize) -> bool {
    let mut k = 0;
    let mut found = false;
    while k < red.len() {
        if red[k] == i {
            found = true;
        }
        k += 1;
    }
    found
}

/// Pairwise (balanced) sum of `xs` with `Add`s of side exit `ovf`, appended to `out`.
fn tree_sum(f: &mut SsaFunction, out: &mut Vec<SsaInstr>, xs: &[ValId], ovf: Option<BlockId>) -> ValId {
    let mut level: Vec<ValId> = xs.to_vec();
    while level.len() > 1 {
        let mut next: Vec<ValId> = Vec::with_capacity(level.len() / 2 + 1);
        let mut k = 0;
        while k + 1 < level.len() {
            let d = push_val(f, ValType::I64);
            out.push(SsaInstr::Add { dst: d, lhs: level[k], rhs: level[k + 1], overflow: ovf });
            next.push(d);
            k += 2;
        }
        if k < level.len() {
            next.push(level[k]);
        }
        level = next;
    }
    level[0]
}

fn unroll_one(f: &mut SsaFunction, c: &Counted) {
    let n0 = f.val_types.len();
    let h = c.h;
    let hp = f.blocks[h].params.clone();
    let body_instrs = f.blocks[c.b].instrs.clone();
    let jargs = match &f.blocks[c.b].term {
        SsaTerm::Jump { args, .. } => args.clone(),
        _ => Vec::new(),
    };
    let red = reductions(f, h, c.b, c.j);
    let h4 = f.blocks.len();
    let b4 = h4 + 1;
    let d4 = if c.d == usize::MAX { usize::MAX } else { h4 + 2 };
    let d4_exit = if d4 == usize::MAX { None } else { Some(BlockId(d4 as u32)) };
    // H4 parameters.
    let mut p4: Vec<ValId> = Vec::with_capacity(hp.len());
    let mut q = 0;
    while q < hp.len() {
        let v = fresh_like(f, hp[q]);
        p4.push(v);
        q += 1;
    }
    // H4: H's constants (fresh), cumulative step constants, and the guard.
    let mut hmap = rewrite::identity_subst(n0);
    q = 0;
    while q < hp.len() {
        hmap[hp[q].0 as usize] = p4[q];
        q += 1;
    }
    let hinstrs = f.blocks[h].instrs.clone();
    let nh = hinstrs.len();
    let mut h4i: Vec<SsaInstr> = Vec::with_capacity(nh + UNROLL_K as usize + 2);
    let mut cmp_ty = ValType::Bool;
    q = 1;
    while q < nh {
        match &hinstrs[q] {
            SsaInstr::ConstSmall { .. } => {
                let ni = clone_with_fresh_defs(f, &hinstrs[q], &mut hmap);
                h4i.push(ni);
            }
            SsaInstr::Prim { op: PrimOp::BsGetPosition, .. } => {
                if q + 1 < nh {
                    let ni = clone_with_fresh_defs(f, &hinstrs[q], &mut hmap);
                    h4i.push(ni);
                }
            }
            SsaInstr::CmpEq { dst, .. } => cmp_ty = f.val_types[dst.0 as usize],
            _ => {}
        }
        q += 1;
    }
    let is_bs = c.bs_ctx != usize::MAX;
    let mut steps: Vec<ValId> = Vec::with_capacity(UNROLL_K as usize);
    let mut it: i64 = 1;
    while it <= UNROLL_K {
        let kv = push_val(f, ValType::I64);
        h4i.push(SsaInstr::ConstSmall { dst: kv, val: it * c.step_amount });
        steps.push(kv);
        it += 1;
    }
    let t4;
    if is_bs {
        // Room for the whole group: `(K-1)*S + b` bits (multiple-of-unit remainder kept).
        let bty = match &hinstrs[nh - 1] {
            SsaInstr::Prim { dsts, .. } => f.val_types[dsts[0].0 as usize],
            _ => ValType::Bool,
        };
        t4 = push_val(f, bty);
        h4i.push(SsaInstr::Prim {
            dsts: singleton(t4),
            op: PrimOp::BsEnsureAtLeast { bits: (UNROLL_K as u64 - 1) * c.bs_step + c.bs_bits, unit: c.bs_unit },
            args: singleton(p4[c.bs_ctx]),
            fail: None,
        });
    } else {
        let kc = push_val(f, ValType::I64);
        t4 = push_val(f, cmp_ty);
        h4i.push(SsaInstr::ConstSmall { dst: kc, val: c.group_limit });
        let (lhs, rhs) = if c.descending { (p4[c.j], kc) } else { (kc, p4[c.j]) };
        h4i.push(SsaInstr::CmpLt { dst: t4, lhs, rhs });
    }
    // Unrolled body: iteration `it` sees the counter after `it` steps (one op from the group
    // start, no chain); reductions collect their addends and are summed pairwise at the end.
    let mut map = hmap.clone();
    let mut cur = p4.clone();
    let mut addends: Vec<Vec<ValId>> = Vec::new();
    addends.resize(hp.len(), Vec::new());
    let mut red_ovf: Vec<Option<BlockId>> = Vec::new();
    red_ovf.resize(hp.len(), None);
    let mut instrs: Vec<SsaInstr> = Vec::with_capacity(4 + body_instrs.len() * UNROLL_K as usize);
    instrs.push(SsaInstr::RedsCheck { cost: c.cost * UNROLL_K as u32 });
    let mut uses: Vec<ValId> = Vec::new();
    let mut i0 = 0;
    while i0 < body_instrs.len() {
        ir::instr_uses(&body_instrs[i0], &mut uses);
        i0 += 1;
    }
    let step_read = count_in(jargs[c.j], &uses) != 0;
    let mut last_step: Option<SsaInstr> = None;
    let mut iu: usize = 0;
    while iu < UNROLL_K as usize {
        q = 0;
        while q < hp.len() {
            map[hp[q].0 as usize] = cur[q];
            q += 1;
        }
        let mut i = 0;
        while i < body_instrs.len() {
            let mut ni = clone_with_fresh_defs(f, &body_instrs[i], &mut map);
            if i == c.step {
                if let SsaInstr::Add { lhs, rhs, overflow, .. }
                | SsaInstr::Sub { lhs, rhs, overflow, .. } = &mut ni
                {
                    *lhs = p4[c.j];
                    *rhs = steps[iu];
                    *overflow = None;
                }
                if iu + 1 == UNROLL_K as usize && !step_read {
                    // The group's last counter value is computed after everything else, once
                    // the group-start counter is dead (also for the deopt), so it can take
                    // over its register in place without a back-edge copy.
                    last_step = Some(ni);
                } else {
                    instrs.push(ni);
                }
            } else if is_red_site(&red, i) {
                if let SsaInstr::Add { lhs, rhs, overflow, .. } = &ni {
                    let r = red_index(&red, i);
                    let x = if *lhs == cur[r] { *rhs } else { *lhs };
                    addends[r].push(x);
                    red_ovf[r] = if overflow.is_some() { d4_exit } else { None };
                }
            } else {
                if d4 != usize::MAX {
                    ir::set_side_exit(&mut ni, BlockId(d4 as u32));
                }
                instrs.push(ni);
            }
            i += 1;
        }
        let mut next: Vec<ValId> = Vec::with_capacity(jargs.len());
        q = 0;
        while q < jargs.len() {
            next.push(map_val(&map, jargs[q]));
            q += 1;
        }
        // A reduction stays at its group-start value until the final sum.
        q = 0;
        while q < hp.len() {
            if red[q] != usize::MAX {
                next[q] = p4[q];
            }
            q += 1;
        }
        cur = next;
        iu += 1;
    }
    q = 0;
    while q < hp.len() {
        if red[q] != usize::MAX && !addends[q].is_empty() {
            let xs = addends[q].clone();
            let s = tree_sum(f, &mut instrs, &xs, red_ovf[q]);
            let d = push_val(f, ValType::I64);
            instrs.push(SsaInstr::Add { dst: d, lhs: p4[q], rhs: s, overflow: red_ovf[q] });
            cur[q] = d;
        }
        q += 1;
    }
    if let Some(ls) = last_step {
        instrs.push(ls);
    }
    f.blocks.push(SsaBlock {
        id: BlockId(h4 as u32),
        params: p4.clone(),
        instrs: h4i,
        term: if is_bs {
            SsaTerm::Branch {
                cond: t4,
                then_bb: BlockId(b4 as u32),
                then_args: Vec::new(),
                else_bb: BlockId(h as u32),
                else_args: p4.clone(),
            }
        } else {
            SsaTerm::Branch {
                cond: t4,
                then_bb: BlockId(h as u32),
                then_args: p4.clone(),
                else_bb: BlockId(b4 as u32),
                else_args: Vec::new(),
            }
        },
    });
    f.blocks.push(SsaBlock {
        id: BlockId(b4 as u32),
        params: Vec::new(),
        instrs,
        term: SsaTerm::Jump { target: BlockId(h4 as u32), args: cur },
    });
    if d4 != usize::MAX && !is_bs {
        // A side exit of the group restarts it in the scalar loop: `H(p4)` re-runs the
        // iterations before the failing one and fails there into `D` with that iteration's
        // state, exactly as the input does (LV 17:40: no premise about `D`; the exit path is a
        // silent stutter for the cut validator).
        f.blocks.push(SsaBlock {
            id: BlockId(d4 as u32),
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::Jump { target: BlockId(h as u32), args: p4.clone() },
        });
    } else if d4 != usize::MAX {
        // Binary-match loop: B4's `bs_get`s moved the context, so restarting at `H` would need
        // the rewind first; deopt from the group start instead: H's parameters (and constants)
        // -> H4's.
        let mut dm = hmap.clone();
        let dblk = f.blocks[c.d].clone();
        let mut di: Vec<SsaInstr> = Vec::with_capacity(dblk.instrs.len());
        let mut i = 0;
        while i < dblk.instrs.len() {
            let ni = clone_with_fresh_defs(f, &dblk.instrs[i], &mut dm);
            di.push(ni);
            i += 1;
        }
        let mut dt = dblk.term.clone();
        ir::term_subst_uses(&mut dt, &dm);
        f.blocks.push(SsaBlock { id: BlockId(d4 as u32), params: Vec::new(), instrs: di, term: dt });
    }
    // Loop entries (every edge into H from outside the loop) go to H4.
    let mut b = 0;
    while b < h4 {
        if b != h && b != c.b {
            ir::term_retarget(&mut f.blocks[b].term, BlockId(h as u32), BlockId(h4 as u32));
        }
        b += 1;
    }
}

fn red_index(red: &[usize], i: usize) -> usize {
    let mut k = red.len();
    let mut found = false;
    while k > 0 && !found {
        k -= 1;
        found = red[k] == i;
    }
    k
}

/// Unroll every counted speculative loop of `f` (see above). Returns #loops unrolled.
///
/// Runs in the final, fact-independent backend preparation (`rewrite::forward_single_pred_params`,
/// from `opt::finish_all`), once the speculated loops have their final shape (unboxed compare,
/// boxes sunk, trivial phis forwarded); it records no facts for the values it creates.
pub fn unroll_counted(f: &mut SsaFunction) -> u32 {
    let g = cfg::build(f);
    let loops = cfg::natural_loops(f, &g);
    let defs = cfg::def_sites(f);
    let mut found: Vec<Counted> = Vec::new();
    let mut k = 0;
    while k < loops.headers.len() {
        let h = loops.headers[k] as usize;
        if h != 0 {
            if let Some(c) = counted_loop(f, &defs, &loops.bodies[k], h) {
                found.push(c);
            } else if let Some(c) = bs_loop(f, &defs, &loops.bodies[k], h) {
                found.push(c);
            }
        }
        k += 1;
    }
    k = 0;
    while k < found.len() {
        unroll_one(f, &found[k]);
        k += 1;
    }
    found.len() as u32
}
