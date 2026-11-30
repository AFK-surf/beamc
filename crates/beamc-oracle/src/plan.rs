//! Inlining, Dual ABI and SROA planner (heuristics only; core re-validates everything).

use beamc_core::opt::{callgraph, cfg, ir, sroa};
use beamc_core::ssa::{BlockId, CallConv, CmpOp, PrimOp, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use beamc_core::witness::{FuncTypeWitness, InlineSitePlan, SroaReturnPlan};

use crate::type_infer::Inference;

/// Callee size (instructions + terminators) always worth inlining.
pub const INLINE_SMALL: usize = 24;
/// Larger callees are inlined only at hot sites (inside loops) or when single-caller.
pub const INLINE_HOT: usize = 64;

pub fn inline_sites(p: &SsaProgram, inf: &Inference) -> Vec<InlineSitePlan> {
    let rec = callgraph::recursive_set(p);
    let nf = p.functions.len();
    let mut ncallers = vec![0u32; nf];
    let mut sizes = vec![0usize; nf];
    for fi in 0..nf {
        sizes[fi] = ir::instr_count(&p.functions[fi]);
    }
    for f in &p.functions {
        for b in &f.blocks {
            for i in &b.instrs {
                if let SsaInstr::CallDirect { callee, .. } = i {
                    ncallers[callee.0 as usize] += 1;
                }
            }
        }
    }
    let mut out = Vec::new();
    for (fi, f) in p.functions.iter().enumerate() {
        let g = cfg::build(f);
        let loops = cfg::natural_loops(f, &g);
        let mut budget = sizes[fi] * 2 + 64;
        for (b, blk) in f.blocks.iter().enumerate() {
            if !inf.exec[fi][b] {
                continue;
            }
            for (i, ins) in blk.instrs.iter().enumerate() {
                if let SsaInstr::CallDirect { callee, dsts, exc: None, .. } = ins {
                    let c = callee.0 as usize;
                    if c == fi || rec.contains(c) || dsts.is_empty() {
                        continue;
                    }
                    let size = sizes[c];
                    let hot = loops.depth[b] > 0 || ncallers[c] == 1;
                    if (size <= INLINE_SMALL || (hot && size <= INLINE_HOT)) && size <= budget {
                        budget -= size;
                        out.push(InlineSitePlan { caller: f.id, block: BlockId(b as u32), instr_idx: i as u32, callee: *callee });
                    }
                }
            }
        }
    }
    out
}

/// Does `v` feed integer arithmetic / ordering in `f`, directly or through block params
/// (the lifter passes function params to a clause-dispatch block and guards compare with
/// `Prim(Cmp(..))`)?
fn numeric_use(f: &beamc_core::ssa::SsaFunction, v: ValId) -> bool {
    let mut seen = vec![false; f.val_types.len()];
    let mut work = vec![v];
    seen[v.0 as usize] = true;
    while let Some(x) = work.pop() {
        for b in &f.blocks {
            for i in &b.instrs {
                let hit = match i {
                    SsaInstr::Add { lhs, rhs, .. }
                    | SsaInstr::Sub { lhs, rhs, .. }
                    | SsaInstr::Mul { lhs, rhs, .. }
                    | SsaInstr::IntDiv { lhs, rhs, .. }
                    | SsaInstr::IntRem { lhs, rhs, .. }
                    | SsaInstr::CmpLt { lhs, rhs, .. } => *lhs == x || *rhs == x,
                    SsaInstr::Prim { op: PrimOp::Cmp(c), args, .. } => {
                        !matches!(c, CmpOp::EqExact | CmpOp::NeExact | CmpOp::Eq | CmpOp::Ne)
                            && args.contains(&x)
                    }
                    _ => false,
                };
                if hit {
                    return true;
                }
            }
            let mut arms = Vec::new();
            ir::term_arms(&b.term, &mut arms);
            for (arm, t) in arms {
                if let Some(args) = ir::arm_args(&b.term, arm) {
                    for (k, a) in args.iter().enumerate() {
                        if *a == x {
                            if let Some(p) = f.blocks.get(t.0 as usize).and_then(|tb| tb.params.get(k)) {
                                if !seen[p.0 as usize] {
                                    seen[p.0 as usize] = true;
                                    work.push(*p);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

/// Does `v` feed a `FloatUnbox` in `f`, directly or through block params (the BEAM compiler
/// only emits `fmove x, fr` for values its type analysis proved to be floats)? Such params
/// become `F64` (the core's wrapper still tests `is_float` dynamically).
fn float_use(f: &beamc_core::ssa::SsaFunction, v: ValId) -> bool {
    let mut seen = vec![false; f.val_types.len()];
    let mut work = vec![v];
    seen[v.0 as usize] = true;
    while let Some(x) = work.pop() {
        for b in &f.blocks {
            for i in &b.instrs {
                if let SsaInstr::Prim { op: PrimOp::FloatUnbox, args, .. } = i {
                    if args.contains(&x) {
                        return true;
                    }
                }
            }
            let mut arms = Vec::new();
            ir::term_arms(&b.term, &mut arms);
            for (arm, t) in arms {
                if let Some(args) = ir::arm_args(&b.term, arm) {
                    for (k, a) in args.iter().enumerate() {
                        if *a == x {
                            if let Some(p) = f.blocks.get(t.0 as usize).and_then(|tb| tb.params.get(k)) {
                                if !seen[p.0 as usize] {
                                    seen[p.0 as usize] = true;
                                    work.push(*p);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

/// Every `Return` of `f` passes a certainly-float value at position `k` (the core's check).
fn returns_float(f: &beamc_core::ssa::SsaFunction, cf: &beamc_core::opt::util::BitSet, k: usize) -> bool {
    let mut any = false;
    for b in &f.blocks {
        if let SsaTerm::Return(vs) = &b.term {
            any = true;
            if vs.get(k).is_none_or(|v| !cf.contains(v.0 as usize)) {
                return false;
            }
        }
    }
    any
}

/// Dual ABI candidates: integer-used params become `I64`, float-used params `F64`; returns proven fixnum become
/// `I64`, returns that are certainly floats (`FloatBox` results, float constants and their
/// phis) `F64` (only when the function has no tail calls, as core requires).
pub fn dual_abi(p: &SsaProgram, inf: &Inference, sroa_planned: &[SroaReturnPlan]) -> Vec<FuncTypeWitness> {
    let mut out = Vec::new();
    for (fi, f) in p.functions.iter().enumerate() {
        if f.conv != CallConv::Boxed || f.blocks.is_empty() || !inf.live[fi] {
            continue;
        }
        if sroa_planned.iter().any(|s| s.func == f.id) {
            continue;
        }
        let params = &f.blocks[0].params;
        let mut pt = f.param_types.clone();
        let mut any = false;
        for (k, v) in params.iter().enumerate() {
            if f.param_types[k] == ValType::Term && numeric_use(f, *v) {
                pt[k] = ValType::I64;
                any = true;
            } else if f.param_types[k] == ValType::Term && float_use(f, *v) {
                pt[k] = ValType::F64;
                any = true;
            }
        }
        // Self tail calls become loops (core TCO runs before Dual ABI); others block I64 returns.
        let tail_calls = f.blocks.iter().any(|b| match &b.term {
            SsaTerm::TailCallDirect { callee, .. } => *callee != f.id,
            SsaTerm::TailCallApply { .. } | SsaTerm::TailCallFun { .. } | SsaTerm::TailCallBif { .. } => true,
            _ => false,
        });
        let mut rt = f.ret_types.clone();
        if !tail_calls {
            let cf = beamc_core::opt::unbox::float_certain(f, &p.literals);
            for (k, slot) in rt.iter_mut().enumerate() {
                if *slot == ValType::Term
                    && inf.rets_known[fi][k]
                    && beamc_core::opt::facts::int_range(inf.rets[fi][k]).is_some()
                {
                    *slot = ValType::I64;
                    any = true;
                } else if *slot == ValType::Term && returns_float(f, &cf, k) {
                    *slot = ValType::F64;
                    any = true;
                }
            }
        }
        if any {
            out.push(FuncTypeWitness { func: f.id, specialize_unboxed: true, param_types: pt, ret_types: rt });
        }
    }
    out
}

/// SROA: functions always returning a fresh k-tuple with at least one caller that only
/// projects the result.
///
/// Scales linearly in the program: one pass builds `callers_of[callee] = [(g, dst), …]`
/// (previously the whole program was re-scanned for every candidate, so SROA planning
/// was O(F × program_size); see `docs/CORPUS_AUDIT.md` §4 — plan time grew as ≈F^2.6).
pub fn sroa_returns(p: &SsaProgram) -> Vec<SroaReturnPlan> {
    let nf = p.functions.len();
    let mut callers_of: Vec<Vec<(u32, ValId)>> = (0..nf).map(|_| Vec::new()).collect();
    for (gi, g) in p.functions.iter().enumerate() {
        for b in &g.blocks {
            for i in &b.instrs {
                if let SsaInstr::CallDirect { callee, dsts, .. } = i {
                    let c = callee.0 as usize;
                    if c < nf && dsts.len() == 1 {
                        callers_of[c].push((gi as u32, dsts[0]));
                    }
                }
            }
        }
    }
    let mut out = Vec::new();
    for f in &p.functions {
        let arity = match tuple_arity(f) {
            Some(a) => a,
            None => continue,
        };
        if !sroa::returns_fresh_tuple(f, arity) {
            continue;
        }
        let sites = &callers_of[f.id.0 as usize];
        let mut used = false;
        for &(gi, dst) in sites {
            if sroa::only_tuple_gets(&p.functions[gi as usize], dst, arity) {
                used = true;
                break;
            }
        }
        if used {
            out.push(SroaReturnPlan { func: f.id, arity });
        }
    }
    out
}

fn tuple_arity(f: &beamc_core::ssa::SsaFunction) -> Option<u32> {
    let defs = cfg::def_sites(f);
    for b in &f.blocks {
        if let SsaTerm::Return(vs) = &b.term {
            if vs.len() == 1 {
                if let cfg::DefSite::Instr { block, idx } = defs[vs[0].0 as usize] {
                    if let SsaInstr::MakeTuple { elems, .. } = &f.blocks[block as usize].instrs[idx as usize] {
                        return Some(elems.len() as u32);
                    }
                }
            }
        }
    }
    None
}
