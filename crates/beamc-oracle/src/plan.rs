//! Inlining, Dual ABI and SROA planner (heuristics only; core re-validates everything).

use beamc_core::opt::{callgraph, cfg, facts, inline, ir, sroa};
use beamc_core::ssa::{BlockId, CallConv, CmpOp, PrimOp, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use beamc_core::witness::{FuncTypeWitness, InlineSitePlan, SroaReturnPlan};

use crate::type_infer::Inference;

/// Callee size (instructions + terminators) worth inlining at multi-caller cold sites.
pub const INLINE_SMALL: usize = 5;
/// Larger callees are inlined at hot sites (inside natural loops or on a self-recursive cycle)
/// when the callee is small or performs unboxable numeric/float/binary work.
pub const INLINE_HOT: usize = 64;
/// Generic boxed callees at hot sites are inlined up to this size to avoid duplicating
/// large non-numeric helpers across many callers.
const INLINE_HOT_GENERIC: usize = 16;
/// Non-exported single-caller private helpers up to this size are inlined once.
const INLINE_SOLE_CALLER: usize = 32;
/// Maximum per-caller inline growth budget for hot sites.
const INLINE_HOT_BUDGET_CAP: usize = 192;

/// Below this size a second body is cheap enough to keep integer specialization
/// when a caller can invoke the unboxed entry directly.
const DUAL_ABI_SMALL: usize = 12;
/// Integer unboxing alone cannot justify duplicating a large state machine (e.g. a 200-instr
/// AST walker carrying a line-number counter). Keep tight numeric/loop workers specialized.
const DUAL_ABI_COPY_INSTRUCTIONS: usize = 96;
const DUAL_ABI_COPY_BLOCKS: usize = 20;

/// SROA multi-return clones are always cheap below this size; larger functions
/// are only cloned when at least one projecting caller is inside a loop or recursive.
const SROA_SMALL: usize = 48;
const SROA_HOT_MAX: usize = 256;

fn is_self_recursive(f: &beamc_core::ssa::SsaFunction) -> bool {
    f.blocks.iter().any(|b| {
        matches!(b.term, SsaTerm::TailCallDirect { callee, .. } if callee == f.id)
            || b.instrs
                .iter()
                .any(|i| matches!(i, SsaInstr::CallDirect { callee, .. } if *callee == f.id))
    })
}

/// Blocks in `f` that can reach a direct self-recursive call (excludes base-case/error exits).
fn blocks_reaching_self_rec(f: &beamc_core::ssa::SsaFunction, g: &cfg::Cfg) -> Vec<bool> {
    let nb = f.blocks.len();
    let mut reach = vec![false; nb];
    let mut stack = Vec::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        let self_call = matches!(blk.term, SsaTerm::TailCallDirect { callee, .. } if callee == f.id)
            || blk
                .instrs
                .iter()
                .any(|i| matches!(i, SsaInstr::CallDirect { callee, .. } if *callee == f.id));
        if self_call {
            reach[b] = true;
            stack.push(b);
        }
    }
    while let Some(b) = stack.pop() {
        for &p in &g.preds[b] {
            let pu = p as usize;
            if !reach[pu] {
                reach[pu] = true;
                stack.push(pu);
            }
        }
    }
    reach
}

/// True when `f` contains numeric, float, or bitstring operations that unlock unboxing or
/// match-state fusion when inlined into a hot loop.
fn has_specializable_work(f: &beamc_core::ssa::SsaFunction) -> bool {
    f.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(
                i,
                SsaInstr::Add { .. }
                    | SsaInstr::Sub { .. }
                    | SsaInstr::Mul { .. }
                    | SsaInstr::IntDiv { .. }
                    | SsaInstr::IntRem { .. }
                    | SsaInstr::CmpLt { .. }
                    | SsaInstr::Prim {
                        op: PrimOp::FloatFromTerm
                            | PrimOp::FloatUnbox
                            | PrimOp::FloatBox
                            | PrimOp::FloatArith(_)
                            | PrimOp::FloatArithUnchecked(_)
                            | PrimOp::FloatCmp(_)
                            | PrimOp::IntBitOp(_)
                            | PrimOp::BsStartMatch
                            | PrimOp::BsTestTail { .. }
                            | PrimOp::BsGetTail
                            | PrimOp::BsEnsureAtLeast { .. }
                            | PrimOp::BsEnsureExactly { .. },
                        ..
                    }
            )
        })
    })
}

pub fn inline_sites(p: &SsaProgram, inf: &Inference) -> Vec<InlineSitePlan> {
    let rec = callgraph::recursive_set(p);
    inline_sites_with_rec(p, inf, &rec)
}

/// [`inline_sites`] reusing a caller-computed [`callgraph::recursive_set`].
pub fn inline_sites_with_rec(
    p: &SsaProgram,
    inf: &Inference,
    rec: &beamc_core::opt::util::BitSet,
) -> Vec<InlineSitePlan> {
    let nf = p.functions.len();
    debug_assert_eq!(rec.words.len(), nf.div_ceil(64));
    let mut ncallers = vec![0u32; nf];
    let mut has_other_ref = vec![false; nf];
    // Fuse per-function size, specializability, NIF-load check, and direct/address-taken
    // edge scanning into a single parallel pass over `p.functions`.
    struct FuncSummary {
        size: usize,
        specializable: bool,
        loads_nif: bool,
        has_inlinable_call: bool,
        call_directs: Vec<u32>,
        other_refs: Vec<u32>,
    }
    let summaries = crate::parallel::par_map_n(nf, |fi| {
        let f = &p.functions[fi];
        let size = ir::instr_count(f);
        let specializable = has_specializable_work(f);
        let loads_nif = inline::loads_nif(f, &p.atom_table);
        let mut has_inlinable_call = false;
        let mut call_directs = Vec::new();
        let mut other_refs = Vec::new();
        for b in &f.blocks {
            for i in &b.instrs {
                match i {
                    SsaInstr::CallDirect { callee, dsts, exc, .. } => {
                        call_directs.push(callee.0);
                        if exc.is_none() && !dsts.is_empty() && callee.0 as usize != fi {
                            has_inlinable_call = true;
                        }
                    }
                    SsaInstr::MakeFun { callee, .. } => {
                        other_refs.push(callee.0);
                    }
                    _ => {}
                }
            }
            if let SsaTerm::TailCallDirect { callee, .. } = &b.term {
                other_refs.push(callee.0);
            }
        }
        FuncSummary {
            size,
            specializable,
            loads_nif,
            has_inlinable_call,
            call_directs,
            other_refs,
        }
    });
    for &(_, _, _, fid) in &p.exports {
        if let Some(slot) = has_other_ref.get_mut(fid.0 as usize) {
            *slot = true;
        }
    }
    for s in &summaries {
        for &c in &s.call_directs {
            if let Some(slot) = ncallers.get_mut(c as usize) {
                *slot += 1;
            }
        }
        for &c in &s.other_refs {
            if let Some(slot) = has_other_ref.get_mut(c as usize) {
                *slot = true;
            }
        }
    }
    // Per caller (Track 9B: on all cores, sites concatenated in caller order).
    // Note: in pre-TCO SSA, Erlang tail-recursive loops are self-/mutually-recursive
    // functions (`rec.contains(fi)`) rather than CFG back-edge loops (`loops.depth > 0`).
    crate::parallel::par_map_n(nf, |fi| {
        if !summaries[fi].has_inlinable_call {
            return Vec::new();
        }
        let f = &p.functions[fi];
        let mut out = Vec::new();
        let self_rec = is_self_recursive(f);
        let needs_loops = f.blocks.len() > 1
            || (f.blocks.len() == 1 && cfg::block_succs(f, 0).contains(&0));
        let (loops_depth, reach_self) = if needs_loops || self_rec {
            let g = cfg::build(f);
            let loops = if needs_loops {
                Some(cfg::natural_loops(f, &g).depth)
            } else {
                None
            };
            let reach = if self_rec {
                Some(blocks_reaching_self_rec(f, &g))
            } else {
                None
            };
            (loops, reach)
        } else {
            (None, None)
        };
        let mut hot_budget = (summaries[fi].size * 2 + 64).min(INLINE_HOT_BUDGET_CAP);
        let mut cold_budget = (summaries[fi].size / 2).max(32);
        for (b, blk) in f.blocks.iter().enumerate() {
            if !inf.exec[fi][b]
                || matches!(blk.term, SsaTerm::Raise { .. } | SsaTerm::Unreachable)
            {
                continue;
            }
            let in_hot = loops_depth.as_ref().is_some_and(|d| d[b] > 0)
                || reach_self.as_ref().is_some_and(|r| r[b]);
            for (i, ins) in blk.instrs.iter().enumerate() {
                if let SsaInstr::CallDirect { callee, dsts, exc: None, .. } = ins {
                    let c = callee.0 as usize;
                    if c == fi
                        || rec.contains(c)
                        || dsts.is_empty()
                        || (p.functions[c].mod_atom != f.mod_atom && summaries[c].loads_nif)
                    {
                        continue;
                    }
                    let size = summaries[c].size;
                    let sole_private = ncallers[c] == 1 && !has_other_ref[c];
                    if in_hot {
                        let hot_limit = if summaries[c].specializable {
                            INLINE_HOT
                        } else if sole_private {
                            INLINE_SOLE_CALLER
                        } else {
                            INLINE_HOT_GENERIC
                        };
                        if size <= hot_limit && size <= hot_budget {
                            hot_budget -= size;
                            out.push(InlineSitePlan {
                                caller: f.id,
                                block: BlockId(b as u32),
                                instr_idx: i as u32,
                                callee: *callee,
                            });
                        }
                    } else {
                        let limit = if sole_private { INLINE_SOLE_CALLER } else { INLINE_SMALL };
                        if size <= limit && size <= cold_budget {
                            cold_budget -= size;
                            out.push(InlineSitePlan {
                                caller: f.id,
                                block: BlockId(b as u32),
                                instr_idx: i as u32,
                                callee: *callee,
                            });
                        }
                    }
                }
            }
        }
        out
    })
    .into_iter()
    .flatten()
    .collect()
}

/// Per-function value flow for the Dual ABI parameter heuristics (Track 9B): which values a
/// numeric operation (`Add`/`Sub`/`Mul`/`IntDiv`/`IntRem`/`CmpLt`, ordering `Prim(Cmp)`)
/// or a `FloatUnbox` uses directly, and which block params each value is passed to. Built
/// in one pass over the function; `numeric_use` / `float_use` are then reachability queries
/// on it (formerly every reached value rescanned the whole function: quadratic in big
/// functions).
struct ValueFlow {
    numeric: Vec<bool>,
    float: Vec<bool>,
    /// `(value, block param it is passed to)`, sorted by value.
    edges: Vec<(u32, u32)>,
}

impl ValueFlow {
    fn new(f: &beamc_core::ssa::SsaFunction) -> ValueFlow {
        let n = f.val_types.len();
        let mut numeric = vec![false; n];
        let mut float = vec![false; n];
        let mut edges = Vec::new();
        fn mark(set: &mut [bool], v: ValId) {
            if let Some(x) = set.get_mut(v.0 as usize) {
                *x = true;
            }
        }
        let mut arms = Vec::new();
        for b in &f.blocks {
            for i in &b.instrs {
                match i {
                    SsaInstr::Add { lhs, rhs, .. }
                    | SsaInstr::Sub { lhs, rhs, .. }
                    | SsaInstr::Mul { lhs, rhs, .. }
                    | SsaInstr::IntDiv { lhs, rhs, .. }
                    | SsaInstr::IntRem { lhs, rhs, .. }
                    | SsaInstr::CmpLt { lhs, rhs, .. } => {
                        mark(&mut numeric, *lhs);
                        mark(&mut numeric, *rhs);
                    }
                    SsaInstr::Prim { op: PrimOp::Cmp(c), args, .. }
                        if !matches!(c, CmpOp::EqExact | CmpOp::NeExact | CmpOp::Eq | CmpOp::Ne) =>
                    {
                        for a in args {
                            mark(&mut numeric, *a);
                        }
                    }
                    SsaInstr::Prim { op: PrimOp::FloatUnbox, args, .. } => {
                        for a in args {
                            mark(&mut float, *a);
                        }
                    }
                    _ => {}
                }
            }
            arms.clear();
            ir::term_arms(&b.term, &mut arms);
            for &(arm, t) in &arms {
                if let Some(args) = ir::arm_args(&b.term, arm) {
                    for (k, a) in args.iter().enumerate() {
                        if let Some(p) = f.blocks.get(t.0 as usize).and_then(|tb| tb.params.get(k)) {
                            edges.push((a.0, p.0));
                        }
                    }
                }
            }
        }
        edges.sort_unstable();
        ValueFlow { numeric, float, edges }
    }

    /// Some value reachable from `v` (through block-param passing) is in `direct`.
    fn reaches(&self, direct: &[bool], v: ValId) -> bool {
        let mut seen = vec![false; direct.len()];
        let mut work = vec![v.0];
        if let Some(s) = seen.get_mut(v.0 as usize) {
            *s = true;
        }
        while let Some(x) = work.pop() {
            if direct.get(x as usize).copied().unwrap_or(false) {
                return true;
            }
            let lo = self.edges.partition_point(|e| e.0 < x);
            for &(_, p) in self.edges[lo..].iter().take_while(|e| e.0 == x) {
                if let Some(s) = seen.get_mut(p as usize) {
                    if !*s {
                        *s = true;
                        work.push(p);
                    }
                }
            }
        }
        false
    }

    /// Does `v` feed integer arithmetic / ordering in `f`, directly or through block params
    /// (the lifter passes function params to a clause-dispatch block and guards compare
    /// with `Prim(Cmp(..))`)?
    fn numeric_use(&self, v: ValId) -> bool {
        self.reaches(&self.numeric, v)
    }

    /// Does `v` feed a `FloatUnbox` in `f`, directly or through block params (the BEAM
    /// compiler only emits `fmove x, fr` for values its type analysis proved to be floats)?
    /// Such params become `F64` (the core's wrapper still tests `is_float` dynamically).
    fn float_use(&self, v: ValId) -> bool {
        self.reaches(&self.float, v)
    }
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
    let mut planned = vec![false; p.functions.len()];
    for s in sroa_planned {
        if let Some(x) = planned.get_mut(s.func.0 as usize) {
            *x = true;
        }
    }
    // Fuse candidate discovery, instruction size, and self-profitability into one parallel pass
    // over `p.functions` (formerly three back-to-back `par_map_n` passes).
    let planned_info: Vec<Option<(FuncTypeWitness, usize, bool)>> =
        crate::parallel::par_map_n(p.functions.len(), |fi| {
            let candidate = dual_abi_one(p, inf, &planned, fi)?;
            let f = &p.functions[fi];
            let size = ir::instr_count(f);
            let oversized = f.blocks.len() > DUAL_ABI_COPY_BLOCKS
                || size > DUAL_ABI_COPY_INSTRUCTIONS;
            let float_abi = has_float_abi(&candidate);
            // A known small integer input doesn't require a generic fallback.
            let needs_fallback = || {
                f.blocks[0]
                    .params
                    .iter()
                    .zip(&candidate.param_types)
                    .any(|(&param, &ty)| {
                        ty == ValType::I64 && facts::int_range(inf.fact(fi, param)).is_none()
                    })
            };
            if oversized && !float_abi && needs_fallback() {
                return None;
            }
            // Float boxing can allocate; tight self-recursive / looping workers amortize the
            // second body. Larger integer-only state machines wait for a hot typed caller.
            let self_profitable = float_abi
                || is_self_recursive(f)
                || !cfg::natural_loops(f, &cfg::build(f)).headers.is_empty();
            Some((candidate, size, self_profitable))
        });
    let nf = p.functions.len();
    let mut candidates: Vec<Option<FuncTypeWitness>> = Vec::with_capacity(nf);
    let mut sizes: Vec<usize> = Vec::with_capacity(nf);
    let mut profitable: Vec<bool> = Vec::with_capacity(nf);
    let mut any_pending = false;
    for entry in planned_info {
        match entry {
            Some((cand, size, prof)) => {
                if !prof {
                    any_pending = true;
                }
                candidates.push(Some(cand));
                sizes.push(size);
                profitable.push(prof);
            }
            None => {
                candidates.push(None);
                sizes.push(0);
                profitable.push(false);
            }
        }
    }
    if any_pending {
        // Sequential scan preserves real-time `profitable[callee]` short-circuiting so once one
        // caller marks a hot callee profitable, later callers skip `cfg::natural_loops`.
        for (caller, f) in p.functions.iter().enumerate() {
            let mut caller_hot_rec: Option<bool> = None;
            let mut caller_loops: Option<cfg::Loops> = None;
            for (b, block) in f.blocks.iter().enumerate() {
                if !inf.exec[caller][b]
                    || matches!(block.term, SsaTerm::Raise { .. } | SsaTerm::Unreachable)
                {
                    continue;
                }
                let mut consider = |callee: usize, args: &[ValId], tail: bool| {
                    if callee >= nf || profitable[callee] {
                        return;
                    }
                    let Some(candidate) = &candidates[callee] else {
                        return;
                    };
                    let target = &p.functions[callee];
                    if tail && f.ret_types != candidate.ret_types {
                        return;
                    }
                    let is_hot_site = if sizes[callee] <= DUAL_ABI_SMALL
                        || *caller_hot_rec.get_or_insert_with(|| is_self_recursive(f))
                    {
                        true
                    } else {
                        let loops = caller_loops
                            .get_or_insert_with(|| cfg::natural_loops(f, &cfg::build(f)));
                        loops.depth[b] > 0
                    };
                    if !is_hot_site {
                        return;
                    }
                    profitable[callee] = args
                        .iter()
                        .zip(&target.param_types)
                        .zip(&candidate.param_types)
                        .all(|((&arg, &original), &specialized)| {
                            original != ValType::Term
                                || specialized != ValType::I64
                                || facts::int_range(inf.fact(caller, arg)).is_some()
                        });
                };
                for ins in &block.instrs {
                    if let SsaInstr::CallDirect { callee, args, .. } = ins {
                        consider(callee.0 as usize, args, false);
                    }
                }
                if let SsaTerm::TailCallDirect { callee, args } = &block.term {
                    consider(callee.0 as usize, args, true);
                }
            }
        }
    }
    candidates
        .into_iter()
        .zip(profitable)
        .filter_map(|(candidate, keep)| if keep { candidate } else { None })
        .collect()
}

fn has_float_abi(candidate: &FuncTypeWitness) -> bool {
    candidate.param_types.contains(&ValType::F64) || candidate.ret_types.contains(&ValType::F64)
}

fn dual_abi_one(p: &SsaProgram, inf: &Inference, sroa_planned: &[bool], fi: usize) -> Option<FuncTypeWitness> {
    let f = &p.functions[fi];
    if f.conv != CallConv::Boxed || f.blocks.is_empty() || !inf.live[fi] {
        return None;
    }
    // `sroa_planned` is indexed by `FuncId`; `f.id == fi` for every program function.
    if sroa_planned.get(f.id.0 as usize).copied().unwrap_or(false) {
        return None;
    }
    let params = &f.blocks[0].params;
    let mut pt = f.param_types.clone();
    let mut any = false;
    if params
        .iter()
        .enumerate()
        .any(|(k, _)| f.param_types[k] == ValType::Term)
    {
        let flow = ValueFlow::new(f);
        for (k, v) in params.iter().enumerate() {
            if f.param_types[k] == ValType::Term && flow.numeric_use(*v) {
                pt[k] = ValType::I64;
                any = true;
            } else if f.param_types[k] == ValType::Term && flow.float_use(*v) {
                pt[k] = ValType::F64;
                any = true;
            }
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
        let mut cf = None;
        for (k, slot) in rt.iter_mut().enumerate() {
            if *slot == ValType::Term
                && inf.rets_known[fi][k]
                && beamc_core::opt::facts::int_range(inf.rets[fi][k]).is_some()
            {
                *slot = ValType::I64;
                any = true;
            } else if *slot == ValType::Term {
                let cf_ref = cf.get_or_insert_with(|| beamc_core::opt::unbox::float_certain(f, &p.literals));
                if returns_float(f, cf_ref, k) {
                    *slot = ValType::F64;
                    any = true;
                }
            }
        }
    }
    any.then_some(FuncTypeWitness { func: f.id, specialize_unboxed: true, param_types: pt, ret_types: rt })
}

/// SROA: functions always returning a fresh k-tuple with at least one caller that only
/// projects the result.
///
/// Scales linearly in the program: one pass builds `callers_of[callee] = [(g, dst), …]`
/// (previously the whole program was re-scanned for every candidate, so SROA planning
/// was O(F × program_size); see `docs/CORPUS_AUDIT.md` §4 — plan time grew as ≈F^2.6).
pub fn sroa_returns(p: &SsaProgram) -> Vec<SroaReturnPlan> {
    let recursive = callgraph::recursive_set(p);
    sroa_returns_with_rec(p, &recursive)
}

/// Value-use sentinel for [`summarize_tuple_uses`]: value appears in a non-`TupleGet`
/// instruction or in any terminator, so `sroa::only_tuple_gets` is `false` for every arity.
const TUPLE_USE_BAD: u64 = u64::MAX;

/// Summarize `sroa::only_tuple_gets` for every value in `g` in one linear pass:
/// `req[v]` is `0` if unused, `max(idx) + 1` if used only by `TupleGet`, or `TUPLE_USE_BAD`.
/// Thus `sroa::only_tuple_gets(g, v, arity)` equals `req[v] <= arity as u64`.
fn summarize_tuple_uses(g: &beamc_core::ssa::SsaFunction) -> Vec<u64> {
    let mut req = vec![0u64; g.val_types.len()];
    let mut uses = Vec::new();
    for blk in &g.blocks {
        for ins in &blk.instrs {
            match ins {
                SsaInstr::TupleGet { tuple, idx, .. } => {
                    if let Some(slot) = req.get_mut(tuple.0 as usize) {
                        let need = (*idx as u64) + 1;
                        if *slot < need {
                            *slot = need;
                        }
                    }
                }
                other => {
                    uses.clear();
                    ir::instr_uses(other, &mut uses);
                    for &u in &uses {
                        if let Some(slot) = req.get_mut(u.0 as usize) {
                            *slot = TUPLE_USE_BAD;
                        }
                    }
                }
            }
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        for &u in &uses {
            if let Some(slot) = req.get_mut(u.0 as usize) {
                *slot = TUPLE_USE_BAD;
            }
        }
    }
    req
}

/// [`sroa_returns`] reusing a caller-computed [`callgraph::recursive_set`] so the driver does not
/// run Tarjan's SCC over the whole call graph twice (once here and once in `begin_prepare`).
pub fn sroa_returns_with_rec(
    p: &SsaProgram,
    recursive: &beamc_core::opt::util::BitSet,
) -> Vec<SroaReturnPlan> {
    let nf = p.functions.len();
    // Filter SROA return candidates in parallel first: only a tiny fraction of functions return a
    // fresh tuple within `SROA_HOT_MAX`, so we avoid building `callers_of` for the remaining ~98%.
    let cand_arities: Vec<Option<(usize, u32)>> = crate::parallel::par_map_n(nf, |fi| {
        let f = &p.functions[fi];
        let size = ir::instr_count(f);
        if size > SROA_HOT_MAX {
            return None;
        }
        let arity = tuple_arity(f)?;
        sroa::returns_fresh_tuple(f, arity).then_some((size, arity))
    });
    let mut cand_slot = vec![u32::MAX; nf];
    let mut cands: Vec<(usize, usize, u32)> = Vec::new();
    for (fi, entry) in cand_arities.into_iter().enumerate() {
        if let Some((size, arity)) = entry {
            // Well-formed SSA has `fid == fi < nf`; keep the bounds guard without a debug panic
            // so `wf_check_par`'s `Err` can be reported cleanly instead of panicking in debug
            // builds first (consistent with `type_infer.rs`).
            let fid = p.functions[fi].id.0 as usize;
            if fid < nf {
                cand_slot[fid] = cands.len() as u32;
                cands.push((fi, size, arity));
            }
        }
    }
    if cands.is_empty() {
        return Vec::new();
    }
    // Evaluate callers in parallel: summarize `only_tuple_gets` and `natural_loops` at most once
    // per caller (previously both ran once per call site, causing O(sites * caller_size) blowup
    // inside large callers).
    let accepted_per_caller: Vec<Vec<u32>> = crate::parallel::par_map_n(nf, |gi| {
        let g = &p.functions[gi];
        let mut hits: Vec<(u32, u32, ValId)> = Vec::new();
        for (bi, b) in g.blocks.iter().enumerate() {
            for i in &b.instrs {
                if let SsaInstr::CallDirect { callee, dsts, .. } = i {
                    let c = callee.0 as usize;
                    if c < nf && dsts.len() == 1 {
                        let slot = cand_slot[c];
                        if slot != u32::MAX {
                            hits.push((slot, bi as u32, dsts[0]));
                        }
                    }
                }
            }
        }
        if hits.is_empty() {
            return Vec::new();
        }
        let tuple_req = (hits.len() >= 2).then(|| summarize_tuple_uses(g));
        let caller_rec = recursive.contains(gi);
        let mut loops: Option<cfg::Loops> = None;
        let mut accepted = Vec::new();
        for (slot, bi, dst) in hits {
            let (_, size, arity) = cands[slot as usize];
            let only_gets = match &tuple_req {
                Some(req) => match req.get(dst.0 as usize) {
                    Some(&need) => need <= arity as u64,
                    None => sroa::only_tuple_gets(g, dst, arity),
                },
                None => sroa::only_tuple_gets(g, dst, arity),
            };
            if !only_gets {
                continue;
            }
            if size <= SROA_SMALL || caller_rec {
                accepted.push(slot);
                continue;
            }
            let lp = loops.get_or_insert_with(|| cfg::natural_loops(g, &cfg::build(g)));
            if lp.depth[bi as usize] > 0 {
                accepted.push(slot);
            }
        }
        accepted
    });
    let mut used = vec![false; cands.len()];
    for slots in accepted_per_caller {
        for slot in slots {
            used[slot as usize] = true;
        }
    }
    cands
        .into_iter()
        .zip(used)
        .filter_map(|((fi, _, arity), u)| {
            u.then_some(SroaReturnPlan {
                func: p.functions[fi].id,
                arity,
            })
        })
        .collect()
}

fn tuple_arity(f: &beamc_core::ssa::SsaFunction) -> Option<u32> {
    // Fast path: skip allocating `cfg::def_sites(f)` unless the function has both a single-value
    // `Return` terminator and at least one `MakeTuple` instruction.
    let has_single_ret = f
        .blocks
        .iter()
        .any(|b| matches!(&b.term, SsaTerm::Return(vs) if vs.len() == 1));
    if !has_single_ret {
        return None;
    }
    let has_make_tuple = f.blocks.iter().any(|b| {
        b.instrs
            .iter()
            .any(|i| matches!(i, SsaInstr::MakeTuple { .. }))
    });
    if !has_make_tuple {
        return None;
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::ssa::{FuncId, SsaBlock, SsaFunction};

    fn dummy_func(id: u32, n_add: usize, returns_tuple: bool) -> SsaFunction {
        let mut val_types = vec![ValType::Term];
        let mut instrs = Vec::new();
        let mut cur = ValId(0);
        let one = ValId(1);
        val_types.push(ValType::Term);
        instrs.push(SsaInstr::ConstSmall { dst: one, val: 1 });
        for _ in 0..n_add {
            let next = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            instrs.push(SsaInstr::Add { dst: next, lhs: cur, rhs: one, overflow: None });
            cur = next;
        }
        let ret = if returns_tuple {
            let tup = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            instrs.push(SsaInstr::MakeTuple {
                dst: tup,
                elems: vec![cur, one],
                stack_alloc: false,
            });
            tup
        } else {
            cur
        };
        SsaFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: id + 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs,
                term: SsaTerm::Return(vec![ret]),
            }],
        }
    }

    #[test]
    fn cold_non_loop_call_skips_medium_exported_inline_and_large_acyclic_dual_abi() {
        // Func 0: caller calls Func 1 (20 adds, exported, acyclic) with constant 5 outside any loop.
        let callee = dummy_func(1, 20, false);
        let caller = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            conv: CallConv::Boxed,
            param_types: vec![],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: ValId(0), val: 5 },
                    SsaInstr::CallDirect {
                        dsts: vec![ValId(1)],
                        callee: FuncId(1),
                        args: vec![ValId(0)],
                        exc: None,
                    },
                ],
                term: SsaTerm::Return(vec![ValId(1)]),
            }],
        };
        let prog = SsaProgram {
            atom_table: vec!["m".into(), "caller".into(), "callee".into()],
            functions: vec![caller, callee],
            exports: vec![(0, 1, 0, FuncId(0)), (0, 2, 1, FuncId(1))],
            ..Default::default()
        };
        let inf = crate::type_infer::infer(&prog, &[]);
        assert!(
            inline_sites(&prog, &inf).is_empty(),
            "exported medium callee must not be duplicated at a cold non-loop site"
        );
        assert!(
            dual_abi(&prog, &inf, &[]).is_empty(),
            "acyclic medium integer callee must not be cloned for a cold non-loop call"
        );
    }

    #[test]
    fn cold_sroa_skips_large_function_but_keeps_small_function() {
        let make_caller = |callee: FuncId| SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::CallDirect {
                        dsts: vec![ValId(1)],
                        callee,
                        args: vec![ValId(0)],
                        exc: None,
                    },
                    SsaInstr::TupleGet { dst: ValId(2), tuple: ValId(1), idx: 0 },
                ],
                term: SsaTerm::Return(vec![ValId(2)]),
            }],
        };

        let small_prog = SsaProgram {
            atom_table: vec!["m".into(), "c".into(), "f".into()],
            functions: vec![make_caller(FuncId(1)), dummy_func(1, 4, true)],
            ..Default::default()
        };
        assert_eq!(sroa_returns(&small_prog).len(), 1);

        let large_prog = SsaProgram {
            atom_table: vec!["m".into(), "c".into(), "f".into()],
            functions: vec![make_caller(FuncId(1)), dummy_func(1, 60, true)],
            ..Default::default()
        };
        assert!(
            sroa_returns(&large_prog).is_empty(),
            "large (>48 instr) function must not be SROA-cloned for a cold non-loop caller"
        );
    }

    #[test]
    fn self_rec_exit_branch_is_cold_and_generic_hot_callee_capped() {
        // Generic boxed callee (22 MakeTuple instrs, no numeric/float/bs work).
        let mut callee_vals = vec![ValType::Term];
        let mut callee_instrs = Vec::new();
        let mut cur = ValId(0);
        for _ in 0..22 {
            let next = ValId(callee_vals.len() as u32);
            callee_vals.push(ValType::Term);
            callee_instrs.push(SsaInstr::MakeTuple {
                dst: next,
                elems: vec![cur],
                stack_alloc: false,
            });
            cur = next;
        }
        let callee = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 2,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: callee_vals,
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: callee_instrs,
                term: SsaTerm::Return(vec![cur]),
            }],
        };
        // Self-recursive caller: bb0 branches to bb1 (loops back to self) or bb2 (base-case exit).
        let caller = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Bool, ValType::Term, ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![SsaInstr::ConstSmall { dst: ValId(1), val: 1 }],
                    term: SsaTerm::Branch {
                        cond: ValId(1),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![SsaInstr::CallDirect {
                        dsts: vec![ValId(2)],
                        callee: FuncId(1),
                        args: vec![ValId(0)],
                        exc: None,
                    }],
                    term: SsaTerm::TailCallDirect {
                        callee: FuncId(0),
                        args: vec![ValId(2)],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![SsaInstr::CallDirect {
                        dsts: vec![ValId(3)],
                        callee: FuncId(1),
                        args: vec![ValId(0)],
                        exc: None,
                    }],
                    term: SsaTerm::Return(vec![ValId(3)]),
                },
            ],
        };
        // Export callee so it is not sole_private.
        let prog = SsaProgram {
            atom_table: vec!["m".into(), "loop_fn".into(), "helper".into()],
            functions: vec![caller, callee],
            exports: vec![(0, 1, 1, FuncId(0)), (0, 2, 1, FuncId(1))],
            ..Default::default()
        };
        let inf = crate::type_infer::infer(&prog, &[]);
        assert!(
            inline_sites(&prog, &inf).is_empty(),
            "22-instr generic exported callee must not be inlined into self-rec loop or exit"
        );
    }

    #[test]
    fn sroa_tuple_use_summary_matches_only_tuple_gets_edge_cases() {
        let caller = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 9],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    // v1: valid TupleGet idx 0 and 1 (ok for arity >= 2, rejected for arity <= 1)
                    SsaInstr::CallDirect { dsts: vec![ValId(1)], callee: FuncId(1), args: vec![ValId(0)], exc: None },
                    SsaInstr::TupleGet { dst: ValId(2), tuple: ValId(1), idx: 0 },
                    SsaInstr::TupleGet { dst: ValId(3), tuple: ValId(1), idx: 1 },
                    // v4: TupleGet idx u32::MAX (must fail every u32 arity)
                    SsaInstr::CallDirect { dsts: vec![ValId(4)], callee: FuncId(2), args: vec![ValId(0)], exc: None },
                    SsaInstr::TupleGet { dst: ValId(5), tuple: ValId(4), idx: u32::MAX },
                    // v6: used in terminator (must fail every arity)
                    SsaInstr::CallDirect { dsts: vec![ValId(6)], callee: FuncId(3), args: vec![ValId(0)], exc: None },
                    // v7: used in non-TupleGet instr (must fail every arity)
                    SsaInstr::CallDirect { dsts: vec![ValId(7)], callee: FuncId(4), args: vec![ValId(0)], exc: None },
                    SsaInstr::MakeTuple { dst: ValId(8), elems: vec![ValId(7)], stack_alloc: false },
                ],
                term: SsaTerm::Return(vec![ValId(6)]),
            }],
        };
        let req = summarize_tuple_uses(&caller);
        for v in [ValId(1), ValId(4), ValId(6), ValId(7)] {
            for arity in [0u32, 1, 2, 3, u32::MAX] {
                assert_eq!(
                    req[v.0 as usize] <= arity as u64,
                    sroa::only_tuple_gets(&caller, v, arity),
                    "mismatch for val={:?} arity={}",
                    v,
                    arity
                );
            }
        }
        let prog = SsaProgram {
            atom_table: vec!["m".into(), "c".into(), "f1".into(), "f2".into(), "f3".into(), "f4".into()],
            functions: vec![
                caller,
                dummy_func(1, 2, true),
                dummy_func(2, 2, true),
                dummy_func(3, 2, true),
                dummy_func(4, 2, true),
            ],
            ..Default::default()
        };
        assert_eq!(
            sroa_returns(&prog),
            vec![SroaReturnPlan { func: FuncId(1), arity: 2 }]
        );
    }

    #[test]
    fn sroa_large_callee_checks_caller_loop_depth_once_per_caller() {
        let caller = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 6],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![
                        // Cold call to large Func 1 (60 adds)
                        SsaInstr::CallDirect { dsts: vec![ValId(1)], callee: FuncId(1), args: vec![ValId(0)], exc: None },
                        SsaInstr::TupleGet { dst: ValId(2), tuple: ValId(1), idx: 0 },
                    ],
                    term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(2)] },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(3)],
                    instrs: vec![
                        // Hot in-loop call to large Func 2 (60 adds)
                        SsaInstr::CallDirect { dsts: vec![ValId(4)], callee: FuncId(2), args: vec![ValId(3)], exc: None },
                        SsaInstr::TupleGet { dst: ValId(5), tuple: ValId(4), idx: 1 },
                    ],
                    term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(5)] },
                },
            ],
        };
        let prog = SsaProgram {
            atom_table: vec!["m".into(), "caller".into(), "cold".into(), "hot".into()],
            functions: vec![caller, dummy_func(1, 60, true), dummy_func(2, 60, true)],
            ..Default::default()
        };
        assert_eq!(
            sroa_returns(&prog),
            vec![SroaReturnPlan { func: FuncId(2), arity: 2 }]
        );
    }
}
