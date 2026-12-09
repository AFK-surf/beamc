//! V3: Witness-verified specialization, Dual ABI unboxing, SROA, FBIP, GVN/LICM/BCE/DCE (Track 3: opus-opt).
//!
//! # Trust model
//! Every input from `beamc-oracle` (facts, inline plans, Dual ABI / SROA plans, escape
//! hints) is *untrusted*. Each one is re-validated here in O(N) (facts: inductive
//! certificate check, `facts::check`; plans: local structural/semantic preconditions)
//! and silently ignored when invalid. After every pass the whole program is re-checked
//! against the IR contract (`wf::check_program`) and the soft real-time invariant (no
//! new `RedsCheck`-free cycle); on any violation the *unoptimized* input is returned.
//!
//! # CoreSSA semantics assumed (Architect-approved, 2026-11-30)
//! * Side exits (`fail` / `overflow` / `exc` / `timeout_bb`) carry no block arguments,
//!   and the defined values of the exiting instruction are not available on them.
//! * `ValType::I64` is a full signed 64-bit integer; `Add/Sub/Mul` on `I64` with
//!   `overflow: Some(bb)` branch on *64-bit* overflow, with `None` they are proven not to
//!   overflow. `BoxI64` of a non-fixnum `i64` yields a bignum (allocated by the backend's own
//!   slow path, no preceding `HeapCheck`); of a fixnum it is a pure tag.
//! * `Add/Sub/Mul` on `Term` with `overflow: None` is full Erlang arithmetic (bignum
//!   slow path, `badarith`); with `Some(bb)` it falls through only for fixnum operands
//!   and a fixnum result.
//! * `UnboxI64` succeeds exactly for fixnum terms. `TupleGet.idx` is 0-based.
//! * `Branch` on a `Term` condition takes `then` iff the condition is the atom `true`.
//! * Functions not in `exports` are reachable only via `CallDirect`/`TailCallDirect`
//!   (closure targets must be listed in `exports` until `MakeFun` exists, see
//!   `callgraph::address_taken`).

// Aeneas-subset style (explicit `Vec::new` + `resize`, explicit `match`/`if`) is preferred
// over the clippy-suggested idioms, which Charon/Aeneas model less directly.
#![allow(
    clippy::slow_vector_initialization,
    clippy::collapsible_match,
    clippy::match_like_matches_macro,
    clippy::vec_init_then_push,
    clippy::manual_unwrap_or_default
)]

pub mod bsm;
pub mod callgraph;
pub mod cfg;
pub mod dualabi;
pub mod escape;
pub mod facts;
pub mod fold;
pub mod gvn;
pub mod inline;
pub mod ir;
pub mod licm;
pub mod regcheck;
pub mod rewrite;
pub mod sink;
pub mod spec;
pub mod specret;
pub mod sroa;
pub mod tco;
pub mod unbox;
pub mod util;
pub mod wf;

use crate::ssa::SsaProgram;
use crate::witness::ProgramWitness;
use crate::CompileError;
use util::BitSet;

/// Counters reported by `optimize_program_with_stats` (for tests and benchmarks).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OptStats {
    pub facts_accepted: u32,
    pub facts_rejected: u32,
    pub inlined: u32,
    pub tco_loops: u32,
    pub sroa_sites: u32,
    pub dual_abi: u32,
    pub gvn_removed: u32,
    pub licm_hoisted: u32,
    pub unboxed: u32,
    pub sroa_phis: u32,
    pub spec_loops: u32,
    pub escape: escape::EscapeStats,
    pub flags_cleared: u32,
    /// Loop-header `bs_start_match`es moved to the loop entry (`bsm`).
    pub bs_starts_hoisted: u32,
    /// Recursive workers given a speculative unboxed-return clone (`specret`).
    pub spec_returns: u32,
    /// `BoxI64`s moved out of hot blocks to their only (exit) use (`sink`).
    pub boxes_sunk: u32,
    /// `true` when a post-pass validation failed and the input was returned unchanged.
    pub fell_back: bool,
    /// A failed stage boundary (`BOUNDARY_*`, 0 when none failed): the stage, the function's
    /// id and the `verify_code` error (`BOUNDARY_HEADER` for a changed header). With several
    /// failures (or workers) it is one of them.
    pub boundary_stage: u8,
    pub boundary_func: u32,
    pub boundary_code: u8,
}

/// Stage boundaries, as reported in `OptStats::boundary_stage`.
pub const BOUNDARY_FOLD: u8 = 1;
pub const BOUNDARY_TCO: u8 = 2;
pub const BOUNDARY_SROA_DUALABI: u8 = 3;
pub const BOUNDARY_SCALAR_PRE: u8 = 4;
pub const BOUNDARY_SCALAR_SPEC: u8 = 5;
pub const BOUNDARY_SCALAR_POST: u8 = 6;
pub const BOUNDARY_ROUND_END: u8 = 7;
pub const BOUNDARY_FINISH_CLEANUP: u8 = 8;
pub const BOUNDARY_FINISH: u8 = 9;
pub const BOUNDARY_INPUT: u8 = 10;
pub const BOUNDARY_INLINE: u8 = 11;
/// `OptStats::boundary_code` when the stage changed the function's id, convention or
/// parameter types.
pub const BOUNDARY_HEADER: u8 = 255;

pub fn optimize_program(
    prog: &SsaProgram,
    witness: &ProgramWitness,
) -> Result<SsaProgram, CompileError> {
    match optimize_program_with_stats(prog, witness) {
        Ok((p, _)) => Ok(p),
        Err(e) => Err(e),
    }
}

fn reds_free_cycles(p: &SsaProgram) -> BitSet {
    let mut s = BitSet::new(p.functions.len());
    let mut i = 0;
    while i < p.functions.len() {
        if cfg::has_reds_free_cycle(&p.functions[i]) {
            s.insert(i);
        }
        i += 1;
    }
    s
}

/// Soft-RT post-condition: a function may only have a `RedsCheck`-free cycle if the
/// input function it derives from already had one (new functions derive from `origin`).
fn soft_rt_preserved(input_bad: &BitSet, out: &SsaProgram, origin: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < out.functions.len() {
        if cfg::has_reds_free_cycle(&out.functions[i]) {
            let o = if i < origin.len() {
                origin[i] as usize
            } else {
                usize::MAX
            };
            if o == usize::MAX || !input_bad.contains(o) {
                ok = false;
            }
        }
        i += 1;
    }
    ok
}

fn verify_all(p: &SsaProgram) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < p.functions.len() {
        if crate::ssa::verify::verify_code(&p.functions[i]) != crate::ssa::verify::VERIFY_OK {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn track_origins(origin: &mut alloc::vec::Vec<u32>, p: &SsaProgram, src: u32) {
    while origin.len() < p.functions.len() {
        origin.push(src);
    }
}

/// Staged V3 state (Track 7C).
///
/// `optimize_program_with_stats` is exactly the sequence `opt_begin`, `opt_fold`,
/// `opt_inline_tco`, `opt_sroa_dualabi`, `opt_prepare_rounds`, three scalar rounds
/// (`scalar_pre` / `scalar_spec` / `scalar_post` per function, then `opt_end_round`) and
/// `opt_finish`. The stages are exposed so the (std) driver can time each one and run the
/// per-function scalar steps on several cores; `beamc-core` itself stays single-threaded.
///
/// Per-function independence of the scalar steps: `scalar_pre` and `scalar_post` of
/// function `i` read and write only `p.functions[i]`, `fx.vals[i]` and `fx.exec[i]`, and
/// read `p.literals` and `fx.rets` (which only grow, by appending, during the rounds).
/// Running them for different functions in any order or concurrently therefore yields
/// the same program as the sequential loop. `scalar_spec` appends functions and must run
/// sequentially, in function order.
#[derive(Debug, Clone)]
pub struct OptRun {
    pub p: SsaProgram,
    pub fx: facts::Facts,
    pub st: OptStats,
    /// Input function each output function derives from (soft-RT post-condition).
    pub origin: alloc::vec::Vec<u32>,
    pub input_bad: BitSet,
    pub keys: alloc::vec::Vec<inline::InlineKey>,
    pub specs: alloc::vec::Vec<dualabi::Spec>,
    pub no_spec: BitSet,
    /// A validation failed: every later stage is a no-op and `opt_finish` returns the input.
    pub fell_back: bool,
    /// Empty input program: nothing to do.
    pub empty: bool,
}

/// Input contract check, facts certificate, inline-plan resolution and escape flags
/// (steps 1-3).
pub fn opt_begin(prog: &SsaProgram, witness: &ProgramWitness) -> Result<OptRun, CompileError> {
    wf::check_program(prog)?;
    Ok(opt_begin_checked(prog, witness))
}

/// `opt_begin` for an input that already passed `wf::check_program` (the driver checks it
/// on all cores). Precondition: `wf::check_program(prog)` is `Ok`.
pub fn opt_begin_checked(prog: &SsaProgram, witness: &ProgramWitness) -> OptRun {
    let fx = facts::check(prog, &witness.value_facts);
    opt_begin_with_facts(prog, witness, fx)
}

/// `opt_begin_checked` with the facts certificate already checked. Preconditions:
/// `wf::check_program(prog)` is `Ok` and `fx == facts::check(prog, &witness.value_facts)`
/// (the driver runs that check exactly once per build and shares the verified result with
/// the oracle's escape planner instead of re-checking the same certificate twice).
pub fn opt_begin_with_facts(
    prog: &SsaProgram,
    witness: &ProgramWitness,
    fx: facts::Facts,
) -> OptRun {
    let mut st = OptStats::default();
    if prog.functions.is_empty() {
        return OptRun {
            p: prog.clone(),
            fx: facts::Facts::all_any(prog),
            st,
            origin: alloc::vec::Vec::new(),
            input_bad: BitSet::new(0),
            keys: alloc::vec::Vec::new(),
            specs: alloc::vec::Vec::new(),
            no_spec: BitSet::new(0),
            fell_back: false,
            empty: true,
        };
    }
    let input_bad = reds_free_cycles(prog);
    let p = prog.clone();
    // 1. Facts certificate (checked by the caller, see the precondition).
    let mut i = 0;
    while i < witness.value_facts.len() {
        let fi = witness.value_facts[i].func.0 as usize;
        if fi < p.functions.len() && fx.accepted.contains(fi) {
            st.facts_accepted += 1;
        } else {
            st.facts_rejected += 1;
        }
        i += 1;
    }
    // 2. Resolve inline plans to stable keys on the input numbering.
    let rec = callgraph::recursive_set(&p);
    let keys = inline::resolve(&p, &witness.inline_sites, &rec);
    let mut run = OptRun {
        p,
        fx,
        st,
        origin: alloc::vec::Vec::new(),
        input_bad,
        keys,
        specs: alloc::vec::Vec::new(),
        no_spec: BitSet::new(0),
        fell_back: false,
        empty: false,
    };
    // 3. Escape flags (validated) on the input numbering.
    run.st.escape =
        escape::apply(&mut run.p, &run.fx, &witness.escape_hints, &witness.noescape_params);
    run
}

/// No further optimisation: an earlier check failed (a checkpoint, or a stage boundary
/// recorded in `st`), or the program is empty. A failed boundary stops the run before any
/// later pass reads the unverified function.
fn skip(run: &OptRun) -> bool {
    run.fell_back || run.st.fell_back || run.empty
}

/// Step 4, one function: interprocedural SCCP application with the certificate's
/// executable sets. Function-local (see `OptRun`).
pub fn fold_one(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    if st.fell_back {
        return;
    }
    let input = stage_header(&p.functions[i]);
    fold::fold_function(p, i, fx, true);
    rewrite::cleanup(&mut p.functions[i]);
    // The optimizer input has not passed a boundary yet: always verify.
    stage_verify(&input, &p.functions[i], st, BOUNDARY_FOLD);
}

/// Step 4 epilogue (after `fold_one` on every function): reset executable sets, origins.
pub fn opt_fold_done(run: &mut OptRun) {
    if skip(run) {
        return;
    }
    run.fx.reset_exec(&run.p);
    track_origins(&mut run.origin, &run.p, 0);
    let mut i = 0;
    while i < run.origin.len() {
        run.origin[i] = i as u32;
        i += 1;
    }
}

/// Step 4 (sequential).
pub fn opt_fold(run: &mut OptRun) {
    if skip(run) {
        return;
    }
    opt_check_input(run);
    let mut i = 0;
    while i < run.p.functions.len() {
        fold_one(&mut run.p, &mut run.fx, i, &mut run.st);
        i += 1;
    }
    opt_fold_done(run);
}

/// Boundary before the first stage: the optimizer input passes the CoreSSA verifier, so fold
/// (whose premise is about the whole program it sweeps) starts from verified functions.
pub fn opt_check_input(run: &mut OptRun) {
    if skip(run) {
        return;
    }
    let mut i = 0;
    while i < run.p.functions.len() {
        stage_verify_new(&run.p.functions[i], &mut run.st, BOUNDARY_INPUT);
        i += 1;
    }
}

/// Re-check the IR contract between stages; on failure every later stage is skipped and
/// `opt_finish` returns the input. (The driver runs the same check on all cores:
/// `wf::check_function` per function, then `wf::check_program_globals`.)
pub fn opt_checkpoint(run: &mut OptRun) {
    if skip(run) {
        return;
    }
    match wf::check_program(&run.p) {
        Ok(()) => {}
        Err(_) => run.fell_back = true,
    }
}

/// Mark the run as failed (a driver-side checkpoint found a violation).
pub fn opt_fail(run: &mut OptRun) {
    run.fell_back = true;
}

/// Step 5: inlining (stable keys). Sequential: it rewrites callers with callee bodies.
pub fn opt_inline(run: &mut OptRun) {
    if skip(run) {
        return;
    }
    let mut input = run.p.functions.clone();
    let mut i = 0;
    while i < run.keys.len() {
        if inline::inline_site(&mut run.p, &mut run.fx, &run.keys[i]) {
            run.st.inlined += 1;
        }
        i += 1;
    }
    // Inlining rewrites callers: a boundary of its own, so TCO starts from verified functions.
    let none = BitSet::new(0);
    program_stage_end(&mut input, &mut run.p, &none, &mut run.st, BOUNDARY_INLINE);
}

/// Step 6, one function: TCO -> loops; binary-match loops start their match context
/// before the loop. Function-local (see `OptRun`).
pub fn tco_one(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    if st.fell_back {
        return;
    }
    // The input passed the inline boundary.
    let mut input = p.functions[i].clone();
    st.tco_loops += tco::tco(p, i, fx);
    let h = bsm::hoist_starts(&mut p.functions[i], fx, i);
    if h > 0 {
        st.bs_starts_hoisted += h;
        rewrite::cleanup(&mut p.functions[i]);
    }
    stage_end(&mut input, &mut p.functions[i], st, BOUNDARY_TCO);
}

/// Step 6 epilogue.
pub fn opt_tco_done(run: &mut OptRun) {
    if skip(run) {
        return;
    }
    run.fx.reset_exec(&run.p);
}

/// Steps 5-6 (sequential).
pub fn opt_inline_tco(run: &mut OptRun) {
    if skip(run) {
        return;
    }
    opt_inline(run);
    let mut i = 0;
    while i < run.p.functions.len() {
        tco_one(&mut run.p, &mut run.fx, i, &mut run.st);
        i += 1;
    }
    opt_tco_done(run);
}

/// Steps 7-8: SROA multi-value returns and Dual ABI worker/wrapper.
pub fn opt_sroa_dualabi(run: &mut OptRun, witness: &ProgramWitness) {
    if skip(run) {
        return;
    }
    // The input passed the TCO boundary.
    let mut input = run.p.functions.clone();
    let mut done = BitSet::new(run.p.functions.len());
    let before = run.p.functions.len();
    let mut sroa_wrappers: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
    run.st.sroa_sites = sroa::sroa(
        &mut run.p,
        &mut run.fx,
        &witness.sroa_returns,
        &mut done,
        &mut sroa_wrappers,
    );
    let mut i = before;
    let mut w = 0;
    while i < run.p.functions.len() && w < sroa_wrappers.len() {
        // Each SROA plan appends one worker; its origin is the wrapper the plan was
        // applied to (wrapper keeps the original FuncId, worker is new). No scanning.
        let wrapper = sroa_wrappers[w] as usize;
        let src = if wrapper < run.origin.len() { run.origin[wrapper] } else { wrapper as u32 };
        run.origin.push(src);
        i += 1;
        w += 1;
    }
    let before = run.p.functions.len();
    let specs = dualabi::dual_abi(&mut run.p, &mut run.fx, &witness.type_hints, &mut done);
    run.st.dual_abi = specs.len() as u32;
    // dualabi appends `worker` (and optionally `generic`) per applied spec; both
    // originate from the wrapper. Fill origin in append order from the specs.
    i = before;
    while i < run.p.functions.len() {
        // Find the spec whose worker or generic equals `i`. Specs are small (O(dualabi
        // candidates)); linear is fine and stays Aeneas-friendly (no closures).
        let mut src = i as u32;
        let mut s = 0;
        while s < specs.len() {
            let sp = &specs[s];
            let is_worker = sp.worker == i;
            let is_generic = match sp.generic {
                Some(g) => g == i,
                None => false,
            };
            if is_worker || is_generic {
                let wi = sp.wrapper;
                src = if wi < run.origin.len() { run.origin[wi] } else { wi as u32 };
            }
            s += 1;
        }
        run.origin.push(src);
        i += 1;
    }
    run.specs = specs;
    // SROA and Dual ABI rewrite callers and append workers.
    let none = BitSet::new(0);
    program_stage_end(&mut input, &mut run.p, &none, &mut run.st, BOUNDARY_SROA_DUALABI);
}

/// Step 9 setup: Dual ABI generic clones are never loop-specialized.
pub fn opt_prepare_rounds(run: &mut OptRun) {
    run.no_spec = BitSet::new(run.p.functions.len() + 64);
    if skip(run) {
        return;
    }
    let mut i = 0;
    while i < run.specs.len() {
        if let Some(g) = run.specs[i].generic {
            run.no_spec.insert(g);
        }
        i += 1;
    }
}

/// Number of scalar optimisation rounds.
pub const SCALAR_ROUNDS: u32 = 3;

/// Whether the scalar rounds run at all (`false` after a fallback or on an empty program).
pub fn rounds_enabled(run: &OptRun) -> bool {
    !skip(run)
}

/// First half of the per-function scalar round (folding, SROA phis, unboxing).
/// Function-local: see `OptRun`.
pub fn scalar_pre(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    if st.fell_back {
        return;
    }
    let mut input = p.functions[i].clone();
    fx.reset_exec_one(p, i);
    fold::canon_cmps(p, i, fx);
    fold::local_fixpoint(p, i, fx);
    fold::fold_function(p, i, fx, false);
    rewrite::cleanup(&mut p.functions[i]);
    st.sroa_phis += sroa::sroa_phis(p, i, fx);
    st.unboxed += unbox::unbox(p, i, fx);
    rewrite::cleanup(&mut p.functions[i]);
    stage_end(&mut input, &mut p.functions[i], st, BOUNDARY_SCALAR_PRE);
}

/// Round 1 only: speculative loop versioning of function `i` (appends clones, so it runs
/// sequentially in function order). Speculation runs in round 1, once round 0 has
/// forwarded inlined tuple fields (SROA / folding) to plain arithmetic, so every
/// loop-carried integer is speculated, not only the counters visible before cleanup.
pub fn scalar_spec(run: &mut OptRun, i: usize) {
    if skip(run) {
        return;
    }
    let mut input = run.p.functions[i].clone();
    let created = spec::spec_loops(&mut run.p, i, &mut run.fx, &run.no_spec);
    let mut c = 0;
    while c < created.len() {
        run.no_spec.insert(created[c]);
        let o = run.origin[i];
        run.origin.push(o);
        c += 1;
    }
    run.st.spec_loops += created.len() as u32;
    if !created.is_empty() {
        rewrite::cleanup(&mut run.p.functions[i]);
    }
    stage_end(&mut input, &mut run.p.functions[i], &mut run.st, BOUNDARY_SCALAR_SPEC);
    let mut c = 0;
    while c < created.len() {
        let ci = created[c];
        if ci < run.p.functions.len() {
            stage_verify_new(&run.p.functions[ci], &mut run.st, BOUNDARY_SCALAR_SPEC);
        } else {
            run.st.fell_back = true;
        }
        c += 1;
    }
}

/// Second half of the per-function scalar round (peephole, GVN, LICM, box sinking).
/// Function-local: see `OptRun`.
pub fn scalar_post(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    if st.fell_back {
        return;
    }
    let mut input = p.functions[i].clone();
    fold::peephole(p, i, fx);
    st.gvn_removed += gvn::gvn(p, i);
    rewrite::cleanup(&mut p.functions[i]);
    st.licm_hoisted += licm::licm(p, i, fx);
    rewrite::cleanup(&mut p.functions[i]);
    st.boxes_sunk += sink::sink_boxes(&mut p.functions[i]);
    stage_end(&mut input, &mut p.functions[i], st, BOUNDARY_SCALAR_POST);
}

/// Add the counters the scalar steps produce (`src`) into `dst`.
pub fn add_scalar_stats(dst: &mut OptStats, src: &OptStats) {
    dst.sroa_phis += src.sroa_phis;
    dst.unboxed += src.unboxed;
    dst.gvn_removed += src.gvn_removed;
    dst.licm_hoisted += src.licm_hoisted;
    dst.boxes_sunk += src.boxes_sunk;
    dst.tco_loops += src.tco_loops;
    dst.bs_starts_hoisted += src.bs_starts_hoisted;
    dst.fell_back = dst.fell_back || src.fell_back;
    if dst.boundary_stage == 0 {
        dst.boundary_stage = src.boundary_stage;
        dst.boundary_func = src.boundary_func;
        dst.boundary_code = src.boundary_code;
    }
}

/// End of scalar round `round`: redirect calls to Dual ABI workers; after round 0,
/// speculative unboxed returns of recursive Dual ABI workers (`fib`), once their self
/// calls have been redirected to themselves.
pub fn opt_end_round(run: &mut OptRun, round: u32) {
    let none = BitSet::new(0);
    let _ = opt_end_round_skipping(run, round, &none);
}

/// `opt_end_round`, leaving the workers in `keep` without a speculative unboxed return (the
/// driver's V3 cache replays those workers' final bodies, computed by a run in which
/// `spec_return` declined them). Returns the workers that got one.
pub fn opt_end_round_skipping(
    run: &mut OptRun,
    round: u32,
    keep: &BitSet,
) -> alloc::vec::Vec<usize> {
    let mut given: alloc::vec::Vec<usize> = alloc::vec::Vec::new();
    if skip(run) {
        return given;
    }
    let mut input = run.p.functions.clone();
    dualabi::redirect_all(&mut run.p, &mut run.fx, &run.specs);
    if round == 0 {
        let mut i = 0;
        while i < run.specs.len() {
            let wi = run.specs[i].worker;
            if !keep.contains(wi) {
                if let Some(si) = specret::spec_return(&mut run.p, &mut run.fx, wi) {
                    let o = run.origin[wi];
                    run.origin.push(o);
                    run.no_spec.insert(si);
                    run.st.spec_returns += 1;
                    given.push(wi);
                }
            }
            i += 1;
        }
    }
    // Stage boundary of the round. Functions in `keep` did not run the round (the driver
    // replays their cached result after `finish_one`), so they are not checked here.
    program_stage_end(&mut input, &mut run.p, keep, &mut run.st, BOUNDARY_ROUND_END);
    given
}

/// The part of a function every optimizer stage keeps unchanged.
pub struct StageHeader {
    pub id: crate::ssa::FuncId,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub conv: crate::ssa::CallConv,
    pub param_types: alloc::vec::Vec<crate::ssa::ValType>,
    pub ret_types: alloc::vec::Vec<crate::ssa::ValType>,
}

pub fn stage_header(f: &crate::ssa::SsaFunction) -> StageHeader {
    StageHeader {
        id: f.id,
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: f.arity,
        conv: f.conv,
        param_types: f.param_types.clone(),
        ret_types: f.ret_types.clone(),
    }
}

/// The stage-boundary contract: the stage output keeps the stage input's header and the
/// CoreSSA verifier accepts it (which includes `u32` index-space bounds). Returns `VERIFY_OK`,
/// `BOUNDARY_HEADER` or the verifier's error. The driver falls back to the input program when
/// a function fails it, so no pass can miscompile past it.
pub fn boundary_code(input: &StageHeader, f: &crate::ssa::SsaFunction) -> u8 {
    if f.id != input.id
        || f.mod_atom != input.mod_atom
        || f.fun_atom != input.fun_atom
        || f.arity != input.arity
        || f.conv != input.conv
        || f.param_types != input.param_types
        || f.ret_types != input.ret_types
    {
        return BOUNDARY_HEADER;
    }
    crate::ssa::verify::verify_code(f)
}

/// Record a failed boundary; the driver then returns the input program.
fn boundary_failed(st: &mut OptStats, stage: u8, f: &crate::ssa::SsaFunction, code: u8) {
    st.fell_back = true;
    if st.boundary_stage == 0 {
        st.boundary_stage = stage;
        st.boundary_func = f.id.0;
        st.boundary_code = code;
    }
}

/// Boundary check of a function the stage changed (or may have changed).
pub fn stage_verify(input: &StageHeader, f: &crate::ssa::SsaFunction, st: &mut OptStats, stage: u8) {
    let code = boundary_code(input, f);
    if code != crate::ssa::verify::VERIFY_OK {
        boundary_failed(st, stage, f, code);
    }
}

/// Boundary check of a function the stage appended (it has no input header).
pub fn stage_verify_new(f: &crate::ssa::SsaFunction, st: &mut OptStats, stage: u8) {
    let code = crate::ssa::verify::verify_code(f);
    if code != crate::ssa::verify::VERIFY_OK {
        boundary_failed(st, stage, f, code);
    }
}

/// Boundary of a stage whose `input` passed the previous boundary: when the stage left the
/// function unchanged, the output is the input object itself (swapped back), so it needs no
/// new check; otherwise `stage_verify`.
pub fn stage_end(
    input: &mut crate::ssa::SsaFunction,
    f: &mut crate::ssa::SsaFunction,
    st: &mut OptStats,
    stage: u8,
) {
    if *f == *input {
        core::mem::swap(f, input);
    } else {
        stage_verify(&stage_header(input), f, st, stage);
    }
}

/// `stage_end` for a whole-program stage: `input` is the program's functions before it;
/// functions the stage appended are always checked; those in `skip` are not checked.
pub fn program_stage_end(
    input: &mut [crate::ssa::SsaFunction],
    p: &mut SsaProgram,
    skip: &BitSet,
    st: &mut OptStats,
    stage: u8,
) {
    let mut i = 0;
    while i < p.functions.len() {
        if !skip.contains(i) {
            if i < input.len() {
                stage_end(&mut input[i], &mut p.functions[i], st, stage);
            } else {
                stage_verify_new(&p.functions[i], st, stage);
            }
        }
        i += 1;
    }
}

/// Final, fact-independent cleanup of one function for the backend: standard cleanup,
/// trivial-phi forwarding (see `rewrite::forward_single_pred_params`), cleanup again.
/// A failed boundary (after the first cleanup, or at the end) is recorded in `st`.
pub fn finish_one(f: &mut crate::ssa::SsaFunction, st: &mut OptStats) {
    if st.fell_back {
        return;
    }
    let mut input = f.clone();
    rewrite::cleanup(f);
    stage_end(&mut input, f, st, BOUNDARY_FINISH_CLEANUP);
    if st.fell_back {
        return;
    }
    let mut cleaned = f.clone();
    rewrite::forward_single_pred_params(f);
    rewrite::cleanup(f);
    stage_end(&mut cleaned, f, st, BOUNDARY_FINISH);
}

/// Escape-flag sanitizing after `finish_one` on every function.
pub fn opt_finish_flags(run: &mut OptRun, witness: &ProgramWitness) {
    if skip(run) {
        return;
    }
    run.st.flags_cleared = escape::sanitize_flags(&mut run.p, &run.fx, &witness.noescape_params);
}

/// Soft-RT post-condition of one output function: a `RedsCheck`-free cycle is allowed only
/// if the input function it derives from already had one.
pub fn soft_rt_ok_one(run: &OptRun, i: usize) -> bool {
    if cfg::has_reds_free_cycle(&run.p.functions[i]) {
        let o = if i < run.origin.len() {
            run.origin[i] as usize
        } else {
            usize::MAX
        };
        if o == usize::MAX || !run.input_bad.contains(o) {
            return false;
        }
    }
    true
}

/// Step 10 result: `valid` is the outcome of the final validation (our IR contract,
/// Track 1's CoreSSA verifier, soft-RT), computed by `opt_finish` or by the driver on
/// all cores. On any failure the input `prog` is returned.
pub fn opt_result(
    mut run: OptRun,
    prog: &SsaProgram,
    valid: bool,
) -> (SsaProgram, OptStats) {
    if run.empty {
        return (run.p, run.st);
    }
    if run.fell_back || run.st.fell_back || !valid {
        run.st.fell_back = true;
        return (prog.clone(), run.st);
    }
    (run.p, run.st)
}

/// Final cleanup and step 10, the final validation (sequential).
pub fn opt_finish(
    mut run: OptRun,
    prog: &SsaProgram,
    witness: &ProgramWitness,
) -> (SsaProgram, OptStats) {
    if skip(&run) {
        return opt_result(run, prog, true);
    }
    let mut i = 0;
    while i < run.p.functions.len() {
        finish_one(&mut run.p.functions[i], &mut run.st);
        i += 1;
    }
    opt_finish_flags(&mut run, witness);
    let valid = opt_verify_final(&run);
    opt_result(run, prog, valid)
}

fn opt_verify_final(run: &OptRun) -> bool {
    match wf::check_program(&run.p) {
        Err(_) => false,
        Ok(()) => {
            if verify_all(&run.p) {
                soft_rt_preserved(&run.input_bad, &run.p, &run.origin)
            } else {
                false
            }
        }
    }
}

/// One scalar round, sequentially (the reference order the parallel driver reproduces).
fn scalar_round(run: &mut OptRun, round: u32) {
    let mut i = 0;
    while i < run.p.functions.len() {
        scalar_pre(&mut run.p, &mut run.fx, i, &mut run.st);
        if round == 1 {
            scalar_spec(run, i);
        }
        scalar_post(&mut run.p, &mut run.fx, i, &mut run.st);
        i += 1;
    }
    opt_end_round(run, round);
}

pub fn optimize_program_with_stats(
    prog: &SsaProgram,
    witness: &ProgramWitness,
) -> Result<(SsaProgram, OptStats), CompileError> {
    let mut run = opt_begin(prog, witness)?;
    opt_fold(&mut run);
    opt_checkpoint(&mut run);
    opt_inline_tco(&mut run);
    opt_checkpoint(&mut run);
    opt_sroa_dualabi(&mut run, witness);
    opt_checkpoint(&mut run);
    opt_prepare_rounds(&mut run);
    if rounds_enabled(&run) {
        let mut round = 0;
        while round < SCALAR_ROUNDS {
            scalar_round(&mut run, round);
            round += 1;
        }
    }
    Ok(opt_finish(run, prog, witness))
}

// `origin_of_clone` was removed in Track 6E R2: SROA/dualabi now report each clone's
// wrapper directly, so the per-clone O(program_size) scan is gone.

#[cfg(test)]
mod boundary_tests {
    use super::*;
    use crate::ssa::verify::{verify_code, VERIFY_CYCLE, VERIFY_OK};
    use crate::ssa::{BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValType};
    use alloc::vec;

    /// `f(x0) { b0: RedsCheck; jump b1   b1: [RedsCheck;] jump b1 }`: without the second
    /// `RedsCheck` the loop never charges reductions and the verifier rejects it.
    fn looping(charged: bool) -> SsaFunction {
        let body = if charged {
            vec![SsaInstr::RedsCheck { cost: 1 }]
        } else {
            vec![]
        };
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![crate::ssa::ValId(0)],
                    instrs: vec![SsaInstr::RedsCheck { cost: 1 }],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: body,
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                },
            ],
            val_types: vec![ValType::Term],
        }
    }

    #[test]
    fn failed_boundary_records_stage_function_and_code() {
        let f = looping(false);
        assert_eq!(verify_code(&f), VERIFY_CYCLE);
        let mut st = OptStats::default();
        stage_verify(&stage_header(&f), &f, &mut st, BOUNDARY_TCO);
        assert!(st.fell_back);
        assert_eq!(
            (st.boundary_stage, st.boundary_func, st.boundary_code),
            (BOUNDARY_TCO, 0, VERIFY_CYCLE)
        );
        // A changed header fails even when the body verifies.
        let mut g = looping(true);
        assert_eq!(verify_code(&g), VERIFY_OK);
        let header = stage_header(&g);
        g.ret_types = vec![ValType::Term, ValType::Term];
        let mut st = OptStats::default();
        stage_verify(&header, &g, &mut st, BOUNDARY_FOLD);
        assert_eq!((st.boundary_stage, st.boundary_code), (BOUNDARY_FOLD, BOUNDARY_HEADER));
    }

    #[test]
    fn stage_end_swaps_back_unchanged_and_checks_changed() {
        let mut input = looping(true);
        let mut f = looping(true);
        let mut st = OptStats::default();
        stage_end(&mut input, &mut f, &mut st, BOUNDARY_SCALAR_PRE);
        assert!(!st.fell_back);
        assert_eq!(f, looping(true));
        let mut input = looping(true);
        let mut f = looping(false);
        stage_end(&mut input, &mut f, &mut st, BOUNDARY_SCALAR_POST);
        assert!(st.fell_back);
        assert_eq!((st.boundary_stage, st.boundary_code), (BOUNDARY_SCALAR_POST, VERIFY_CYCLE));
    }

    #[test]
    fn failed_boundary_returns_the_input_program() {
        let prog = SsaProgram {
            atom_table: vec!["m".into(), "f".into()],
            functions: vec![looping(false)],
            ..SsaProgram::default()
        };
        let witness = ProgramWitness::default();
        let (out, st) = optimize_program_with_stats(&prog, &witness).unwrap();
        // The input boundary rejects it before any pass runs.
        assert!(st.fell_back);
        assert_eq!(st.boundary_stage, BOUNDARY_INPUT);
        assert_eq!(st.boundary_code, VERIFY_CYCLE);
        assert_eq!(out, prog);
    }
}
