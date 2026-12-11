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
    /// Configuration, not a counter: run the Route B translation-validated wrappers
    /// (`rewrite::schedule_validated` / `remat_validated`). Off: those passes run unvalidated,
    /// as before (their proof premises then stay open). Default off (the validators' combined
    /// cold-build cost budget, owner ruling 2026-12-10).
    pub opt_verify_on: bool,
    /// Route B (`opt_verify`): changed outputs of a validated pass invocation that were
    /// accepted, and rejected (the input function was kept).
    pub opt_verify_validated: u32,
    pub opt_verify_rejected: u32,
    /// The first rejection: function id, pass (`opt_verify::PASS_*`) and reason code.
    pub opt_verify_reject_fn: u32,
    pub opt_verify_reject_pass: u8,
    pub opt_verify_reject_code: u8,
}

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

fn skip(run: &OptRun) -> bool {
    run.fell_back || run.empty
}

/// Step 4, one function: interprocedural SCCP application with the certificate's
/// executable sets. Function-local (see `OptRun`).
pub fn fold_one(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    fold::fold_function(p, i, fx, true);
    rewrite::cleanup_then_schedule(&mut p.functions[i], st);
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
    let mut i = 0;
    while i < run.p.functions.len() {
        fold_one(&mut run.p, &mut run.fx, i, &mut run.st);
        i += 1;
    }
    opt_fold_done(run);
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
    let mut i = 0;
    while i < run.keys.len() {
        if inline::inline_site(&mut run.p, &mut run.fx, &run.keys[i]) {
            run.st.inlined += 1;
        }
        i += 1;
    }
}

/// Step 6, one function: TCO -> loops; binary-match loops start their match context
/// before the loop. Function-local (see `OptRun`).
pub fn tco_one(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    // Inlining is over: starts on values already known to be match contexts are identities.
    bsm::resume_known_starts(&mut p.functions[i]);
    st.tco_loops += tco_validated(p, fx, i, st);
    let h = bsm_validated(p, fx, i, st);
    if h > 0 {
        st.bs_starts_hoisted += h;
        rewrite::cleanup_then_schedule(&mut p.functions[i], st);
    }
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
    fx.reset_exec_one(p, i);
    fold::canon_cmps(p, i, fx);
    fold::local_fixpoint(p, i, fx);
    fold::fold_function(p, i, fx, false);
    rewrite::cleanup_then_schedule(&mut p.functions[i], st);
    st.sroa_phis += sroa::sroa_phis(p, i, fx);
    st.unboxed += unbox::unbox(p, i, fx);
    rewrite::cleanup_then_schedule(&mut p.functions[i], st);
}

/// Round 1 only: speculative loop versioning of function `i` (appends clones, so it runs
/// sequentially in function order). Speculation runs in round 1, once round 0 has
/// forwarded inlined tuple fields (SROA / folding) to plain arithmetic, so every
/// loop-carried integer is speculated, not only the counters visible before cleanup.
pub fn scalar_spec(run: &mut OptRun, i: usize) {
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
        rewrite::cleanup_then_schedule(&mut run.p.functions[i], &mut run.st);
    }
}

/// Second half of the per-function scalar round (peephole, GVN, LICM, box sinking).
/// Function-local: see `OptRun`.
pub fn scalar_post(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    fold::peephole(p, i, fx);
    st.gvn_removed += gvn::gvn(p, i);
    rewrite::cleanup_then_schedule(&mut p.functions[i], st);
    st.licm_hoisted += licm_validated(p, fx, i, st);
    rewrite::cleanup_then_schedule(&mut p.functions[i], st);
    st.boxes_sunk += sink_validated(&mut p.functions[i], st);
}

/// Route B: a CFG-changing stage on function `i` was run in place from `f0`; keep its output
/// only when its cut-point certificate validates, else put `f0` back and drop the value facts
/// the stage appended (stages only append to `fx.vals[i]`). Returns whether it was kept.
fn keep_validated(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, f0: crate::ssa::SsaFunction, pass: u8, fv: Option<alloc::vec::Vec<crate::witness::ValFact>>, st: &mut OptStats) -> bool {
    let g = core::mem::replace(&mut p.functions[i], f0);
    let f = &p.functions[i];
    let c = if pass == crate::opt_verify::PASS_TCO {
        crate::opt_verify::cert::cert_tco(f, &g, &crate::opt_verify::derive::derive_tco(f, &g))
    } else {
        let h = crate::opt_verify::derive::derive_licm(f, &g);
        match &fv {
            Some(v) => crate::opt_verify::cert::cert_licm(f, &g, &h, &crate::opt_verify::cert::FactView { vals: v.clone() }),
            None => None,
        }
    };
    let kept = rewrite::take_cut(&mut p.functions[i], g, c, fv, pass, st);
    if !kept && i < fx.vals.len() {
        let n = p.functions[i].val_types.len();
        fx.vals[i].resize(n, crate::witness::ValFact::Any);
    }
    kept
}

/// `bsm::hoist_starts` as a validated step: kept only when its cut-point certificate
/// (`cert::cert_bsm_hoist`) validates; otherwise the input and its fact row are put back.
fn bsm_validated(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) -> u32 {
    if !st.opt_verify_on {
        return bsm::hoist_starts(&mut p.functions[i], fx, i);
    }
    let f0 = p.functions[i].clone();
    let row0 = if i < fx.vals.len() { fx.vals[i].clone() } else { alloc::vec::Vec::new() };
    let n = bsm::hoist_starts(&mut p.functions[i], fx, i);
    if n == 0 {
        return 0;
    }
    let g = core::mem::replace(&mut p.functions[i], f0);
    let h = crate::opt_verify::derive::derive_bsm_hoist(&p.functions[i], &g);
    let c = crate::opt_verify::cert::cert_bsm_hoist(&p.functions[i], &g, &h);
    if rewrite::take_cut(&mut p.functions[i], g, c, None, crate::opt_verify::PASS_BSM_HOIST, st) {
        n
    } else {
        if i < fx.vals.len() {
            fx.vals[i] = row0;
        }
        0
    }
}

/// `tco::tco` as a validated step (`keep_validated`).
fn tco_validated(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) -> u32 {
    if !st.opt_verify_on {
        return tco::tco(p, i, fx);
    }
    let f0 = p.functions[i].clone();
    let n = tco::tco(p, i, fx);
    if n > 0 && !keep_validated(p, fx, i, f0, crate::opt_verify::PASS_TCO, None, st) {
        0
    } else {
        n
    }
}

/// `licm::licm` as a validated step (`keep_validated`; the certificate cites the facts of the
/// input it ran with).
fn licm_validated(p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) -> u32 {
    if !st.opt_verify_on {
        return licm::licm(p, i, fx);
    }
    let f0 = p.functions[i].clone();
    let fv = crate::opt_verify::cert::FactView::of(fx, i, &f0);
    let n = licm::licm(p, i, fx);
    if n > 0 && !keep_validated(p, fx, i, f0, crate::opt_verify::PASS_LICM, Some(fv.vals), st) {
        0
    } else {
        n
    }
}

/// `sink::sink_boxes` as a validated step (see `rewrite::take_cut`).
fn sink_validated(f: &mut crate::ssa::SsaFunction, st: &mut OptStats) -> u32 {
    if !st.opt_verify_on {
        return sink::sink_boxes(f);
    }
    let mut g = f.clone();
    let n = sink::sink_boxes(&mut g);
    if n == 0 {
        return 0;
    }
    let h = crate::opt_verify::derive::derive_sink(f, &g);
    let c = crate::opt_verify::cert::cert_sink(f, &g, &h);
    if rewrite::take_cut(f, g, c, None, crate::opt_verify::PASS_SINK, st) {
        n
    } else {
        0
    }
}

/// Record a Route B rejection in `st`: the counter, and the least `(function, pass, reason)`
/// seen (order-independent, so sequential and parallel drivers report the same one).
pub fn note_verify_reject(st: &mut OptStats, func: u32, pass: u8, code: u8) {
    let smaller = st.opt_verify_rejected == 0
        || func < st.opt_verify_reject_fn
        || (func == st.opt_verify_reject_fn
            && (pass < st.opt_verify_reject_pass
                || (pass == st.opt_verify_reject_pass && code < st.opt_verify_reject_code)));
    if smaller {
        st.opt_verify_reject_fn = func;
        st.opt_verify_reject_pass = pass;
        st.opt_verify_reject_code = code;
    }
    st.opt_verify_rejected += 1;
}

/// Add the Route B validation counters of `src` into `dst`.
pub fn add_verify_stats(dst: &mut OptStats, src: &OptStats) {
    if src.opt_verify_rejected > 0 {
        let n = dst.opt_verify_rejected;
        note_verify_reject(dst, src.opt_verify_reject_fn, src.opt_verify_reject_pass, src.opt_verify_reject_code);
        dst.opt_verify_rejected = n + src.opt_verify_rejected;
    }
    dst.opt_verify_validated += src.opt_verify_validated;
    dst.opt_verify_on |= src.opt_verify_on;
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
    add_verify_stats(dst, src);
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
    dualabi::redirect_all(&mut run.p, &mut run.fx, &run.specs);
    if round == 0 {
        let mut i = 0;
        while i < run.specs.len() {
            let wi = run.specs[i].worker;
            if !keep.contains(wi) {
                if let Some(si) = specret::spec_return(&mut run.p, &mut run.fx, wi, &mut run.st) {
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
    given
}

/// Final, fact-independent cleanup of one function for the backend: cleanup and scheduler
/// (`rewrite::cleanup_then_schedule`), trivial-phi forwarding (see
/// `rewrite::forward_single_pred_params`), cleanup and scheduler again.
pub fn finish_one(f: &mut crate::ssa::SsaFunction, st: &mut OptStats) {
    rewrite::cleanup_then_schedule(f, st);
    rewrite::forward_single_pred_params(f, st);
    rewrite::cleanup_then_schedule(f, st);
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
    if run.fell_back || !valid {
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
    optimize_program_with_verify(prog, witness, false)
}

/// `optimize_program_with_stats` with the Route B validated wrappers on or off
/// (`OptStats::opt_verify_on`).
pub fn optimize_program_with_verify(
    prog: &SsaProgram,
    witness: &ProgramWitness,
    verify: bool,
) -> Result<(SsaProgram, OptStats), CompileError> {
    let mut run = opt_begin(prog, witness)?;
    run.st.opt_verify_on = verify;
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
