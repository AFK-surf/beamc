//! Track 7C: the multi-core compile pipeline and `--timings`.
//!
//! `beamc-core` stays `#![no_std]` and single-threaded; this module runs its per-module
//! and per-function steps on every core with `std::thread::scope`, always gathering
//! results in input order, so the output is byte-identical to the sequential reference
//! pipeline (`beamc_core::opt::optimize_program`, `beamc_core::lower_rt::lower_program`):
//!
//! * decode: one `.beam` per task;
//! * V3 scalar rounds: `opt::scalar_pre` / `opt::scalar_post` are function-local (see
//!   `beamc_core::opt::OptRun`), so each worker swaps the functions it owns into a private
//!   *shell* program (same function count, empty bodies elsewhere, shared read-only
//!   literals and return facts), runs the step there and swaps them back; the
//!   order-dependent `opt::scalar_spec` (it appends clones) stays sequential;
//! * IRC register allocation (already per function, `beamc_oracle::parallel`);
//! * V4 `lower_rt`: one function per task;
//! * V5 isel + validation: `compute_nothrow` once, then `mach::select_function` per task
//!   (Track 8B);
//! * V6 encode: `encode::encode_function_code` per task, then one sequential
//!   `encode::assemble_program` (layout, wrappers/x-entries, tables; Track 8B).
//!
//! The whole-program steps (lift, oracle inference, the facts certificate — a worklist since
//! Track 8B —, inlining, SROA / Dual ABI planning) run sequentially and are timed.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

use beamc_core::beam::{BeamModule, BeamProgram};
use beamc_core::opt::facts::Facts;
use beamc_core::opt::util::BitSet;
use beamc_core::opt::{self, OptRun, OptStats};
use beamc_core::ssa::{CallConv, FuncId, SsaFunction, SsaProgram};
use beamc_core::witness::ProgramWitness;
use beamc_core::CompileError;

// ---------------------------------------------------------------------------------------------
// Timings.
// ---------------------------------------------------------------------------------------------

/// Which of the two cost classes a stage belongs to (Architect's two-tier budget):
/// work `go build` does too, or BEAM-specific added value Go does not need.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StageClass {
    /// Same kind of work as `go build` (decode/parse, SSA build, local optimisation,
    /// register allocation, lowering, codegen, object writing).
    Base,
    /// BEAM-specific: dynamic-type inference, oracle planning and the verified core's
    /// witness re-checks (facts certificate, IR contract / CoreSSA re-verification).
    BeamExtra,
}

pub fn stage_class(name: &str) -> StageClass {
    if name.starts_with("oracle.") || name.starts_with("V3.check") || name == "V3.facts" {
        // `V3.check_*`: IR contract + CoreSSA re-verification + soft-RT post-condition;
        // `V3.facts`: the facts-certificate re-check of the oracle's witness.
        StageClass::BeamExtra
    } else {
        StageClass::Base
    }
}

/// Wall-clock time of each pipeline stage, in order (`--timings` / `BEAMC_TIMINGS=1`).
#[derive(Debug, Clone)]
pub struct Timings {
    pub enabled: bool,
    pub stages: Vec<(&'static str, f64)>,
    start: Instant,
    last: Instant,
}

impl Default for Timings {
    fn default() -> Self {
        Self::new(false)
    }
}

impl Timings {
    pub fn new(enabled: bool) -> Self {
        let now = Instant::now();
        Timings {
            enabled,
            stages: Vec::new(),
            start: now,
            last: now,
        }
    }

    /// `true` when `--timings` was requested or `BEAMC_TIMINGS` is set (non-empty, not `0`).
    pub fn from_env() -> Self {
        let on = std::env::var("BEAMC_TIMINGS")
            .map(|v| !v.is_empty() && v != "0")
            .unwrap_or(false);
        Self::new(on)
    }

    /// Close the current stage under `name` (milliseconds since the previous mark).
    pub fn mark(&mut self, name: &'static str) {
        let now = Instant::now();
        let ms = now.duration_since(self.last).as_secs_f64() * 1e3;
        self.last = now;
        if let Some(e) = self.stages.iter_mut().find(|(n, _)| *n == name) {
            e.1 += ms;
        } else {
            self.stages.push((name, ms));
        }
    }

    pub fn total_ms(&self) -> f64 {
        self.last.duration_since(self.start).as_secs_f64() * 1e3
    }

    pub fn ms(&self, name: &str) -> f64 {
        self.stages
            .iter()
            .filter(|(n, _)| *n == name)
            .map(|(_, t)| *t)
            .sum()
    }

    /// `(base_ms, beam_extra_ms)`.
    pub fn split(&self) -> (f64, f64) {
        let mut base = 0.0;
        let mut extra = 0.0;
        for (n, t) in &self.stages {
            match stage_class(n) {
                StageClass::Base => base += t,
                StageClass::BeamExtra => extra += t,
            }
        }
        (base, extra)
    }

    /// Human-readable table (stderr of `beamc --timings`).
    pub fn report(&self) -> String {
        use std::fmt::Write as _;
        let total = self.total_ms().max(1e-9);
        let mut s = String::new();
        let _ = writeln!(s, "beamc timings (wall, {} threads):", worker_threads());
        for (n, t) in &self.stages {
            let tag = match stage_class(n) {
                StageClass::Base => "",
                StageClass::BeamExtra => "  [beam-extra]",
            };
            let _ = writeln!(s, "  {n:<22} {t:>10.1} ms {:>5.1}%{tag}", t / total * 100.0);
        }
        let (base, extra) = self.split();
        let _ = writeln!(s, "  {:<22} {:>10.1} ms", "total", total);
        let _ = writeln!(
            s,
            "  {:<22} {:>10.1} ms {:>5.1}%",
            "base (Go-equivalent)",
            base,
            base / total * 100.0
        );
        let _ = writeln!(
            s,
            "  {:<22} {:>10.1} ms {:>5.1}%",
            "beam-extra",
            extra,
            extra / total * 100.0
        );
        s
    }
}

// ---------------------------------------------------------------------------------------------
// Parallel helpers.
// ---------------------------------------------------------------------------------------------

/// Worker threads (`BEAMC_THREADS` overrides; default: all cores).
pub fn worker_threads() -> usize {
    if let Some(n) = std::env::var("BEAMC_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
    {
        return n.max(1);
    }
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

/// `items.iter().enumerate().map(f)` on all cores; results in input order.
pub fn par_map<T: Sync, R: Send>(items: &[T], f: impl Fn(usize, &T) -> R + Sync) -> Vec<R> {
    let n = items.len();
    let threads = worker_threads().min(n);
    if threads <= 1 {
        return items.iter().enumerate().map(|(i, x)| f(i, x)).collect();
    }
    let cursor = AtomicUsize::new(0);
    let parts: Mutex<Vec<(usize, R)>> = Mutex::new(Vec::with_capacity(n));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let i = cursor.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    local.push((i, f(i, &items[i])));
                }
                parts.lock().unwrap().extend(local);
            });
        }
    });
    let mut parts = parts.into_inner().unwrap();
    parts.sort_unstable_by_key(|(i, _)| *i);
    parts.into_iter().map(|(_, r)| r).collect()
}

// ---------------------------------------------------------------------------------------------
// Decode.
// ---------------------------------------------------------------------------------------------

/// Decode every `.beam` concurrently (module order preserved; first error wins).
pub fn decode_all(raw: &[&[u8]]) -> Result<BeamProgram, CompileError> {
    let decoded: Vec<Result<BeamModule, CompileError>> =
        par_map(raw, |_, b| beamc_core::beam::decode_module(b));
    let mut modules = Vec::with_capacity(decoded.len());
    for m in decoded {
        modules.push(m?);
    }
    Ok(BeamProgram { modules })
}

// ---------------------------------------------------------------------------------------------
// V3: verified optimizer, scalar rounds on all cores.
// ---------------------------------------------------------------------------------------------

/// A function-local V3 step (see `beamc_core::opt::OptRun`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    /// Step 4 (`opt::fold_one`).
    Fold,
    /// Step 6 (`opt::tco_one`).
    Tco,
    /// Scalar round, first half (`opt::scalar_pre`).
    Pre,
    /// Scalar round, second half (`opt::scalar_post`).
    Post,
    /// Both halves (rounds without loop speculation).
    Both,
}

fn run_step(p: &mut SsaProgram, fx: &mut Facts, i: usize, half: Half, st: &mut OptStats) {
    match half {
        Half::Fold => opt::fold_one(p, fx, i),
        Half::Tco => opt::tco_one(p, fx, i, st),
        Half::Pre => opt::scalar_pre(p, fx, i, st),
        Half::Post => opt::scalar_post(p, fx, i, st),
        Half::Both => {
            opt::scalar_pre(p, fx, i, st);
            opt::scalar_post(p, fx, i, st);
        }
    }
}

fn empty_function() -> SsaFunction {
    SsaFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity: 0,
        conv: CallConv::Boxed,
        param_types: Vec::new(),
        ret_types: Vec::new(),
        blocks: Vec::new(),
        val_types: Vec::new(),
    }
}

/// Functions per work item (amortizes the queue; small enough to balance giant functions).
const CHUNK: usize = 16;

/// A worker's private program/facts: the same function count as the real program, empty
/// bodies except the function being processed (swapped in and out), and a copy of the
/// read-only context (literals, atoms, exports, return facts). Reused across V3 phases.
struct Shell {
    p: SsaProgram,
    fx: Facts,
}

/// Shells kept across the V3 phases of one `optimize_program_par` run.
#[derive(Default)]
struct ShellPool {
    shells: Vec<Shell>,
}

impl Shell {
    fn new(run: &OptRun) -> Shell {
        let n = run.p.functions.len();
        Shell {
            p: SsaProgram {
                atom_table: run.p.atom_table.clone(),
                functions: (0..n).map(|_| empty_function()).collect(),
                exports: run.p.exports.clone(),
                literals: run.p.literals.clone(),
                on_load: run.p.on_load.clone(),
                records: run.p.records.clone(),
            },
            fx: Facts {
                vals: vec![Vec::new(); n],
                rets: run.fx.rets.clone(),
                exec: vec![BitSet::new(0); n],
                accepted: run.fx.accepted.clone(),
            },
        }
    }

    /// Bring a pooled shell up to date with `run` (functions appended since, return facts
    /// and the accepted set). The non-function context never changes during V3 (no V3
    /// pass touches literals, atoms, exports, `on_load` or records).
    fn refresh(&mut self, run: &OptRun) {
        let n = run.p.functions.len();
        while self.p.functions.len() < n {
            self.p.functions.push(empty_function());
            self.fx.vals.push(Vec::new());
            self.fx.exec.push(BitSet::new(0));
        }
        self.fx.rets.clone_from(&run.fx.rets);
        self.fx.accepted.clone_from(&run.fx.accepted);
        debug_assert_eq!(self.p.literals.len(), run.p.literals.len());
        debug_assert_eq!(self.p.atom_table.len(), run.p.atom_table.len());
    }
}

/// Run `half` of the scalar round on functions `lo..hi` of `run`, concurrently. Equivalent
/// to the sequential loop because the steps are function-local (`opt::OptRun`).
fn par_scalar(run: &mut OptRun, pool: &mut ShellPool, lo: usize, hi: usize, half: Half) {
    let n = run.p.functions.len();
    let threads = worker_threads().min(hi.saturating_sub(lo).div_ceil(CHUNK));
    let shapes_ok = run.fx.vals.len() == n && run.fx.exec.len() == n;
    if threads <= 1 || !shapes_ok {
        let mut st = OptStats::default();
        for i in lo..hi {
            run_step(&mut run.p, &mut run.fx, i, half, &mut st);
        }
        opt::add_scalar_stats(&mut run.st, &st);
        return;
    }
    type Item<'a> = (
        usize,
        &'a mut [SsaFunction],
        &'a mut [Vec<beamc_core::witness::ValFact>],
        &'a mut [BitSet],
    );
    let shells = Mutex::new(std::mem::take(&mut pool.shells));
    let total = Mutex::new(OptStats::default());
    {
        // Build missing shells and refresh pooled ones (in parallel) before the run's
        // function slices are lent to the workers.
        let ro: &OptRun = &*run;
        let need = threads;
        let mut ready: Vec<Shell> = Vec::with_capacity(need);
        {
            let mut have = shells.lock().unwrap();
            while ready.len() < need && !have.is_empty() {
                let k = have.len() - 1;
                ready.push(have.swap_remove(k));
            }
        }
        let missing = need - ready.len();
        let builds: Vec<usize> = (0..missing).collect();
        let mut built = par_map(&builds, |_, _| Shell::new(ro));
        ready.append(&mut built);
        let idx: Vec<usize> = (0..ready.len()).collect();
        let ready_cells: Vec<Mutex<Shell>> = ready.into_iter().map(Mutex::new).collect();
        par_map(&idx, |_, &k| ready_cells[k].lock().unwrap().refresh(ro));
        *shells.lock().unwrap() = ready_cells
            .into_iter()
            .map(|m| m.into_inner().unwrap())
            .collect();
    }
    let mut items: Vec<Item<'_>> = Vec::new();
    {
        let fs = &mut run.p.functions[lo..hi];
        let vs = &mut run.fx.vals[lo..hi];
        let es = &mut run.fx.exec[lo..hi];
        let mut base = lo;
        for ((f, v), e) in fs
            .chunks_mut(CHUNK)
            .zip(vs.chunks_mut(CHUNK))
            .zip(es.chunks_mut(CHUNK))
        {
            let len = f.len();
            items.push((base, f, v, e));
            base += len;
        }
    }
    let queue = Mutex::new(items.into_iter());
    let n_now = n;
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut sh = shells.lock().unwrap().pop().expect("one shell per worker");
                let mut st = OptStats::default();
                loop {
                    let item = queue.lock().unwrap().next();
                    let Some((base, fs, vs, es)) = item else { break };
                    for k in 0..fs.len() {
                        let i = base + k;
                        std::mem::swap(&mut sh.p.functions[i], &mut fs[k]);
                        std::mem::swap(&mut sh.fx.vals[i], &mut vs[k]);
                        std::mem::swap(&mut sh.fx.exec[i], &mut es[k]);
                        run_step(&mut sh.p, &mut sh.fx, i, half, &mut st);
                        // Function-local steps never add functions (`scalar_spec` does, and
                        // runs sequentially); anything else would be lost in the shell.
                        assert!(
                            sh.p.functions.len() == n_now && sh.fx.vals.len() == n_now,
                            "V3 step {i} changed the function count inside a worker shell"
                        );
                        std::mem::swap(&mut sh.p.functions[i], &mut fs[k]);
                        std::mem::swap(&mut sh.fx.vals[i], &mut vs[k]);
                        std::mem::swap(&mut sh.fx.exec[i], &mut es[k]);
                    }
                }
                opt::add_scalar_stats(&mut total.lock().unwrap(), &st);
                shells.lock().unwrap().push(sh);
            });
        }
    });
    pool.shells = shells.into_inner().unwrap();
    let st = total.into_inner().unwrap();
    opt::add_scalar_stats(&mut run.st, &st);
}

/// One scalar round; same result as the sequential `scalar_pre`/`scalar_spec`/
/// `scalar_post` loop of `opt::optimize_program_with_stats`.
fn scalar_round_par(run: &mut OptRun, pool: &mut ShellPool, round: u32) {
    let n0 = run.p.functions.len();
    if round == 1 {
        par_scalar(run, pool, 0, n0, Half::Pre);
        for i in 0..n0 {
            opt::scalar_spec(run, i);
        }
        // Clones appended by `scalar_spec` run the whole round (they are in `no_spec`, so
        // their own `scalar_spec` is a no-op, but keep the exact sequential order).
        let n1 = run.p.functions.len();
        par_scalar(run, pool, n0, n1, Half::Pre);
        for i in n0..n1 {
            opt::scalar_spec(run, i);
        }
        let n2 = run.p.functions.len();
        debug_assert_eq!(n1, n2, "clones are never specialized again");
        par_scalar(run, pool, 0, n2, Half::Post);
    } else {
        par_scalar(run, pool, 0, n0, Half::Both);
    }
    opt::opt_end_round(run, round);
}

/// `wf::check_program` on all cores: `check_function` per function (first error in
/// function order wins, as in the sequential check), then the whole-program part.
pub fn wf_check_par(p: &SsaProgram) -> Result<(), CompileError> {
    let idx: Vec<usize> = (0..p.functions.len()).collect();
    for r in par_map(&idx, |_, &i| beamc_core::opt::wf::check_function(p, i)) {
        r?;
    }
    beamc_core::opt::wf::check_program_globals(p)
}

/// `opt::opt_checkpoint` on all cores.
fn checkpoint_par(run: &mut OptRun) {
    if opt::rounds_enabled(run) && wf_check_par(&run.p).is_err() {
        opt::opt_fail(run);
    }
}

/// Run `f` on every function of `p` (mutably), on all cores.
fn par_each_function(p: &mut SsaProgram, f: impl Fn(&mut SsaFunction) + Sync) {
    let threads = worker_threads();
    let chunks: Vec<&mut [SsaFunction]> = p.functions.chunks_mut(CHUNK).collect();
    let queue = Mutex::new(chunks.into_iter());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let item = queue.lock().unwrap().next();
                let Some(fs) = item else { break };
                for g in fs.iter_mut() {
                    f(g);
                }
            });
        }
    });
}

/// `beamc_core::opt::optimize_program_with_stats`, with every function-local step on all
/// cores and each stage timed. Same output as the sequential reference.
///
/// `facts`, when given, must be `facts::check(prog, &witness.value_facts)` (computed once by
/// `compile_beams_timed` and shared with the oracle's escape planner).
pub fn optimize_program_par(
    prog: &SsaProgram,
    witness: &ProgramWitness,
    facts: Option<Facts>,
    t: &mut Timings,
) -> Result<(SsaProgram, OptStats), CompileError> {
    wf_check_par(prog)?;
    t.mark("V3.check_input");
    let mut run = match facts {
        Some(fx) => opt::opt_begin_with_facts(prog, witness, fx),
        None => {
            let fx = beamc_core::opt::facts::check(prog, &witness.value_facts);
            t.mark("V3.facts");
            opt::opt_begin_with_facts(prog, witness, fx)
        }
    };
    t.mark("V3.begin");
    let mut pool = ShellPool::default();
    if opt::rounds_enabled(&run) {
        let n = run.p.functions.len();
        par_scalar(&mut run, &mut pool, 0, n, Half::Fold);
        opt::opt_fold_done(&mut run);
    }
    t.mark("V3.fold");
    checkpoint_par(&mut run);
    t.mark("V3.check_stages");
    opt::opt_inline(&mut run);
    t.mark("V3.inline");
    if opt::rounds_enabled(&run) {
        let n = run.p.functions.len();
        par_scalar(&mut run, &mut pool, 0, n, Half::Tco);
        opt::opt_tco_done(&mut run);
    }
    t.mark("V3.tco");
    checkpoint_par(&mut run);
    t.mark("V3.check_stages");
    opt::opt_sroa_dualabi(&mut run, witness);
    t.mark("V3.sroa_dualabi");
    checkpoint_par(&mut run);
    t.mark("V3.check_stages");
    opt::opt_prepare_rounds(&mut run);
    if opt::rounds_enabled(&run) {
        for round in 0..opt::SCALAR_ROUNDS {
            scalar_round_par(&mut run, &mut pool, round);
        }
    }
    t.mark("V3.scalar_rounds");
    let mut valid = true;
    if opt::rounds_enabled(&run) {
        par_each_function(&mut run.p, opt::finish_one);
        opt::opt_finish_flags(&mut run, witness);
        t.mark("V3.finish");
        let p = &run.p;
        let idx: Vec<usize> = (0..p.functions.len()).collect();
        let r = &run;
        valid = wf_check_par(p).is_ok()
            && par_map(&idx, |_, &i| {
                beamc_core::ssa::verify_function(&p.functions[i]).is_ok()
                    && opt::soft_rt_ok_one(r, i)
            })
            .into_iter()
            .all(|ok| ok);
    }
    let out = opt::opt_result(run, prog, valid);
    t.mark("V3.check_final");
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// V4: lowering on all cores.
// ---------------------------------------------------------------------------------------------

/// `beamc_core::lower_rt::lower_program`, one function per task.
pub fn lower_program_par(
    prog: &SsaProgram,
) -> Result<beamc_core::lower_rt::LowProgram, CompileError> {
    let all = beamc_core::lower_rt::program_all_atom_id(prog);
    let lowered = par_map(&prog.functions, |_, f| {
        beamc_core::lower_rt::lower_function_with_atom(f, all)
    });
    let mut functions = Vec::with_capacity(lowered.len());
    for (i, l) in lowered.into_iter().enumerate() {
        if prog.functions[i].id.0 as usize != i {
            return Err(CompileError {
                stage: "V4",
                message: "function id does not match its index".into(),
            });
        }
        functions.push(l?);
    }
    beamc_core::lower_rt::low_program_from(prog, functions)
}

// ---------------------------------------------------------------------------------------------
// V5: instruction selection on all cores.
// ---------------------------------------------------------------------------------------------

/// `beamc_core::mach::select_and_validate`, one function per task: the whole-program
/// `compute_nothrow` fixpoint runs once, then every function is selected and validated on its
/// own (`select_function` reads the program, the witnesses and `nothrow` only), in function
/// order (the first error in function order wins).
pub fn select_program_par(
    low: &beamc_core::lower_rt::LowProgram,
    target: beamc_core::Target,
    regalloc: &[beamc_core::witness::FuncRegAllocWitness],
) -> Result<beamc_core::mach::PhysMachProgram, CompileError> {
    let nothrow = beamc_core::mach::compute_nothrow(low);
    let idx: Vec<usize> = (0..low.functions.len()).collect();
    let selected = par_map(&idx, |_, &i| {
        beamc_core::mach::select_function(low, i, target, regalloc, &nothrow)
    });
    let mut functions = Vec::with_capacity(selected.len());
    for f in selected {
        functions.push(f?);
    }
    Ok(beamc_core::mach::PhysMachProgram {
        atom_table: low.atom_table.clone(),
        functions,
        exports: low.exports.clone(),
        literals: low.literals.clone(),
        on_load: low.on_load.clone(),
        records: low.records.clone(),
    })
}

// ---------------------------------------------------------------------------------------------
// V6: encoding on all cores.
// ---------------------------------------------------------------------------------------------

/// `beamc_core::encode::encode_program`, one function per task: every function's code is
/// encoded on its own (`encode_function_code`), then laid out in function order by
/// `assemble_program` (byte-identical; the first error in function order wins).
pub fn encode_program_par(
    prog: &beamc_core::mach::PhysMachProgram,
    target: beamc_core::Target,
) -> Result<beamc_core::encode::CompiledProgram, CompileError> {
    use beamc_core::encode::{assemble_program, encode_context, encode_function_code};
    let ctx = encode_context(prog);
    let idx: Vec<usize> = (0..prog.functions.len()).collect();
    let coded = par_map(&idx, |_, &i| encode_function_code(prog, &ctx, i, target));
    let mut codes = Vec::with_capacity(coded.len());
    for c in coded {
        codes.push(c?);
    }
    assemble_program(prog, target, codes)
}
