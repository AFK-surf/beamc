//! Track 7C: the multi-core compile pipeline and `--timings`.
//!
//! `beamc-core` stays `#![no_std]` and single-threaded; this module runs its per-module
//! and per-function steps on every core with `std::thread::scope`, always gathering
//! results in input order, so the output is byte-identical to the sequential reference
//! pipeline (`beamc_core::opt::optimize_program`, `beamc_core::lower_rt::lower_program`):
//!
//! * decode: one `.beam` per task;
//! * lift: program tables once, then one function per task (`lift_program_par`, Track 9B);
//! * V3 scalar rounds: `opt::scalar_pre` / `opt::scalar_post` are function-local (see
//!   `beamc_core::opt::OptRun`), so each worker swaps the functions it owns into a private
//!   *shell* program (same function count, empty bodies elsewhere, shared read-only
//!   literals and return facts), runs the step there and swaps them back; the
//!   order-dependent `opt::scalar_spec` (it appends clones) stays sequential. Since Route B
//!   P3 every function's three rounds + `finish_one` first run as one unit from its keyed
//!   context (`v3_cache::run_local`, in a neutral shell, or a V3 cache hit); only the
//!   functions that append clones take the round-by-round path below;
//! * IRC register allocation (already per function, `beamc_oracle::parallel`);
//! * V4 `lower_rt`: one function per task;
//! * V5 isel + validation: `compute_nothrow` once, then `mach::select_function` per task
//!   (Track 8B);
//! * V6 encode: `encode::encode_function_code` per task, then one sequential
//!   `encode::assemble_program` (layout, wrappers/x-entries, tables; Track 8B).
//!
//! The whole-program steps (lift, oracle inference, the facts certificate — a worklist since
//! Track 8B —, inlining, SROA / Dual ABI planning) run sequentially and are timed.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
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

/// Worker threads (`BEAMC_THREADS` overrides; default: all cores, cached via `OnceLock`).
pub fn worker_threads() -> usize {
    if let Some(n) = std::env::var("BEAMC_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
    {
        return n.max(1);
    }
    static AVAIL_CORES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *AVAIL_CORES.get_or_init(|| {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    })
}

/// Dynamic chunk size balancing atomic/queue overhead against load balance across 4–16+ cores.
#[inline]
fn work_chunk(n: usize, threads: usize) -> usize {
    (n / (threads.max(1) * 4)).clamp(1, 64)
}

/// `items.iter().enumerate().map(f)` on all cores; results in input order.
pub fn par_map<T: Sync, R: Send>(items: &[T], f: impl Fn(usize, &T) -> R + Sync) -> Vec<R> {
    par_map_with_threads(items, worker_threads(), f)
}

/// Like [`par_map`], with an explicit worker thread count (capped to `items.len()`).
pub(crate) fn par_map_with_threads<T: Sync, R: Send>(
    items: &[T],
    max_threads: usize,
    f: impl Fn(usize, &T) -> R + Sync,
) -> Vec<R> {
    let n = items.len();
    let threads = max_threads.min(n);
    if threads <= 1 {
        return items.iter().enumerate().map(|(i, x)| f(i, x)).collect();
    }
    let chunk = work_chunk(n, threads);
    let cursor = AtomicUsize::new(0);
    let chunks: Mutex<Vec<(usize, Vec<R>)>> = Mutex::new(Vec::with_capacity(n.div_ceil(chunk)));
    beamc_oracle::parallel::broadcast(threads, &|| {
        let mut local: Vec<(usize, Vec<R>)> = Vec::new();
        loop {
            let start = cursor.fetch_add(chunk, Ordering::Relaxed);
            if start >= n {
                break;
            }
            let end = (start + chunk).min(n);
            let mut buf = Vec::with_capacity(end - start);
            for (offset, item) in items[start..end].iter().enumerate() {
                buf.push(f(start + offset, item));
            }
            local.push((start, buf));
        }
        chunks.lock().unwrap().extend(local);
    });
    let mut chunks = chunks.into_inner().unwrap();
    chunks.sort_unstable_by_key(|(start, _)| *start);
    let mut out = Vec::with_capacity(n);
    for (_, buf) in chunks {
        out.extend(buf);
    }
    out
}

/// Apply `f` to disjoint mutable chunks of `items` on the shared persistent worker pool.
pub(crate) fn par_for_each_chunk_mut<T: Send>(items: &mut [T], f: impl Fn(&mut [T]) + Sync) {
    let n = items.len();
    if n == 0 {
        return;
    }
    let threads = worker_threads().min(n);
    if threads <= 1 || n <= 64 {
        f(items);
        return;
    }
    let chunk_len = (n / (threads * 4)).max(64);
    let queue: Mutex<Vec<&mut [T]>> = Mutex::new(items.chunks_mut(chunk_len).collect());
    beamc_oracle::parallel::broadcast(threads, &|| {
        loop {
            let chunk = {
                let mut q = queue.lock().unwrap();
                q.pop()
            };
            let Some(chunk) = chunk else {
                break;
            };
            f(chunk);
        }
    });
}

// ---------------------------------------------------------------------------------------------
// Decode.
// ---------------------------------------------------------------------------------------------

/// Decode every `.beam` concurrently (module order preserved; first error wins).
pub fn decode_all(raw: &[&[u8]]) -> Result<BeamProgram, CompileError> {
    let decoded: Vec<Result<BeamModule, CompileError>> = par_map(raw, |_, b| crate::decode_beam(b));
    let mut modules = Vec::with_capacity(decoded.len());
    for m in decoded {
        modules.push(m?);
    }
    Ok(BeamProgram { modules })
}

// ---------------------------------------------------------------------------------------------
// Lift.
// ---------------------------------------------------------------------------------------------

/// `beamc_core::ssa::lift_program` on all cores (Track 9B): the program tables are prepared
/// once (`lift_prepare`), every function is lifted and verified on its own against the
/// prepared literal pool (`lift_planned`), and `lift_finish` renumbers each function's own
/// literal nodes to where the sequential lifter puts them. Identical output (the first
/// error in function order wins, as in the sequential loop).
pub fn lift_program_par(beam: &BeamProgram) -> Result<SsaProgram, CompileError> {
    lift_program_par_timed(beam, &mut Timings::default())
}

/// `lift_program_par`, marking `lift.prepare` and `lift` in `t`.
pub fn lift_program_par_timed(
    beam: &BeamProgram,
    t: &mut Timings,
) -> Result<SsaProgram, CompileError> {
    lift_program_par_timed_with_mode(beam, false, t)
}

pub(crate) fn lift_program_par_timed_with_mode(
    beam: &BeamProgram,
    defer_on_load: bool,
    t: &mut Timings,
) -> Result<SsaProgram, CompileError> {
    let plan = beamc_core::ssa::lift_prepare_with_on_load(beam, defer_on_load)?;
    t.mark("lift.prepare");
    let idx: Vec<usize> = (0..plan.function_count()).collect();
    let lifted = par_map(&idx, |_, &f| beamc_core::ssa::lift_planned(&plan, f));
    let mut functions = Vec::with_capacity(lifted.len());
    let mut lits = Vec::with_capacity(lifted.len());
    for r in lifted {
        let (f, l) = r?;
        functions.push(f);
        lits.push(l);
    }
    let p = beamc_core::ssa::lift_finish(plan, functions, lits)?;
    t.mark("lift");
    Ok(p)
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
        Half::Fold => opt::fold_one(p, fx, i, st),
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
const CHUNK: usize = 64;

/// `par_scalar` runs ranges shorter than this sequentially, in place.
const SMALL_RANGE: usize = 512;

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
fn par_scalar(
    run: &mut OptRun,
    pool: &mut ShellPool,
    lo: usize,
    hi: usize,
    half: Half,
    skip: Option<&BitSet>,
) {
    let n = run.p.functions.len();
    let skipped = |i: usize| skip.is_some_and(|s| s.contains(i));
    // Work left in the range (Track 11B: on a warm rebuild almost every function is a V3
    // cache hit and skipped).
    let work = match skip {
        None => hi.saturating_sub(lo),
        Some(_) => (lo..hi).filter(|&i| !skipped(i)).count(),
    };
    // Small ranges (the round-1 loop clones, ~100 functions; the misses of a warm rebuild)
    // are cheaper in place than building a shell per worker; refreshing pooled shells is
    // cheap (Track 11B-2: the ~100 misses of a warm rebuild include the largest loop
    // functions, ~0.1 s in place), so they use the shells already pooled.
    let threads = if work < SMALL_RANGE {
        let pooled = pool.shells.len();
        if pooled >= 2 && work >= 8 {
            pooled.min(worker_threads()).min(work.div_ceil(4))
        } else {
            1
        }
    } else {
        worker_threads().min(hi.saturating_sub(lo).div_ceil(CHUNK))
    };
    let shapes_ok = run.fx.vals.len() == n && run.fx.exec.len() == n;
    if threads <= 1 || !shapes_ok {
        let mut st = local_stats();
        for i in lo..hi {
            if !skipped(i) {
                run_step(&mut run.p, &mut run.fx, i, half, &mut st);
            }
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
        // Refresh reused pooled shells and construct missing shells in parallel before the
        // run's function slices are lent to the workers. Freshly built shells already match
        // `ro` and do not need a redundant `refresh`.
        let ro: &OptRun = &*run;
        let need = threads;
        let mut reused: Vec<Shell> = Vec::with_capacity(need);
        {
            let mut have = shells.lock().unwrap();
            while reused.len() < need && !have.is_empty() {
                let k = have.len() - 1;
                reused.push(have.swap_remove(k));
            }
        }
        let missing = need - reused.len();
        let ready: Vec<Shell> = if reused.is_empty() {
            let builds: Vec<usize> = (0..missing).collect();
            par_map(&builds, |_, _| Shell::new(ro))
        } else {
            let reused_cells: Vec<Mutex<Shell>> = reused.into_iter().map(Mutex::new).collect();
            let tasks: Vec<usize> = (0..need).collect();
            let mut built: Vec<Option<Shell>> = par_map(&tasks, |_, &k| {
                if k < reused_cells.len() {
                    reused_cells[k].lock().unwrap().refresh(ro);
                    None
                } else {
                    Some(Shell::new(ro))
                }
            });
            let mut out: Vec<Shell> = reused_cells
                .into_iter()
                .map(|m| m.into_inner().unwrap())
                .collect();
            out.extend(built.drain(..).flatten());
            out
        };
        *shells.lock().unwrap() = ready;
    }
    let chunk = work_chunk(hi.saturating_sub(lo), threads);
    let mut items: Vec<Item<'_>> = Vec::new();
    {
        let fs = &mut run.p.functions[lo..hi];
        let vs = &mut run.fx.vals[lo..hi];
        let es = &mut run.fx.exec[lo..hi];
        let mut base = lo;
        for ((f, v), e) in fs
            .chunks_mut(chunk)
            .zip(vs.chunks_mut(chunk))
            .zip(es.chunks_mut(chunk))
        {
            let len = f.len();
            if skip.is_none() || (base..base + len).any(|i| !skipped(i)) {
                items.push((base, f, v, e));
            }
            base += len;
        }
    }
    let queue = Mutex::new(items.into_iter());
    let n_now = n;
    beamc_oracle::parallel::broadcast(threads, &|| {
                let mut sh = shells.lock().unwrap().pop().expect("one shell per worker");
                let mut st = local_stats();
                loop {
                    let item = queue.lock().unwrap().next();
                    let Some((base, fs, vs, es)) = item else { break };
                    for k in 0..fs.len() {
                        let i = base + k;
                        if skipped(i) {
                            continue;
                        }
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
    pool.shells = shells.into_inner().unwrap();
    let st = total.into_inner().unwrap();
    opt::add_scalar_stats(&mut run.st, &st);
}

/// One scalar round; same result as the sequential `scalar_pre`/`scalar_spec`/
/// `scalar_post` loop of `opt::optimize_program_with_stats`.
///
/// `skip`: functions whose whole rounds + `finish_one` come from the local phase (Route B P3:
/// `v3_cache::run_local` or a V3 cache hit);
/// `versioned[i]` is set for every function round 1's `scalar_spec` appended clones of, and
/// every Dual ABI worker round 0's `spec_return` gave an unboxed-return clone (the cache
/// stores neither: their rounds are not function-local).
fn scalar_round_par(
    run: &mut OptRun,
    pool: &mut ShellPool,
    round: u32,
    skip: Option<&BitSet>,
    versioned: &mut BitSet,
) {
    let n0 = run.p.functions.len();
    if round == 1 {
        par_scalar(run, pool, 0, n0, Half::Pre, skip);
        // `scalar_spec` versions the natural loops of one function (it only rewrites that
        // function and appends clones), so a loop-free function is left untouched: find the
        // functions with loops on all cores, then run the order-dependent step on those only
        // (Track 9B; same program as calling it on every function).
        let has_loops = {
            use beamc_core::opt::cfg;
            par_map(&run.p.functions[..n0], |i, f| {
                !skip.is_some_and(|s| s.contains(i))
                    && !cfg::natural_loops(f, &cfg::build(f)).headers.is_empty()
            })
        };
        for (i, l) in has_loops.into_iter().enumerate() {
            if l {
                let before = run.p.functions.len();
                opt::scalar_spec(run, i);
                if run.p.functions.len() != before {
                    versioned.insert(i);
                }
            }
        }
        // Clones appended by `scalar_spec` run the whole round (they are in `no_spec`, so
        // their own `scalar_spec` is a no-op, but keep the exact sequential order).
        let n1 = run.p.functions.len();
        par_scalar(run, pool, n0, n1, Half::Pre, None);
        for i in n0..n1 {
            opt::scalar_spec(run, i);
        }
        let n2 = run.p.functions.len();
        debug_assert_eq!(n1, n2, "clones are never specialized again");
        par_scalar(run, pool, 0, n2, Half::Post, skip);
    } else {
        par_scalar(run, pool, 0, n0, Half::Both, skip);
    }
    let none = BitSet::new(0);
    for wi in opt::opt_end_round_skipping(run, round, skip.unwrap_or(&none)) {
        versioned.insert(wi);
    }
}

/// Cache-line padded atomic counter to prevent false sharing with adjacent flags.
#[repr(align(64))]
struct AlignedAtomicUsize(AtomicUsize);

/// `wf::check_program` on all cores: `check_function` per function (first error in
/// function order wins, as in the sequential check), then the whole-program part.
pub fn wf_check_par(p: &SsaProgram) -> Result<(), CompileError> {
    let n = p.functions.len();
    let threads = worker_threads().min(n);
    if threads <= 1 || n < 256 {
        for i in 0..n {
            beamc_core::opt::wf::check_function(p, i)?;
        }
        return beamc_core::opt::wf::check_program_globals(p);
    }
    let chunk = work_chunk(n, threads);
    let cursor = AlignedAtomicUsize(AtomicUsize::new(0));
    let min_err = AlignedAtomicUsize(AtomicUsize::new(usize::MAX));
    let first_err: Mutex<Option<(usize, CompileError)>> = Mutex::new(None);
    beamc_oracle::parallel::broadcast(threads, &|| loop {
        let start = cursor.0.fetch_add(chunk, Ordering::Relaxed);
        if start >= n || start >= min_err.0.load(Ordering::Relaxed) {
            break;
        }
        let end = (start + chunk).min(n);
        for i in start..end {
            if let Err(e) = beamc_core::opt::wf::check_function(p, i) {
                min_err.0.fetch_min(i, Ordering::Relaxed);
                let mut guard = first_err.lock().unwrap();
                if guard.as_ref().is_none_or(|(idx, _)| i < *idx) {
                    *guard = Some((i, e));
                }
                return;
            }
        }
    });
    if let Some((_, e)) = first_err.into_inner().unwrap() {
        return Err(e);
    }
    beamc_core::opt::wf::check_program_globals(p)
}

static WHOLE_PROGRAM_FELL_BACK: AtomicBool = AtomicBool::new(false);

/// Whether a whole-program optimizer fallback was reported in this process (the CLI builds
/// one program per process; it then skips its whole-object caches so that a rebuild runs the
/// optimizer, and warns, again).
pub fn whole_program_fell_back() -> bool {
    WHOLE_PROGRAM_FELL_BACK.load(Ordering::Relaxed)
}

/// Warn that the optimizer returns its input for the whole program (`opt::opt_result` on a
/// failed checkpoint or final validation): nothing of the program is optimized.
pub fn warn_whole_program_fallback(why: &str) {
    WHOLE_PROGRAM_FELL_BACK.store(true, Ordering::Relaxed);
    eprintln!("beamc: warning: optimizer falls back for the whole program ({why}); the whole program is compiled unoptimized");
}

/// ` = m:f/a` of function `i` of `p` (empty if out of range), for warnings.
fn function_name(p: &SsaProgram, i: usize) -> String {
    match p.functions.get(i) {
        Some(f) => {
            let atom = |a: u32| p.atom_table.get(a as usize).map(String::as_str).unwrap_or("?");
            format!(" = {}:{}/{}", atom(f.mod_atom), atom(f.fun_atom), f.arity)
        }
        None => String::new(),
    }
}

/// ` = m:f/a` of the function a `wf` message names (`... (func i)`), for warnings.
fn named_function(p: &SsaProgram, message: &str) -> String {
    let index = message.rsplit("func ").next().and_then(|r| r.trim_end_matches(')').parse::<usize>().ok());
    index.map(|i| function_name(p, i)).unwrap_or_default()
}

/// `opt::opt_checkpoint` on all cores (`stage`: the stage just run, for the warning).
fn checkpoint_par(run: &mut OptRun, stage: &str) {
    if !opt::rounds_enabled(run) {
        return;
    }
    if let Err(e) = wf_check_par(&run.p) {
        let who = named_function(&run.p, &e.message);
        warn_whole_program_fallback(&format!("IR contract after {stage}: {}{who}", e.message));
        opt::opt_fail(run);
    }
}

/// The first failing function of the final validation, for the warning (only computed on a
/// failure).
fn final_failure(run: &OptRun) -> String {
    let p = &run.p;
    for i in 0..p.functions.len() {
        if let Err(e) = beamc_core::opt::wf::check_function(p, i) {
            return format!("IR contract: {}{}", e.message, named_function(p, &e.message));
        }
        if let Err(e) = beamc_core::ssa::verify_function(&p.functions[i]) {
            return format!("CoreSSA verifier: {} (func {i}){}", e.message, function_name(p, i));
        }
        if !opt::soft_rt_ok_one(run, i) {
            return format!("soft real-time: CFG cycle without RedsCheck (func {i}){}", function_name(p, i));
        }
    }
    match beamc_core::opt::wf::check_program_globals(p) {
        Err(e) => format!("IR contract (globals): {}", e.message),
        Ok(()) => "unknown".to_string(),
    }
}

/// Run `f` on every function of `p` not in `skip` (mutably), on all cores.
fn par_each_function(p: &mut SsaProgram, skip: Option<&BitSet>, f: impl Fn(&mut SsaFunction) + Sync) {
    let skipped = |i: usize| skip.is_some_and(|s| s.contains(i));
    let work = (0..p.functions.len()).filter(|&i| !skipped(i)).count();
    if work < SMALL_RANGE {
        for (i, g) in p.functions.iter_mut().enumerate() {
            if !skipped(i) {
                f(g);
            }
        }
        return;
    }
    let threads = worker_threads();
    let chunks: Vec<(usize, &mut [SsaFunction])> = p
        .functions
        .chunks_mut(CHUNK)
        .enumerate()
        .map(|(k, c)| (k * CHUNK, c))
        .collect();
    let queue = Mutex::new(chunks.into_iter());
    beamc_oracle::parallel::broadcast(threads, &|| loop {
                let item = queue.lock().unwrap().next();
                let Some((base, fs)) = item else { break };
                for (k, g) in fs.iter_mut().enumerate() {
                    if !skipped(base + k) {
                        f(g);
                    }
                }
            });
}

/// The part of `opt::opt_begin_with_facts` that reads the input program alone (Track 9B):
/// the working copy (cloned function by function), the soft-RT input set
/// (`cfg::has_reds_free_cycle` per function) and the recursive set, on all cores. The driver
/// builds it while the oracle's type inference runs.
pub struct BeginPre {
    p: SsaProgram,
    input_bad: BitSet,
    rec: BitSet,
}

pub fn begin_prepare(prog: &SsaProgram) -> BeginPre {
    let rec = beamc_core::opt::callgraph::recursive_set(prog);
    begin_prepare_with_rec(prog, rec)
}

/// [`begin_prepare`] reusing a caller-computed `recursive_set(prog)` and fusing the soft-RT
/// cycle check with `SsaFunction::clone` into a single `par_map` pass (avoiding pool contention
/// between two nested `par_map` calls).
pub fn begin_prepare_with_rec(prog: &SsaProgram, rec: BitSet) -> BeginPre {
    use beamc_core::opt::cfg;
    let n = prog.functions.len();
    debug_assert_eq!(
        rec.words.len(),
        n.div_ceil(64),
        "recursive_set BitSet size must match prog.functions.len()"
    );
    let pairs = par_map(&prog.functions, |_, f| (cfg::has_reds_free_cycle(f), f.clone()));
    let mut input_bad = BitSet::new(n);
    let mut functions = Vec::with_capacity(n);
    for (i, (b, f)) in pairs.into_iter().enumerate() {
        if b {
            input_bad.insert(i);
        }
        functions.push(f);
    }
    let p = SsaProgram {
        atom_table: prog.atom_table.clone(),
        functions,
        exports: prog.exports.clone(),
        literals: prog.literals.clone(),
        on_load: prog.on_load.clone(),
        records: prog.records.clone(),
    };
    BeginPre { p, input_bad, rec }
}

/// `opt::opt_begin_with_facts` on all cores (Track 9B: its whole-program walks were ~0.2 s
/// of a single-threaded `V3.begin` at OTP scale): `begin_prepare`, then the core's remaining
/// steps in the core's order (certificate counts, inline-plan resolution, escape flags).
/// Same `OptRun` as the sequential begin (`parallel_pipeline_matches_sequential_reference`).
pub fn opt_begin_par(prog: &SsaProgram, witness: &ProgramWitness, fx: Facts) -> OptRun {
    if prog.functions.is_empty() {
        let mut run = opt::opt_begin_with_facts(prog, witness, fx);
        run.st.opt_verify_on = opt_verify_enabled();
        return run;
    }
    opt_begin_from(prog, begin_prepare(prog), witness, fx)
}

/// `opt_begin_par` given `pre = begin_prepare(prog)`.
fn opt_begin_from(prog: &SsaProgram, pre: BeginPre, witness: &ProgramWitness, fx: Facts) -> OptRun {
    use beamc_core::opt::{escape, inline};
    let n = prog.functions.len();
    if n == 0 {
        let mut run = opt::opt_begin_with_facts(prog, witness, fx);
        run.st.opt_verify_on = opt_verify_enabled();
        return run;
    }
    let BeginPre { p, input_bad, rec } = pre;
    let mut st = local_stats();
    for w in &witness.value_facts {
        let fi = w.func.0 as usize;
        if fi < n && fx.accepted.contains(fi) {
            st.facts_accepted += 1;
        } else {
            st.facts_rejected += 1;
        }
    }
    let keys = inline::resolve(&p, &witness.inline_sites, &rec);
    let mut run = OptRun {
        p,
        fx,
        st,
        origin: Vec::new(),
        input_bad,
        keys,
        specs: Vec::new(),
        no_spec: BitSet::new(0),
        fell_back: false,
        empty: false,
    };
    let live = verify_noescape_par(&run.p, &witness.noescape_params);
    run.st.escape = escape::apply_with_live(
        &mut run.p,
        &run.fx,
        &witness.escape_hints,
        &witness.noescape_params,
        &live,
    );
    run
}

/// `opt::opt_finish_flags` with the per-function flag sanitizing on all cores
/// (`escape::sanitize_function_flags`, after one whole-program `verify_noescape`).
fn finish_flags_par(run: &mut OptRun, witness: &ProgramWitness) {
    use beamc_core::opt::escape;
    if !opt::rounds_enabled(run) {
        return;
    }
    let claims = &witness.noescape_params;
    let live = verify_noescape_par(&run.p, claims);
    let cidx = escape::full_claim_index(claims, run.p.functions.len());
    let fx = &run.fx;
    let cleared = std::sync::atomic::AtomicU32::new(0);
    let threads = worker_threads();
    let chunks: Vec<(usize, &mut [SsaFunction])> = run
        .p
        .functions
        .chunks_mut(CHUNK)
        .enumerate()
        .map(|(k, c)| (k * CHUNK, c))
        .collect();
    let queue = Mutex::new(chunks.into_iter());
    beamc_oracle::parallel::broadcast(threads, &|| loop {
                let item = queue.lock().unwrap().next();
                let Some((base, fs)) = item else { break };
                let mut c = 0;
                for (k, f) in fs.iter_mut().enumerate() {
                    c += escape::sanitize_function_flags(f, base + k, fx, &cidx, &live);
                }
                cleared.fetch_add(c, Ordering::Relaxed);
            });
    run.st.flags_cleared = cleared.into_inner();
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
    let fx = match facts {
        Some(fx) => fx,
        None => {
            let fx = facts_check_par(prog, &witness.value_facts);
            t.mark("V3.facts");
            fx
        }
    };
    let run = opt_begin_par(prog, witness, fx);
    optimize_from(run, prog, witness, None, t)
}

/// `optimize_program_par` given `check = wf_check_par(prog)` and `pre = begin_prepare(prog)`,
/// both computed earlier (the driver overlaps them with the oracle's type inference).
pub fn optimize_program_prepared(
    prog: &SsaProgram,
    witness: &ProgramWitness,
    fx: Facts,
    check: Result<(), CompileError>,
    pre: BeginPre,
    t: &mut Timings,
) -> Result<(SsaProgram, OptStats), CompileError> {
    optimize_program_prepared_cached(prog, witness, fx, check, pre, None, t)
}

/// The per-function V3 cache of one build (Track 11B, `v3_cache`): the loaded `v3` pack
/// (new entries are recorded in it; the caller flushes it) and this build's counts.
pub struct V3Cache<'a> {
    pub pack: &'a crate::cas::Pack,
    /// `compiler_id::compiler_digest()`; `None` (unreadable executable): the cache is not used.
    pub compiler: Option<[u8; 32]>,
    /// Functions whose rounds + `finish_one` were replayed from the pack.
    pub hits: usize,
    /// Functions computed in this build (present at the start of the rounds).
    pub misses: usize,
    /// New entries recorded in the pack.
    pub stored: usize,
    /// Stored bytes found under a key but not used (digest mismatch or malformed entry):
    /// counted as misses.
    pub rejected: usize,
    /// Functions computed by the function-local runner (`v3_cache::run_local`).
    pub local: usize,
    /// Functions that left the function-local fragment (global path; only a marker is cached).
    pub global: usize,
    /// Of those, the ones whose marker came from the pack (`run_local` skipped).
    pub known_global: usize,
    /// Workers whose neutral shell was not all placeholders after their batch (their results
    /// were discarded). Always 0 unless a V3 step writes outside its own function.
    pub shell_violations: usize,
    /// How many local runs reached `spec_loops`, `redirect_all` and the worker check.
    pub steps: crate::v3_cache::LocalCounts,
}

impl<'a> V3Cache<'a> {
    pub fn new(pack: &'a crate::cas::Pack) -> Self {
        V3Cache {
            pack,
            compiler: crate::compiler_id::compiler_digest().copied(),
            hits: 0,
            misses: 0,
            stored: 0,
            rejected: 0,
            local: 0,
            global: 0,
            known_global: 0,
            shell_violations: 0,
            steps: Default::default(),
        }
    }
}

/// `optimize_program_prepared` with the optional per-function V3 cache. Same output.
pub fn optimize_program_prepared_cached(
    prog: &SsaProgram,
    witness: &ProgramWitness,
    fx: Facts,
    check: Result<(), CompileError>,
    pre: BeginPre,
    cache: Option<&mut V3Cache<'_>>,
    t: &mut Timings,
) -> Result<(SsaProgram, OptStats), CompileError> {
    check?;
    let run = opt_begin_from(prog, pre, witness, fx);
    optimize_from(run, prog, witness, cache, t)
}

/// What the local phase decided for one function present at the start of the rounds.
enum Slot {
    /// Replayed from the pack.
    Hit(Box<crate::v3_cache::V3Entry>),
    /// Computed by `run_local`; the stored bytes when the cache is on.
    Local(Box<crate::v3_cache::V3Entry>, Option<(crate::cas::CacheKey, Vec<u8>)>),
    /// Runs on the global path (with its marker to store, when computed by `run_local` with
    /// the cache on; `None` when the marker was read from the pack).
    Global(Option<(crate::cas::CacheKey, Vec<u8>)>),
}

/// The local phase (Route B P3): every function present at the start of the scalar rounds
/// gets its keyed context; with the cache on, an intact entry under its key is a hit; every
/// other function runs `v3_cache::run_local` in a neutral shell built from that context alone
/// (functions in order of their shell's function-table length, so each worker's shell only
/// grows). Hits and local results never read the program again.
fn v3_local_phase(run: &OptRun, cache: Option<&mut V3Cache<'_>>) -> Vec<Slot> {
    use crate::v3_cache::{self, KeyedContext, LocalCounts, NeutralShell, Outcome, ProgramView, SpecRoles};
    let n = run.p.functions.len();
    let roles = SpecRoles::new(n, &run.specs);
    let pack = cache.as_ref().and_then(|c| c.compiler.map(|d| (c.pack, d)));
    let view = ProgramView {
        p: &run.p,
        fx: &run.fx,
        specs: &run.specs,
        roles: &roles,
        compiler: pack.map(|(_, d)| d).unwrap_or([0; 32]),
    };
    // Contexts, keys and hits (each entry checked against its key's digest, then decoded).
    let idx: Vec<usize> = (0..n).collect();
    // Per function: the context (kept for a miss), the key, a hit's outcome, a rejected entry.
    type First<'c> = (Option<KeyedContext<'c>>, Option<crate::cas::CacheKey>, Option<Outcome>, bool);
    let first: Vec<First<'_>> =
        par_map(&idx, |_, &i| {
            let ctx = v3_cache::keyed_context(&view, i);
            let Some((pk, _)) = pack else {
                return (Some(ctx), None, None, false);
            };
            let Some(key) = ctx.key() else {
                // A length beyond the `u32` prefix: not cached, run on the global path.
                return (None, None, Some(Outcome::Global), false);
            };
            match pk.get(&key).map(|b| v3_cache::decode_outcome(b, &key, i)) {
                Some(Ok(o)) => (None, Some(key), Some(o), false),
                // A rejected entry stays in the pack (first occurrence wins), so the result is
                // not offered for storing again (`Pack::supersede`, B2 V1.7b).
                Some(Err(_)) => (Some(ctx), None, None, true),
                None => (Some(ctx), Some(key), None, false),
            }
        });
    let mut slots: Vec<Option<Slot>> = Vec::with_capacity(n);
    let mut misses: Vec<(usize, usize)> = Vec::new();
    let mut ctxs: Vec<Option<(KeyedContext<'_>, Option<crate::cas::CacheKey>)>> = Vec::with_capacity(n);
    let mut rejected = 0;
    let mut known_global = 0;
    for (i, (ctx, key, hit, bad)) in first.into_iter().enumerate() {
        rejected += bad as usize;
        match (hit, ctx) {
            (Some(Outcome::Local(e)), _) => {
                slots.push(Some(Slot::Hit(e)));
                ctxs.push(None);
            }
            (Some(Outcome::Global), _) => {
                known_global += 1;
                slots.push(Some(Slot::Global(None)));
                ctxs.push(None);
            }
            (None, Some(c)) => {
                misses.push((c.table_len(), i));
                slots.push(None);
                ctxs.push(Some((c, key)));
            }
            (None, None) => unreachable!("a miss keeps its context"),
        }
    }
    misses.sort_unstable();
    let order: Vec<usize> = misses.into_iter().map(|(_, i)| i).collect();
    // Run the misses on all cores, one neutral shell per worker. The shells' atom table and
    // literal pool reach just past the largest in-range id any of these contexts names (no
    // larger than the program's, so an id out of the program's range stays out of the
    // shell's; `META-V3-RUNNER`'s residual, checked by `audit_keyed_context`'s padding).
    let (mut atoms, mut lits) = (0usize, 0usize);
    for &i in &order {
        let (c, _) = ctxs[i].as_ref().expect("a miss keeps its context");
        for (a, name) in &c.atoms {
            if name.is_some() {
                atoms = atoms.max(*a as usize + 1);
            }
        }
        for (l, node) in &c.literals {
            if node.is_some() {
                lits = lits.max(*l as usize + 1);
            }
        }
    }
    let threads = worker_threads().min(order.len().div_ceil(8)).max(1);
    let chunk = work_chunk(order.len(), threads).min(16);
    let cursor = AtomicUsize::new(0);
    let results: Mutex<Vec<(usize, Slot)>> = Mutex::new(Vec::with_capacity(order.len()));
    let counts = Mutex::new(LocalCounts::default());
    let violations = AtomicUsize::new(0);
    let ctxs = &ctxs;
    let order = &order;
    let job = || {
        let mut sh = NeutralShell::new(atoms, lits);
        let mut c = LocalCounts::default();
        let mut local: Vec<(usize, Slot)> = Vec::new();
        loop {
            let start = cursor.fetch_add(chunk, Ordering::Relaxed);
            if start >= order.len() {
                break;
            }
            for &i in &order[start..(start + chunk).min(order.len())] {
                let (ctx, key) = ctxs[i].as_ref().expect("a miss keeps its context");
                let o = v3_cache::run_local(&mut sh, ctx, &mut c);
                let stored = key.and_then(|k| v3_cache::encode_outcome(&k, &o).map(|b| (k, b)));
                let slot = match o {
                    Outcome::Local(e) => Slot::Local(e, stored),
                    Outcome::Global => Slot::Global(stored),
                };
                local.push((i, slot));
            }
        }
        // The shell must be all placeholders again: otherwise a step wrote outside its own
        // function, and every result this worker produced after that write may depend on it.
        // None of them is used (they run on the global path, uncached).
        if !sh.is_neutral() {
            eprintln!(
                "beamc: warning: V3 local runner left state in its shell; {} functions recomputed on the global path",
                local.len()
            );
            violations.fetch_add(1, Ordering::Relaxed);
            for (_, slot) in local.iter_mut() {
                *slot = Slot::Global(None);
            }
        }
        results.lock().unwrap().extend(local);
        counts.lock().unwrap().add(&c);
        crate::drop_in_background(sh);
    };
    if !order.is_empty() {
        beamc_oracle::parallel::broadcast(threads, &job);
    }
    for (i, slot) in results.into_inner().unwrap() {
        slots[i] = Some(slot);
    }
    let slots: Vec<Slot> = slots.into_iter().map(|s| s.expect("every function decided")).collect();
    if let Some(c) = cache {
        if c.compiler.is_some() {
            let hits = slots.iter().filter(|s| matches!(s, Slot::Hit(_))).count();
            c.hits += hits;
            c.misses += n - hits;
            c.rejected += rejected;
            c.known_global += known_global;
        }
        c.local += slots.iter().filter(|s| matches!(s, Slot::Local(..))).count();
        c.global += slots.iter().filter(|s| matches!(s, Slot::Global(_))).count();
        c.steps.add(&counts.into_inner().unwrap());
        c.shell_violations += violations.into_inner();
    }
    slots
}

/// V3 after `opt_begin` (each stage timed into `t`).
fn optimize_from(
    run: OptRun,
    prog: &SsaProgram,
    witness: &ProgramWitness,
    cache: Option<&mut V3Cache<'_>>,
    t: &mut Timings,
) -> Result<(SsaProgram, OptStats), CompileError> {
    Ok(optimize_from_cached(run, prog, witness, cache, t))
}

/// V3 from `opt_begin` up to the scalar rounds: fold, inlining, TCO, SROA / Dual ABI and
/// the round setup, with the core's checkpoints (each stage timed into `t`).
fn v3_until_rounds(run: &mut OptRun, pool: &mut ShellPool, witness: &ProgramWitness, t: &mut Timings) {
    t.mark("V3.begin");
    if opt::rounds_enabled(run) {
        let n = run.p.functions.len();
        par_scalar(run, pool, 0, n, Half::Fold, None);
        opt::opt_fold_done(run);
    }
    t.mark("V3.fold");
    checkpoint_par(run, "fold");
    t.mark("V3.check_stages");
    opt::opt_inline(run);
    t.mark("V3.inline");
    if opt::rounds_enabled(run) {
        let n = run.p.functions.len();
        par_scalar(run, pool, 0, n, Half::Tco, None);
        opt::opt_tco_done(run);
    }
    t.mark("V3.tco");
    checkpoint_par(run, "inline/tco");
    t.mark("V3.check_stages");
    opt::opt_sroa_dualabi(run, witness);
    t.mark("V3.sroa_dualabi");
    checkpoint_par(run, "sroa/dualabi");
    t.mark("V3.check_stages");
    opt::opt_prepare_rounds(run);
}

/// Test hook (Track 11B): the V3 state at the start of the scalar rounds, i.e. what the V3
/// cache keys are computed from (`v3_cache::audit_keyed_context`).
#[doc(hidden)]
pub fn v3_rounds_start(prog: &SsaProgram, witness: &ProgramWitness) -> OptRun {
    let fx = facts_check_par(prog, &witness.value_facts);
    let mut run = opt_begin_par(prog, witness, fx);
    v3_until_rounds(&mut run, &mut ShellPool::default(), witness, &mut Timings::default());
    run
}

fn optimize_from_cached(
    mut run: OptRun,
    prog: &SsaProgram,
    witness: &ProgramWitness,
    mut cache: Option<&mut V3Cache<'_>>,
    t: &mut Timings,
) -> (SsaProgram, OptStats) {
    let mut pool = ShellPool::default();
    v3_until_rounds(&mut run, &mut pool, witness, t);
    let mut valid = true;
    let mut new_entries: Vec<(crate::cas::CacheKey, Vec<u8>)> = Vec::new();
    if opt::rounds_enabled(&run) {
        // Route B P3: every function's rounds + `finish_one` come from its keyed context
        // (`v3_cache::run_local`, or the pack); only the functions that leave the
        // function-local fragment (loop versioning, speculative unboxed returns) run the
        // global rounds below, on a program whose other bodies are emptied (their signatures
        // stay: a redirected call reads its worker's return types).
        let slots = v3_local_phase(&run, cache.as_deref_mut());
        t.mark("V3.local");
        let mut skip = BitSet::new(slots.len());
        let mut stale: Vec<Vec<beamc_core::ssa::SsaBlock>> = Vec::new();
        for (i, s) in slots.iter().enumerate() {
            if !matches!(s, Slot::Global(_)) {
                skip.insert(i);
                stale.push(std::mem::take(&mut run.p.functions[i].blocks));
            }
        }
        crate::drop_in_background(stale);
        let mut versioned = BitSet::new(0);
        for round in 0..opt::SCALAR_ROUNDS {
            scalar_round_par(&mut run, &mut pool, round, Some(&skip), &mut versioned);
        }
        t.mark("V3.scalar_rounds");
        // Worker shells are only used during `V3.fold`, `V3.tco`, and `V3.scalar_rounds`;
        // release them off the critical path before `V3.finish` and `V3.check_final`.
        crate::drop_in_background(std::mem::take(&mut pool));
        let finish_stats = Mutex::new(OptStats::default());
        par_each_function(&mut run.p, Some(&skip), |g| {
            let mut s = local_stats();
            opt::finish_one(g, &mut s);
            if s.opt_verify_validated != 0 || s.opt_verify_rejected != 0 {
                opt::add_verify_stats(&mut finish_stats.lock().unwrap(), &s);
            }
        });
        opt::add_verify_stats(&mut run.st, &finish_stats.into_inner().unwrap());
        for (i, s) in slots.into_iter().enumerate() {
            let e = match s {
                Slot::Hit(e) => *e,
                Slot::Local(e, stored) => {
                    new_entries.extend(stored);
                    *e
                }
                Slot::Global(stored) => {
                    new_entries.extend(stored);
                    continue;
                }
            };
            run.p.functions[i] = e.f;
            run.fx.vals[i] = e.vals;
            run.fx.exec[i] = e.exec;
            crate::v3_cache::add_stats(&mut run.st, &e.stats);
        }
        t.mark("V3.install");
        finish_flags_par(&mut run, witness);
        t.mark("V3.finish");
        // The verified core's final checks run on every function, cached or not.
        // Fuse `wf::check_function`, `verify_function`, and `soft_rt_ok_one` into a single
        // allocation-free chunked parallel pass with early exit on failure.
        let p = &run.p;
        let r = &run;
        let n = p.functions.len();
        let threads = worker_threads().min(n);
        let funcs_ok = if threads <= 1 || n < 256 {
            (0..n).all(|i| {
                beamc_core::opt::wf::check_function(p, i).is_ok()
                    && beamc_core::ssa::verify_function(&p.functions[i]).is_ok()
                    && opt::soft_rt_ok_one(r, i)
            })
        } else {
            let chunk = work_chunk(n, threads);
            let cursor = AlignedAtomicUsize(AtomicUsize::new(0));
            let ok = AtomicBool::new(true);
            beamc_oracle::parallel::broadcast(threads, &|| loop {
                if !ok.load(Ordering::Relaxed) {
                    break;
                }
                let start = cursor.0.fetch_add(chunk, Ordering::Relaxed);
                if start >= n {
                    break;
                }
                let end = (start + chunk).min(n);
                for i in start..end {
                    if beamc_core::opt::wf::check_function(p, i).is_err()
                        || beamc_core::ssa::verify_function(&p.functions[i]).is_err()
                        || !opt::soft_rt_ok_one(r, i)
                    {
                        ok.store(false, Ordering::Relaxed);
                        return;
                    }
                }
            });
            ok.load(Ordering::Relaxed)
        };
        valid = funcs_ok && beamc_core::opt::wf::check_program_globals(p).is_ok();
        if !valid {
            warn_whole_program_fallback(&format!("final validation: {}", final_failure(&run)));
        }
    }
    // The facts (no longer read) are freed off the critical path (Track 11B: tens of milliseconds
    // at OTP scale).
    let fx = std::mem::replace(
        &mut run.fx,
        Facts {
            vals: Vec::new(),
            rets: Vec::new(),
            exec: Vec::new(),
            accepted: BitSet::new(0),
        },
    );
    crate::drop_in_background(fx);
    let out = opt::opt_result(run, prog, valid);
    if valid && !out.1.fell_back {
        if let Some(c) = cache.as_mut() {
            c.stored += new_entries.len();
            for (k, b) in new_entries {
                c.pack.put(k, b);
            }
        }
    }
    t.mark("V3.check_final");
    out
}

/// `beamc_core::opt::escape::verify_noescape` with every claim checked on all cores against
/// the initial liveness first (`NoescapeRun`; the worklist runs in order in the core and
/// re-checks a claim itself once a claim it reads was dropped). Same result.
pub fn verify_noescape_par(
    p: &SsaProgram,
    claims: &[beamc_core::witness::NoEscapeParam],
) -> Vec<bool> {
    use beamc_core::opt::escape::{call_targets, NoescapeRun};
    let calls = par_map(&p.functions, |i, _| call_targets(p, i));
    let mut run = NoescapeRun::with_calls(p, claims, calls);
    let pre = {
        let r = &run;
        par_map(claims, move |cid, _| r.check(p, claims, cid))
    };
    for c in pre {
        if !run.step(p, claims, Some(c)) {
            break;
        }
    }
    run.finish(p, claims)
}

// ---------------------------------------------------------------------------------------------
// The verified core's facts check on all cores.
// ---------------------------------------------------------------------------------------------

/// `beamc_core::opt::facts::check` with its per-function steps on all cores (Track 11B-2):
/// def sites, executable blocks and the marks of every initially queued function are
/// computed concurrently; the worklist itself runs in order in the core (`CheckRun::step`
/// uses a precomputed result only while the facts it was computed under are unchanged).
/// Same result as `check`.
pub fn facts_check_par(prog: &SsaProgram, w: &[beamc_core::witness::FuncFactsWitness]) -> Facts {
    use beamc_core::opt::facts;
    let calls = par_map(&prog.functions, |i, _| facts::function_calls(prog, i));
    let info = facts::CallInfo::new(prog, calls);
    let mut fx = facts::check_install_with(prog, w, &info);
    let n = prog.functions.len();
    let defs = par_map(&prog.functions, |i, _| facts::check_defs(prog, i));
    let exec = {
        let fx = &fx;
        let defs = &defs;
        par_map(&prog.functions, move |i, _| facts::check_exec(prog, i, &defs[i], fx))
    };
    for (i, e) in exec.into_iter().enumerate() {
        if let Some(e) = e {
            fx.exec[i] = e;
        }
    }
    debug_assert_eq!(defs.len(), n);
    let mut run = facts::CheckRun::new(prog, fx, defs, info);
    let queued: Vec<u32> = run.pending().to_vec();
    let pre = {
        let r = &run;
        par_map(&queued, move |_, &fi| r.marks(prog, fi as usize))
    };
    for m in pre {
        if !run.step(prog, Some(m)) {
            break;
        }
    }
    run.finish(prog)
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
    select_program_par_with_external(low, target, regalloc, &[])
}

/// V2 `verify_selection` gate (`BEAMC_VERIFY_SELECTION`): `off` (the default); `report` (verify,
/// count and report, never fail);
/// `on` (a mismatch in a covered function is a `CompileError`; functions with forms the
/// validator has no rules for yet are counted as uncovered and accepted); `strict` (`on`, and an
/// uncovered function is a `CompileError` too).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum VerifySelectionMode {
    Off,
    Report,
    On,
    /// `On`, and a function the validator does not cover is rejected too (the target mode
    /// once coverage is 100%).
    Strict,
}

pub fn verify_selection_mode() -> VerifySelectionMode {
    static MODE: std::sync::OnceLock<VerifySelectionMode> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("BEAMC_VERIFY_SELECTION").as_deref() {
        Ok("on") | Ok("1") => VerifySelectionMode::On,
        Ok("strict") => VerifySelectionMode::Strict,
        Ok("off") | Ok("0") => VerifySelectionMode::Off,
        Ok("report") => VerifySelectionMode::Report,
        // Default `off`: the validator still has known false rejects; it runs in our own gates
        // (`report`/`on`). Changing the default is a separate, announced change.
        Ok("") | Err(_) => VerifySelectionMode::Off,
        // A value we do not know (a typo of `strict`, `ON`, `true`…) never weakens checking.
        Ok(other) => {
            eprintln!("beamc: unknown BEAMC_VERIFY_SELECTION={other:?}; using `strict`");
            VerifySelectionMode::Strict
        }
    })
}

/// A `verify_selection` failure is a `CompileError` (`on` / `strict`).
fn verify_selection_fail_closed() -> bool {
    matches!(
        verify_selection_mode(),
        VerifySelectionMode::On | VerifySelectionMode::Strict
    )
}

/// Some fail-closed validator is on, so no cached artifact may be reused: everything is
/// produced (and validated) in this build. The single predicate every cache read consults
/// (to be replaced by B2's structural cache-key / credential scheme).
pub fn fresh_build_required() -> bool {
    verify_encoded_enabled()
        || verify_selection_fail_closed()
        || linear_check_fail_closed()
        || certified_build()
}

/// Single-pass fragment checker gate (`BEAMC_LINEAR_CHECK`, `mach_verify::linear`), checking
/// the final selected Mach of every function: `off` (the default); `report` (check, count,
/// never fail); `on` (a `Mismatch` is a `CompileError`; functions outside the fragment are
/// counted and accepted); `strict` (`on`, and a function outside the fragment is rejected
/// too: the certified build).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LinearCheckMode {
    Off,
    Report,
    On,
    Strict,
}

pub fn linear_check_mode() -> LinearCheckMode {
    static MODE: std::sync::OnceLock<LinearCheckMode> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("BEAMC_LINEAR_CHECK").as_deref() {
        Ok("on") | Ok("1") => LinearCheckMode::On,
        Ok("strict") => LinearCheckMode::Strict,
        Ok("report") => LinearCheckMode::Report,
        Ok("off") | Ok("0") | Ok("") | Err(_) => LinearCheckMode::Off,
        // A value we do not know never weakens checking.
        Ok(other) => {
            eprintln!("beamc: unknown BEAMC_LINEAR_CHECK={other:?}; using `strict`");
            LinearCheckMode::Strict
        }
    })
}

fn linear_check_fail_closed() -> bool {
    matches!(linear_check_mode(), LinearCheckMode::On | LinearCheckMode::Strict)
}

/// Counters of the linear checker: accepted, uncovered, mismatch.
pub static LINEAR_CHECK_STATS: [std::sync::atomic::AtomicU64; 3] = [
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
];

/// Run the linear checker on one selected function (no-op when the gate is off). `selected`
/// is the function exactly as it is encoded (selection, regalloc, peephole and layout all
/// run inside `select_function_with_match_ctx`).
pub fn linear_check_selected(
    low: &beamc_core::lower_rt::LowProgram,
    i: usize,
    target: beamc_core::Target,
    selected: Result<beamc_core::mach::PhysMachFunction, CompileError>,
    match_ctx: u64,
) -> Result<beamc_core::mach::PhysMachFunction, CompileError> {
    linear_check_labelled(low, i, target, selected, match_ctx, false).0
}

/// [`linear_check_selected`], also returning the gate report verdict (`None`: not run). With
/// `for_report` the checker runs even when its gate is off (it then only labels the function:
/// no counters, no errors, no messages).
fn linear_check_labelled(
    low: &beamc_core::lower_rt::LowProgram,
    i: usize,
    target: beamc_core::Target,
    selected: Result<beamc_core::mach::PhysMachFunction, CompileError>,
    match_ctx: u64,
    for_report: bool,
) -> (
    Result<beamc_core::mach::PhysMachFunction, CompileError>,
    Option<String>,
) {
    use beamc_core::mach_verify::linear::{linear_check, LinearVerdict};
    use std::sync::atomic::Ordering::Relaxed;
    let mode = linear_check_mode();
    let f = match selected {
        Ok(f) => f,
        Err(e) => return (Err(e), None),
    };
    if mode == LinearCheckMode::Off && !for_report {
        return (Ok(f), None);
    }
    let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        linear_check(low, i, target, &f, match_ctx)
    }))
    .unwrap_or(LinearVerdict::Mismatch {
        why: "linear checker panicked",
        pc: 0,
        block: 0,
        instr: 0,
    });
    let label = match &verdict {
        LinearVerdict::Accepted(_) => "accepted".to_string(),
        LinearVerdict::Uncovered(why) => format!("uncovered:{why}"),
        LinearVerdict::Mismatch { why, .. } => format!("mismatch:{why}"),
    };
    if mode == LinearCheckMode::Off {
        return (Ok(f), Some(label));
    }
    match verdict {
        LinearVerdict::Accepted(_) => {
            LINEAR_CHECK_STATS[0].fetch_add(1, Relaxed);
        }
        LinearVerdict::Uncovered(why) => {
            LINEAR_CHECK_STATS[1].fetch_add(1, Relaxed);
            if mode == LinearCheckMode::Strict {
                let e = CompileError::new(
                    "linear_check",
                    format!("function {} outside the linear-check fragment ({why})", i),
                );
                return (Err(e), Some(label));
            }
        }
        LinearVerdict::Mismatch {
            why,
            pc,
            block,
            instr,
        } => {
            LINEAR_CHECK_STATS[2].fetch_add(1, Relaxed);
            let m = format!(
                "linear_check: {why} (function {i} block {block} instr {instr} op {pc})"
            );
            if mode == LinearCheckMode::On || mode == LinearCheckMode::Strict {
                return (Err(CompileError::new("linear_check", m)), Some(label));
            }
            eprintln!("beamc: {m}");
        }
    }
    (Ok(f), Some(label))
}

/// Counters of the selection validator (report mode).
pub static VERIFY_SELECTION_STATS: [std::sync::atomic::AtomicU64; 3] = [
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
];

/// Run the selection validator on one selected function (no-op when the gate is off).
pub fn verify_selected_function(
    low: &beamc_core::lower_rt::LowProgram,
    i: usize,
    target: beamc_core::Target,
    selected: Result<beamc_core::mach::PhysMachFunction, CompileError>,
    nothrow: &[bool],
    match_ctx: u64,
) -> Result<beamc_core::mach::PhysMachFunction, CompileError> {
    verify_selected_labelled(low, i, target, selected, nothrow, match_ctx).0
}

/// [`verify_selected_function`], also returning the gate report verdict (`None`: not run).
fn verify_selected_labelled(
    low: &beamc_core::lower_rt::LowProgram,
    i: usize,
    target: beamc_core::Target,
    selected: Result<beamc_core::mach::PhysMachFunction, CompileError>,
    nothrow: &[bool],
    match_ctx: u64,
) -> (
    Result<beamc_core::mach::PhysMachFunction, CompileError>,
    Option<String>,
) {
    let mode = verify_selection_mode();
    let f = match selected {
        Ok(f) => f,
        Err(e) => return (Err(e), None),
    };
    if mode == VerifySelectionMode::Off {
        return (Ok(f), None);
    }
    use std::sync::atomic::Ordering::Relaxed;
    // The validator runs by default: a bug in it must not abort a `report` build.
    let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        beamc_core::mach_verify::verify_selection_fn(low, i, target, &f, nothrow, match_ctx)
    }))
    .unwrap_or_else(|_| {
        Err(CompileError::new(
            "verify_selection",
            "verify_selection: validator panicked".to_string(),
        ))
    });
    match verdict {
        Ok(v) if v.covered => {
            VERIFY_SELECTION_STATS[0].fetch_add(1, Relaxed);
            (Ok(f), Some("accepted".to_string()))
        }
        Ok(v) => {
            VERIFY_SELECTION_STATS[1].fetch_add(1, Relaxed);
            let form = beamc_core::mach_verify::form_name(v.form);
            let label = format!("uncovered:{form}");
            if mode == VerifySelectionMode::Strict {
                let mut m = String::from("function not covered by the selection validator (form ");
                m.push_str(form);
                m.push(')');
                return (Err(CompileError::new("verify_selection", m)), Some(label));
            }
            (Ok(f), Some(label))
        }
        Err(e) => {
            VERIFY_SELECTION_STATS[2].fetch_add(1, Relaxed);
            let why = e.message.strip_prefix("verify_selection: ").unwrap_or(&e.message);
            let label = format!("mismatch:{why}");
            if mode == VerifySelectionMode::On || mode == VerifySelectionMode::Strict {
                return (Err(e), Some(label));
            }
            eprintln!("beamc: {}", e.message);
            (Ok(f), Some(label))
        }
    }
}

/// The selection gates of one function, in order: `verify_selection`, then the linear checker
/// (each a no-op when its gate is off), recording the function in the gate report when one is
/// requested (`BEAMC_GATE_REPORT`). Every selected function passes here.
pub fn gate_selected_function(
    low: &beamc_core::lower_rt::LowProgram,
    i: usize,
    target: beamc_core::Target,
    selected: Result<beamc_core::mach::PhysMachFunction, CompileError>,
    nothrow: &[bool],
    match_ctx: u64,
) -> Result<beamc_core::mach::PhysMachFunction, CompileError> {
    let report = gate_report_enabled();
    let selected_ok = selected.is_ok();
    let (f, sel) = verify_selected_labelled(low, i, target, selected, nothrow, match_ctx);
    let (f, lin) = linear_check_labelled(low, i, target, f, match_ctx, report);
    if report && selected_ok {
        gate_report_function(low, i, target, lin.as_deref(), sel.as_deref());
    }
    f
}

// ---------------------------------------------------------------------------------------------
// Per-function gate report (`BEAMC_GATE_REPORT=<path>`).
// ---------------------------------------------------------------------------------------------

/// Header of the gate report: one row per selected function and target.
///
/// * `module`, `function` (`mod:fun/arity`), `target` (the selection target: `x86_64-linux`,
///   `aarch64-linux`, `aarch64-macos`; OpenBSD builds share the Linux one);
/// * `linear`: `accepted`, `uncovered:<reason>` or `mismatch:<reason>` (the linear checker runs
///   for the report even when `BEAMC_LINEAR_CHECK` is off; it is cheap and never fails the build
///   then); `-` when it did not run (the selection or an earlier fail-closed gate failed);
/// * `verify_selection`: likewise, `-` when `BEAMC_VERIFY_SELECTION` is off;
/// * `module_info`: `1` for `module_info/0` and `module_info/1`, else `0`;
/// * `index`: the function's index in the compiled program. Names are not unique: the optimizer's
///   clones (dual-ABI entries, specializations) keep their origin's `mod:fun/arity`, so rows of
///   one build are told apart by `(function, index)`.
///
/// A function whose code came from the backend cache is not selected nor checked in this build:
/// its row says `cached` in both verdict columns. A whole object served from the cache (program,
/// pre-tree-shake or executable object hit) selects nothing: one row with module and function `*`
/// and `cached:<program|pre-treeshake|exe-object>` verdicts stands for all of it (`module_info`
/// and `index` `-`; `target` `-` for Wasm). Rows are appended as functions finish (in no
/// particular order).
///
/// One path per process: the file is created (truncated) when the build starts, so two processes
/// given the same path overwrite each other's rows; give each process its own path (e.g. one per
/// module) and concatenate. An I/O error (create or write) fails the build (`beamc` exits
/// non-zero after reporting it once). `--certified` builds do not select through this pipeline
/// and refuse `BEAMC_GATE_REPORT`.
pub const GATE_REPORT_HEADER: &str =
    "module\tfunction\ttarget\tlinear\tverify_selection\tmodule_info\tindex";

/// The report file: `None` when no report is requested; `Some(None)` when it was requested but
/// could not be created (the failure is recorded, see [`gate_report_failed`]). Opened once per
/// process: created (truncating an old report) with its header written, by [`gate_report_init`]
/// at the start of a build, or by the first row a library caller writes.
fn gate_report_file() -> Option<&'static Mutex<Option<std::fs::File>>> {
    static FILE: std::sync::OnceLock<Option<Mutex<Option<std::fs::File>>>> =
        std::sync::OnceLock::new();
    FILE.get_or_init(|| {
        use std::io::Write as _;
        let path = std::env::var_os("BEAMC_GATE_REPORT").filter(|v| !v.is_empty())?;
        let opened = std::fs::File::create(&path)
            .and_then(|mut f| writeln!(f, "{GATE_REPORT_HEADER}").map(|()| f));
        match opened {
            Ok(f) => Some(Mutex::new(Some(f))),
            Err(e) => {
                gate_report_error(&format!(
                    "cannot create {}: {e}",
                    std::path::Path::new(&path).display()
                ));
                Some(Mutex::new(None))
            }
        }
    })
    .as_ref()
}

static GATE_REPORT_FAILED: AtomicBool = AtomicBool::new(false);

/// Record a report I/O failure; the first one is printed, later ones only keep the flag set.
fn gate_report_error(msg: &str) {
    if !GATE_REPORT_FAILED.swap(true, Ordering::SeqCst) {
        eprintln!("beamc: BEAMC_GATE_REPORT: {msg}; the report is incomplete");
    }
}

/// Some write to the gate report failed in this process (the build must not succeed).
pub fn gate_report_failed() -> bool {
    GATE_REPORT_FAILED.load(Ordering::SeqCst)
}

/// `BEAMC_GATE_REPORT` is set to a non-empty path (does not open it).
pub fn gate_report_requested() -> bool {
    std::env::var_os("BEAMC_GATE_REPORT").is_some_and(|v| !v.is_empty())
}

/// Start of a build: when a report is requested, create it now (truncating a report left by an
/// earlier build, so a build that fails before selecting anything leaves a header-only file,
/// never a stale one) and write its header. `Ok(true)`: a report is being written.
pub fn gate_report_init() -> Result<bool, String> {
    let on = gate_report_file().is_some();
    if gate_report_failed() {
        return Err("BEAMC_GATE_REPORT: the report file could not be created".into());
    }
    Ok(on)
}

/// `BEAMC_GATE_REPORT` is set (and not empty).
pub fn gate_report_enabled() -> bool {
    gate_report_file().is_some()
}

/// Name of a selection target in the gate report.
pub fn gate_report_target(target: beamc_core::Target) -> &'static str {
    match target {
        beamc_core::Target::LinuxX86_64 => "x86_64-linux",
        beamc_core::Target::LinuxAArch64 => "aarch64-linux",
        beamc_core::Target::MacOSAArch64 => "aarch64-macos",
    }
}

/// One report field: tabs, newlines and backslashes escaped (atoms may contain them).
fn gate_report_field(out: &mut String, s: &str) {
    for c in s.chars() {
        match c {
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\\' => out.push_str("\\\\"),
            c => out.push(c),
        }
    }
}

/// One report row (fields escaped), `line` without the newline.
pub fn gate_report_line(fields: &[&str]) -> String {
    let mut line = String::new();
    for (k, f) in fields.iter().enumerate() {
        if k > 0 {
            line.push('\t');
        }
        gate_report_field(&mut line, f);
    }
    line
}

fn gate_report_write(line: &str) {
    use std::io::Write as _;
    let Some(file) = gate_report_file() else {
        return;
    };
    let mut guard = file.lock().unwrap_or_else(|e| e.into_inner());
    // `None`: creation failed, already recorded.
    if let Some(f) = guard.as_mut() {
        if let Err(e) = writeln!(f, "{line}") {
            gate_report_error(&format!("write failed: {e}"));
        }
    }
}

/// Record one selected function (`linear` / `verify_selection` verdicts, `None`: not run).
fn gate_report_function(
    low: &beamc_core::lower_rt::LowProgram,
    i: usize,
    target: beamc_core::Target,
    linear: Option<&str>,
    verify_selection: Option<&str>,
) {
    let f = &low.functions[i].ssa;
    let atom = |a: u32| low.atom_table.get(a as usize).map_or("?", |s| s.as_str());
    let module = atom(f.mod_atom);
    let fun = atom(f.fun_atom);
    let name = format!("{module}:{fun}/{}", f.arity);
    let module_info = if fun == "module_info" && f.arity <= 1 { "1" } else { "0" };
    gate_report_write(&gate_report_line(&[
        module,
        &name,
        gate_report_target(target),
        linear.unwrap_or("-"),
        verify_selection.unwrap_or("-"),
        module_info,
        &i.to_string(),
    ]));
}

/// Record a function whose selected code came from the backend cache (not checked here).
pub fn gate_report_cached_function(
    low: &beamc_core::lower_rt::LowProgram,
    i: usize,
    target: beamc_core::Target,
) {
    if gate_report_enabled() {
        gate_report_function(low, i, target, Some("cached"), Some("cached"));
    }
}

/// Record a whole object served from the cache (`what`: which cache), nothing selected.
pub fn gate_report_cached_object(target: Option<beamc_core::Target>, what: &str) {
    if gate_report_enabled() {
        let t = target.map_or("-", gate_report_target);
        let v = format!("cached:{what}");
        gate_report_write(&gate_report_line(&["*", "*", t, &v, &v, "-", "-"]));
    }
}

pub fn select_program_par_with_external(
    low: &beamc_core::lower_rt::LowProgram,
    target: beamc_core::Target,
    regalloc: &[beamc_core::witness::FuncRegAllocWitness],
    extra_external: &[beamc_core::ssa::FuncId],
) -> Result<beamc_core::mach::PhysMachProgram, CompileError> {
    let nothrow = beamc_core::mach::compute_nothrow(low);
    let compact_cold = beamc_core::mach::compute_compact_cold(low);
    let match_ctx_params = beamc_core::mach::compute_match_ctx_params_with_external(low, extra_external);
    let idx: Vec<usize> = (0..low.functions.len()).collect();
    let selected = par_map(&idx, |_, &i| {
        let f = beamc_core::mach::select_function_with_match_ctx(
            low,
            i,
            target,
            regalloc,
            &nothrow,
            compact_cold[i],
            match_ctx_params[i],
        );
        gate_selected_function(low, i, target, f, &nothrow, match_ctx_params[i])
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
    encode_program_par_with_options(prog, target, Default::default())
}

pub(crate) fn encode_program_par_with_options(
    prog: &beamc_core::mach::PhysMachProgram,
    target: beamc_core::Target,
    options: beamc_core::encode::AssemblyOptions<'_>,
) -> Result<beamc_core::encode::CompiledProgram, CompileError> {
    use beamc_core::encode::{encode_context, encode_function_code};
    let ctx = encode_context(prog)?;
    let idx: Vec<usize> = (0..prog.functions.len()).collect();
    let coded = par_map(&idx, |_, &i| encode_function_code(prog, &ctx, i, target));
    let mut codes = Vec::with_capacity(coded.len());
    for c in coded {
        codes.push(c?);
    }
    assemble_verified(prog, ctx, target, codes, options, &mut Timings::default())
}

/// Number of outputs `verify_encoded` validated in this process (tests check that the switch
/// really ran the validator).
static VERIFIED_OUTPUTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How many outputs `verify_encoded` validated in this process so far.
pub fn verified_outputs() -> u64 {
    VERIFIED_OUTPUTS.load(std::sync::atomic::Ordering::Relaxed)
}

static CERTIFIED_BUILD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Certified build (`--certified`, DRIVER-PIPELINE ruling 2026-12-10): the program is compiled
/// by core `compile_program_certified` (the function the top theorems are stated over) instead of
/// this parallel pipeline; see `compile_certified` in `lib.rs`. Core's stages will read the
/// build mode it fixes (`CERTIFIED | OPT_VERIFY`) once the certified optimizer bypass lands; no
/// stage reads it yet.
pub fn set_certified_build(on: bool) {
    CERTIFIED_BUILD.store(on, std::sync::atomic::Ordering::Relaxed);
}

pub fn certified_build() -> bool {
    CERTIFIED_BUILD.load(std::sync::atomic::Ordering::Relaxed)
}

/// A certified build uses no build cache: every cached artifact (IRC witnesses, whole-program
/// and pre-tree-shake objects, link cache, `v3_cache`, `backend_cache`, Wasm modules) lives in
/// one `cas::Cas`, so a certified build with a cache is an error, never a silent cache bypass.
pub fn certified_cache_check(has_cache: bool) -> Result<(), crate::CompileError> {
    if has_cache && certified_build() {
        return Err(crate::CompileError::new(
            "certified",
            "--certified builds use no build cache; drop --cache-dir".into(),
        ));
    }
    Ok(())
}

/// `verify_encoded` switch: 0 = from `BEAMC_VERIFY_ENCODED` (default off), 1 = on, 2 = off.
static STRICT_OPT_VERIFY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// 0: unset (`BEAMC_OPT_VERIFY=1` turns it on), 1: on, 2: off.
static OPT_VERIFY: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// Run the Route B translation-validated optimizer steps (`--opt-verify`; default off until
/// the validators' combined cold-build cost fits the budget).
pub fn set_opt_verify(on: bool) {
    OPT_VERIFY.store(if on { 1 } else { 2 }, std::sync::atomic::Ordering::Relaxed);
}

pub fn opt_verify_enabled() -> bool {
    match OPT_VERIFY.load(std::sync::atomic::Ordering::Relaxed) {
        1 => true,
        2 => false,
        _ => {
            static ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            *ENV.get_or_init(|| std::env::var("BEAMC_OPT_VERIFY").is_ok_and(|v| v == "1"))
        }
    }
}

/// Per-worker statistics carrying the `opt_verify_on` configuration.
pub(crate) fn local_stats() -> OptStats {
    OptStats { opt_verify_on: opt_verify_enabled(), ..OptStats::default() }
}

/// Make a Route B rejection (`opt_verify`: a changed pass output that did not validate, so the
/// input function was kept) a compile error instead of a warning (`--strict-opt-verify`).
pub fn set_strict_opt_verify(on: bool) {
    STRICT_OPT_VERIFY.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Report Route B rejections: one loud line on stderr (the count and the least rejected
/// function, pass and reason), and an error under `--strict-opt-verify`. A rejection never
/// changes the output's correctness (the pass's input was kept), only its optimization.
pub fn opt_verify_report(st: &OptStats) -> Result<(), CompileError> {
    if st.opt_verify_rejected == 0 {
        return Ok(());
    }
    let pass = match st.opt_verify_reject_pass {
        beamc_core::opt_verify::PASS_SCHEDULE => "schedule",
        beamc_core::opt_verify::PASS_REMAT => "remat",
        _ => "?",
    };
    let msg = format!(
        "opt_verify rejected {} changed pass output(s), input kept; first: function #{}, pass {}, reason {}",
        st.opt_verify_rejected, st.opt_verify_reject_fn, pass, st.opt_verify_reject_code
    );
    if STRICT_OPT_VERIFY.load(std::sync::atomic::Ordering::Relaxed) {
        return Err(CompileError::new("opt_verify", msg));
    }
    eprintln!("beamc: warning: {msg}");
    Ok(())
}

static VERIFY_ENCODED: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// Force `verify_encoded` on or off for this process (overrides `BEAMC_VERIFY_ENCODED`).
/// Turning it off leaves the output outside the end-to-end guarantee; the bytes are the same
/// either way (the validator only reads the output).
pub fn set_verify_encoded(on: bool) {
    VERIFY_ENCODED.store(if on { 1 } else { 2 }, std::sync::atomic::Ordering::Relaxed);
}

/// Whether `verify_encoded` runs: off by default (its cost is above the budget for a default
/// build, see README); on with `BEAMC_VERIFY_ENCODED=1`, `--verify-encoded` or
/// `set_verify_encoded(true)`.
pub fn verify_encoded_enabled() -> bool {
    match VERIFY_ENCODED.load(std::sync::atomic::Ordering::Relaxed) {
        1 => true,
        2 => false,
        _ => std::env::var("BEAMC_VERIFY_ENCODED").is_ok_and(|v| v == "1"),
    }
}

/// Assemble and validate the output with `verify_encoded` (V1b): the per-function
/// re-emission runs on all cores, the cross-function checks once. Code taken from the backend
/// cache carries no witness yet (V1.7b): such an output is not validated, which is reported.
pub(crate) fn assemble_verified(
    prog: &beamc_core::mach::PhysMachProgram,
    ctx: beamc_core::encode::EncodeCtx,
    target: beamc_core::Target,
    codes: Vec<beamc_core::encode::FuncCode>,
    options: beamc_core::encode::AssemblyOptions<'_>,
    t: &mut Timings,
) -> Result<beamc_core::encode::CompiledProgram, CompileError> {
    use beamc_core::encode::verify::{finish_walk, prepare_function, walk_chunk};
    let n = codes.len();
    let unverified = beamc_core::encode::unverified_functions(&codes);
    let (out, witness) =
        beamc_core::encode::assemble_program_with_options_witness(prog, ctx, target, codes, options)?;
    t.mark("V6.assemble");
    if !verify_encoded_enabled() {
        // Default build: outside the encoding guarantee (README, "Post-encoding validation").
        crate::drop_in_background(witness);
        return Ok(out);
    }
    if unverified != 0 {
        // Unreachable when the caches are bypassed as they must be with the switch on; never
        // hand back an unvalidated output the user asked to validate.
        return Err(CompileError {
            stage: "verify",
            message: format!("{unverified} of {n} functions carry no encoding witness (code cache); refusing an unvalidated output"),
        });
    }
    let idx: Vec<usize> = (0..n).collect();
    let prepared = par_map(&idx, |_, &i| prepare_function(prog, &witness, target, i));
    let mut pre = Vec::with_capacity(n);
    for p in prepared {
        pre.push(p?);
    }
    t.mark("V6.verify.reemit");
    // Walk disjoint function ranges on all cores, then the cross-function checks once.
    let parts = std::thread::available_parallelism().map_or(1, |p| p.get()).clamp(1, 4);
    let step = n.div_ceil(parts).max(1);
    let ranges: Vec<(usize, usize)> = (0..n).step_by(step).map(|lo| (lo, (lo + step).min(n))).collect();
    let walked = par_map(&ranges, |_, &(lo, hi)| walk_chunk(prog, &out, &witness, &pre, lo, hi));
    let mut chunks = Vec::with_capacity(walked.len());
    for c in walked {
        chunks.push(c?);
    }
    t.mark("V6.verify.walk");
    let checked = finish_walk(prog, &out, &witness, chunks);
    crate::drop_in_background((pre, witness));
    checked?;
    VERIFIED_OUTPUTS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    t.mark("V6.verify.finish");
    Ok(out)
}
