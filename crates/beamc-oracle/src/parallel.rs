//! Parallel register allocation across functions: IRC is per-function (no inter-procedural
//! state), so workers trivially split the function list. Results are gathered in input
//! order, so the output is byte-identical to the serial path (deterministic witness).

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use beamc_core::ssa::SsaProgram;
use beamc_core::witness::FuncRegAllocWitness;
use beamc_core::Target;

use crate::regalloc;

/// Workers chosen for this program: at most one per core, but never more than the number
/// of functions (tiny programs waste nothing on thread setup).
fn worker_count(n_funcs: usize) -> usize {
    if n_funcs <= 1 {
        return 1;
    }
    let cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    // IRC's working set is small; one worker per core is safe on 13 GB hosts.
    cores.min(n_funcs).max(1)
}

/// Worker threads for the planner's per-function analyses (`BEAMC_THREADS` overrides, as
/// in the driver; default: all cores).
pub fn threads() -> usize {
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

/// `(0..n).map(f)` on all cores, results in index order (Track 9B: the planner's
/// per-function analyses stay deterministic whatever the thread count). Work is handed out
/// in small chunks so a few giant functions do not serialize the tail.
pub fn par_map_n<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    const CHUNK: usize = 8;
    let threads = threads().min(n.div_ceil(CHUNK));
    if threads <= 1 {
        return (0..n).map(f).collect();
    }
    let cursor = AtomicUsize::new(0);
    let parts: Mutex<Vec<(usize, Vec<R>)>> = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let lo = cursor.fetch_add(CHUNK, Ordering::Relaxed);
                    if lo >= n {
                        break;
                    }
                    let hi = (lo + CHUNK).min(n);
                    local.push((lo, (lo..hi).map(&f).collect::<Vec<R>>()));
                }
                parts.lock().unwrap().extend(local);
            });
        }
    });
    let mut parts = parts.into_inner().unwrap();
    parts.sort_unstable_by_key(|(lo, _)| *lo);
    parts.into_iter().flat_map(|(_, v)| v).collect()
}

/// IRC-allocate every function of `prog` for `target`, in parallel. The returned vector
/// has the same length and order as `prog.functions`; callers that already keyed their
/// pipeline off that order (`beamc-core::mach::select_and_validate`) need no change.
pub fn allocate_all(prog: &SsaProgram, target: Target) -> Vec<FuncRegAllocWitness> {
    let n = prog.functions.len();
    if n == 0 {
        return Vec::new();
    }
    let threads = worker_count(n);
    if threads == 1 {
        return prog
            .functions
            .iter()
            .map(|f| regalloc::allocate_function(f, target).0)
            .collect();
    }
    let slots: Vec<Mutex<Option<FuncRegAllocWitness>>> =
        (0..n).map(|_| Mutex::new(None)).collect();
    let cursor = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let i = cursor.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                let f = &prog.functions[i];
                let (w, _) = regalloc::allocate_function(f, target);
                *slots[i].lock().unwrap() = Some(w);
            });
        }
    });
    slots
        .into_iter()
        .map(|m| m.into_inner().unwrap().expect("every worker filled its slot"))
        .collect()
}
