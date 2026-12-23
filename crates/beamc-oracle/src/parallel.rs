//! Parallel register allocation across functions: IRC is per-function (no inter-procedural
//! state), so workers trivially split the function list. Results are gathered in input
//! order, so the output is byte-identical to the serial path (deterministic witness).

use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

use beamc_core::ssa::SsaProgram;
use beamc_core::witness::FuncRegAllocWitness;
use beamc_core::Target;

use crate::regalloc;

thread_local! {
    static SERIAL_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Whether the current thread has disabled pool fan-out via [`with_serial`].
pub fn is_serial() -> bool {
    SERIAL_DEPTH.with(|d| d.get()) > 0
}

/// Run `f` with this thread's parallel fan-out disabled so callers that already parallelize
/// across modules or targets do not oversubscribe the shared pool or spawn scoped fallback
/// threads. Restores the previous depth even if `f` panics.
pub fn with_serial<R>(f: impl FnOnce() -> R) -> R {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            SERIAL_DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
    SERIAL_DEPTH.with(|d| d.set(d.get() + 1));
    let _reset = Reset;
    f()
}

/// Workers chosen for this program: at most one per core, but never more than the number
/// of functions (tiny programs waste nothing on thread setup).
fn worker_count(n_funcs: usize) -> usize {
    if n_funcs <= 1 || is_serial() {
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
    if is_serial() {
        return 1;
    }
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

// ---------------------------------------------------------------------------------------------
// Persistent worker pool (Track 11B-2).
// ---------------------------------------------------------------------------------------------

/// A pool of worker threads kept for the whole process. Every parallel section of a build
/// (dozens of them) used to spawn and join a fresh thread per core: at OTP scale that was
/// ~650 thread creations per build, and each exiting thread's stack release
/// (`madvise`/`munmap`) interrupted every other core of the process for a TLB shootdown,
/// 15% of all CPU time on a warm rebuild.
struct Pool {
    /// Held by the caller of the running broadcast (one broadcast at a time; a concurrent
    /// or nested caller uses scoped threads instead).
    busy: Mutex<()>,
    state: Mutex<PoolState>,
    start: Condvar,
    done: Condvar,
    workers: usize,
}

struct PoolState {
    epoch: u64,
    /// The current job, until its caller has finished its own run of it.
    job: Option<JobPtr>,
    /// Workers `0..want` may run the current job.
    want: usize,
    /// Workers that picked up the current job and have not finished it.
    running: usize,
    panicked: bool,
}

/// A borrowed job with its lifetime erased: `broadcast` does not return before every worker
/// that picked it up has finished running it.
#[derive(Clone, Copy)]
struct JobPtr(*const (dyn Fn() + Sync));
// SAFETY: the pointee is `Sync` and outlives every use (see `broadcast`).
unsafe impl Send for JobPtr {}
unsafe impl Sync for JobPtr {}

static POOL: OnceLock<&'static Pool> = OnceLock::new();

fn pool() -> &'static Pool {
    POOL.get_or_init(|| {
        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        let workers = threads().max(cores).saturating_sub(1);
        let pool: &'static Pool = Box::leak(Box::new(Pool {
            busy: Mutex::new(()),
            state: Mutex::new(PoolState {
                epoch: 0,
                job: None,
                want: 0,
                running: 0,
                panicked: false,
            }),
            start: Condvar::new(),
            done: Condvar::new(),
            workers,
        }));
        for id in 0..workers {
            let _ = std::thread::Builder::new()
                .name("beamc-worker".into())
                .spawn(move || worker_loop(pool, id));
        }
        pool
    })
}

fn worker_loop(pool: &'static Pool, id: usize) {
    let mut seen = 0u64;
    loop {
        let job = {
            let mut st = pool.state.lock().unwrap();
            while st.epoch == seen {
                st = pool.start.wait(st).unwrap();
            }
            seen = st.epoch;
            let job = if id < st.want { st.job } else { None };
            if job.is_some() {
                st.running += 1;
            }
            job
        };
        if let Some(j) = job {
            // SAFETY: `broadcast` keeps the job alive until `running` drops to zero.
            let r = catch_unwind(AssertUnwindSafe(|| unsafe { (*j.0)() }));
            let mut st = pool.state.lock().unwrap();
            if r.is_err() {
                st.panicked = true;
            }
            st.running -= 1;
            if st.running == 0 {
                pool.done.notify_all();
            }
        }
    }
}

/// Run `job` on the caller and on up to `threads - 1` pooled workers, and wait for every
/// run to finish. A panic in any of them is re-raised here.
///
/// `job` must drain shared work (take items until none are left): a worker that has not
/// picked it up by the time the caller's own run returns (the work is gone) never starts
/// it, so the caller waits only for the workers already running. On a busy host a woken
/// worker can take milliseconds to be scheduled; small sections no longer wait for it.
pub fn broadcast(threads: usize, job: &(dyn Fn() + Sync)) {
    if threads <= 1 {
        job();
        return;
    }
    let pool = pool();
    let guard = match pool.busy.try_lock() {
        Ok(g) if pool.workers > 0 => g,
        _ => {
            // Busy (another section is running, or this is nested in one): scoped threads.
            std::thread::scope(|s| {
                for _ in 1..threads {
                    s.spawn(job);
                }
                job();
            });
            return;
        }
    };
    let want = (threads - 1).min(pool.workers);
    {
        let mut st = pool.state.lock().unwrap();
        // SAFETY: erases the borrow's lifetime; the wait below outlives every use.
        let ptr: *const (dyn Fn() + Sync + '_) = job;
        st.job = Some(JobPtr(unsafe { std::mem::transmute::<*const (dyn Fn() + Sync + '_), *const (dyn Fn() + Sync + 'static)>(ptr) }));
        st.want = want;
        st.running = 0;
        st.panicked = false;
        st.epoch += 1;
        pool.start.notify_all();
    }
    let mine = catch_unwind(AssertUnwindSafe(job));
    let panicked = {
        let mut st = pool.state.lock().unwrap();
        // The caller's run returned, so the work is drained: workers yet to pick the job up
        // skip it.
        st.job = None;
        while st.running > 0 {
            st = pool.done.wait(st).unwrap();
        }
        st.panicked
    };
    drop(guard);
    if let Err(e) = mine {
        resume_unwind(e);
    }
    if panicked {
        panic!("a beamc worker thread panicked");
    }
}

/// `(0..n).map(f)` on all cores, results in index order (Track 9B: the planner's
/// per-function analyses stay deterministic whatever the thread count). Work is handed out
/// in small chunks so a few giant functions do not serialize the tail.
pub fn par_map_n<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    if n == 0 {
        return Vec::new();
    }
    let threads = threads().min(n);
    if threads <= 1 {
        return (0..n).map(f).collect();
    }
    let chunk = (n / (threads * 16)).clamp(8, 64);
    let threads = threads.min(n.div_ceil(chunk));
    if threads <= 1 {
        return (0..n).map(f).collect();
    }
    let cursor = AtomicUsize::new(0);
    let parts: Mutex<Vec<(usize, Vec<R>)>> = Mutex::new(Vec::with_capacity(n.div_ceil(chunk)));
    broadcast(threads, &|| {
        let mut local = Vec::new();
        loop {
            let lo = cursor.fetch_add(chunk, Ordering::Relaxed);
            if lo >= n {
                break;
            }
            let hi = (lo + chunk).min(n);
            local.push((lo, (lo..hi).map(&f).collect::<Vec<R>>()));
        }
        parts.lock().unwrap().extend(local);
    });
    let mut parts = parts.into_inner().unwrap();
    parts.sort_unstable_by_key(|(lo, _)| *lo);
    let mut out = Vec::with_capacity(n);
    for (_, v) in parts {
        out.extend(v);
    }
    out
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
    broadcast(threads, &|| loop {
        let i = cursor.fetch_add(1, Ordering::Relaxed);
        if i >= n {
            break;
        }
        let f = &prog.functions[i];
        let (w, _) = regalloc::allocate_function(f, target);
        *slots[i].lock().unwrap() = Some(w);
    });
    slots
        .into_iter()
        .map(|m| m.into_inner().unwrap().expect("every worker filled its slot"))
        .collect()
}

#[cfg(test)]
mod pool_tests {
    use super::*;

    #[test]
    fn broadcast_runs_every_share_nested_and_concurrently() {
        // Results in index order, also when nested in a pooled job and when two sections
        // run at once (the second uses scoped threads).
        let outer = par_map_n(64, |i| par_map_n(100, move |j| i * 1000 + j).iter().sum::<usize>());
        for (i, s) in outer.iter().enumerate() {
            assert_eq!(*s, (0..100).map(|j| i * 1000 + j).sum::<usize>());
        }
        let h = std::thread::spawn(|| par_map_n(5000, |i| i * 2));
        let mine = par_map_n(5000, |i| i * 3);
        let theirs = h.join().unwrap();
        assert!(mine.iter().enumerate().all(|(i, x)| *x == i * 3));
        assert!(theirs.iter().enumerate().all(|(i, x)| *x == i * 2));
    }

    #[test]
    fn broadcast_runs_the_caller_and_at_most_the_requested_workers() {
        for _ in 0..200 {
            let runs = AtomicUsize::new(0);
            let cursor = AtomicUsize::new(0);
            let done = AtomicUsize::new(0);
            broadcast(4, &|| {
                runs.fetch_add(1, Ordering::Relaxed);
                while cursor.fetch_add(1, Ordering::Relaxed) < 3 {
                    done.fetch_add(1, Ordering::Relaxed);
                }
            });
            assert_eq!(done.into_inner(), 3, "every item exactly once");
            let runs = runs.into_inner();
            assert!((1..=4).contains(&runs), "{runs} runs");
        }
    }

    #[test]
    fn broadcast_reraises_worker_panics() {
        let r = std::panic::catch_unwind(|| {
            par_map_n(4096, |i| {
                if i == 4000 {
                    panic!("boom");
                }
                i
            })
        });
        assert!(r.is_err());
        // The pool still works afterwards.
        assert_eq!(par_map_n(1000, |i| i).len(), 1000);
    }

    #[test]
    fn with_serial_scopes_nested_and_panic() {
        assert!(!is_serial());
        with_serial(|| {
            assert!(is_serial());
            assert_eq!(threads(), 1);
            let r = catch_unwind(AssertUnwindSafe(|| {
                with_serial(|| {
                    assert!(is_serial());
                    panic!("inner");
                });
            }));
            assert!(r.is_err());
            assert!(is_serial(), "outer scope stays active after inner panic");
        });
        assert!(!is_serial());
    }
}
