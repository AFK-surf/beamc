//! M:N scheduling: one normal scheduler thread per core with four priority run queues
//! (`max`, `high`, `normal`, `low` — low runs once per 8 normal picks), work stealing
//! (idle schedulers steal half a victim's highest-priority queue; at every pick a
//! scheduler also steals queued `max`/`high` work from busy peers so urgent processes wait
//! at most one remaining time slice on any core), a per-scheduler hashed timer wheel
//! (`receive ... after`, `erlang:send_after/3`, `start_timer/3`), and dedicated Dirty CPU
//! and Dirty I/O pools that a process migrates to for blocking work.
//!
//! Also hosts the process table, the name registry and every signal path: send, exit
//! signals, links, monitors, aliases (EEP-76 priority aliases) and process exit.

#[cfg(target_arch = "wasm32")]
mod wasm;
#[cfg(target_arch = "wasm32")]
pub(crate) use wasm::{spawn_boot, step};

mod copy;
use copy::CopyFirst;
pub(crate) use copy::{copy_timer_message, resume_timer_copy, TimerTime};
pub(crate) use copy::{charge_copy, charge_short_copy, copy_budget, resume_send, send_compiled, send_with_options, with_copy_budget, CopyProgress, SendOptions, COPY_BYTES_PER_WORK, COPY_WORK_PER_RED};
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use copy::send_fresh;
mod exit_copy;
use exit_copy::{ExitCopy, LongReason, Told, SHORT_COPY};
pub(crate) use exit_copy::resume_exit;
mod tag_copy;
use tag_copy::TagCopy;
pub(crate) use tag_copy::{is_long, is_long_term, monitor_with, resume_monitor};

use crate::account::{self, allocations::make_lock};
use crate::asm_ctx::{self, BLOCK};
#[cfg(not(target_arch = "wasm32"))]
use crate::asm_ctx::{beamrt_ctx_switch_in, beamrt_ctx_switch_out};
use crate::ets::pterm;
use crate::heap::{self, HeapFrag, OwnedTerm};
use crate::mailbox::{ExitKind, InlineMessage, MessageQueueData, RemoteSignal, Signal};
use crate::process::*;
use crate::scope::{self, Scope, ScopeRef};
use crate::term::Eterm;
use beamc_core::abi;
use std::cell::{Cell, UnsafeCell};
use std::collections::{BTreeMap, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Condvar;
#[cfg(not(target_arch = "wasm32"))]
use crate::sys::thread::Thread;
use crate::sys::clock::Instant;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Duration;

// ------------------------------------------------------------------------------------------
// Configuration & runtime singleton
// ------------------------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Config {
    pub schedulers: usize,
    pub dirty_cpu: usize,
    pub dirty_io: usize,
    /// OS stack size of scheduler threads (BIFs/NIFs run here).
    pub os_stack: usize,
    /// Short busy-wait window (ns) an idle scheduler spins for before parking on the OS
    /// (like BEAM's `+sbwt short` / Go's spinning `findrunnable`); `BEAMRT_SPIN_US`.
    pub spin_ns: u64,
}

impl Default for Config {
    fn default() -> Self {
        #[cfg(target_arch = "wasm32")]
        return Config {
            schedulers: 1,
            dirty_cpu: 0,
            dirty_io: 0,
            os_stack: 0,
            spin_ns: 0,
        };
        #[cfg(not(target_arch = "wasm32"))]
        let n = std::env::var("BEAMRT_SCHEDULERS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| {
                crate::sys::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
            });
        #[cfg(not(target_arch = "wasm32"))]
        Config {
            schedulers: n.max(1),
            dirty_cpu: n.max(1),
            dirty_io: 10,
            os_stack: 16 << 20,
            spin_ns: std::env::var("BEAMRT_SPIN_US")
                .ok()
                .and_then(|v| v.parse::<u64>().ok())
                .unwrap_or(DEFAULT_SPIN_US)
                * 1000,
        }
    }
}

/// Runtime-wide oversubscription detector shared across all normal schedulers.
/// Tracks slow park->unpark scheduling delays and mid-spin OS preemption to suppress
/// wasteful idle busy-waiting when cores are contended.
///
/// Two decoupled windows:
/// - `spin_backoff_until_ns` (`SPIN_BACKOFF_COOLDOWN_NS` = 5 ms): short wake-compaction window
///   used by `should_wake_peer_for_local_backlog` and dirty-CPU workers so parallel RPC fanout
///   is never starved by a transient load blip.
/// - `spin_skip_until_ns` (`SPIN_SKIP_COOLDOWN_NS` = 15 ms): decoupled idle-spin suppression window
///   used solely by `should_skip_idle_spin` so oversubscribed schedulers do not repeatedly resume
///   idle busy-spinning every 5 ms against competing OS threads while recovering quickly after
///   transient host-load blips on normal hosts.
#[cfg(not(target_arch = "wasm32"))]
struct OversubscriptionBackoff {
    /// [`Runtime::now_ns`] deadline for short wake-compaction / dirty-CPU backoff (5 ms).
    spin_backoff_until_ns: crate::pad::CachePadded<AtomicU64>,
    /// [`Runtime::now_ns`] deadline until which idle schedulers skip normal busy-waiting (50 ms).
    spin_skip_until_ns: crate::pad::CachePadded<AtomicU64>,
    /// Timestamp of the last slow (`> WAKE_OVERSUB_THRESHOLD_NS`) park-wakeup; a second slow
    /// wake within `WAKE_OVERSUB_WINDOW_NS` activates oversubscription backoff runtime-wide
    /// (filtering out isolated deep C-state exits on quiet hosts).
    last_slow_wake_ns: AtomicU64,
}

#[cfg(not(target_arch = "wasm32"))]
impl OversubscriptionBackoff {
    fn new() -> Self {
        Self {
            spin_backoff_until_ns: crate::pad::CachePadded::new(AtomicU64::new(0)),
            spin_skip_until_ns: crate::pad::CachePadded::new(AtomicU64::new(0)),
            last_slow_wake_ns: AtomicU64::new(0),
        }
    }

    #[inline]
    fn may_be_active(&self) -> bool {
        self.spin_backoff_until_ns.load(Ordering::Relaxed) != 0
    }

    #[inline]
    fn is_active(&self, now_ns: u64) -> bool {
        let until = self.spin_backoff_until_ns.load(Ordering::Relaxed);
        if until == 0 {
            return false;
        }
        if now_ns < until {
            return true;
        }
        // Reset an expired deadline to 0 so long-lived runtimes return to the zero-clock
        // quiet fast path (`may_be_active() == false`) after oversubscription subsides.
        let _ = self.spin_backoff_until_ns.compare_exchange(
            until,
            0,
            Ordering::Relaxed,
            Ordering::Relaxed,
        );
        false
    }

    /// Returns true while idle busy-waiting should be skipped due to oversubscription.
    /// Decoupled from `is_active()` (wake compaction) so idle spinning stays suppressed for
    /// `SPIN_SKIP_COOLDOWN_NS` without deferring peer wakeups beyond `SPIN_BACKOFF_COOLDOWN_NS`.
    #[inline]
    fn is_spin_skipped(&self, now_ns: u64) -> bool {
        if self.is_active(now_ns) {
            return true;
        }
        let until = self.spin_skip_until_ns.load(Ordering::Relaxed);
        if until == 0 {
            return false;
        }
        if now_ns < until {
            return true;
        }
        let _ = self.spin_skip_until_ns.compare_exchange(
            until,
            0,
            Ordering::Relaxed,
            Ordering::Relaxed,
        );
        false
    }

    /// Activates the runtime-wide oversubscription windows after observing OS preemption or
    /// oversubscribed wakeup latency so sibling schedulers yield cores instead of busy-waiting.
    #[inline]
    fn note_oversubscription(&self, now_ns: u64) {
        self.spin_backoff_until_ns.fetch_max(
            now_ns.saturating_add(SPIN_BACKOFF_COOLDOWN_NS),
            Ordering::Relaxed,
        );
        self.spin_skip_until_ns.fetch_max(
            now_ns.saturating_add(SPIN_SKIP_COOLDOWN_NS),
            Ordering::Relaxed,
        );
    }

    /// Records a completed park->unpark scheduling delay and activates runtime-wide spin
    /// backoff when repeated (`> WAKE_OVERSUB_THRESHOLD_NS` within `WAKE_OVERSUB_WINDOW_NS`)
    /// or severe (`> WAKE_OVERSUB_SEVERE_NS`) runqueue delays are observed. Returns the
    /// measured wakeup latency in nanoseconds.
    #[inline]
    fn observe_wake_latency(&self, wake_now_ns: u64, sent_ns: u64) -> u64 {
        let wake_lat = wake_now_ns.saturating_sub(sent_ns);
        if wake_lat > WAKE_OVERSUB_THRESHOLD_NS {
            let prev = self
                .last_slow_wake_ns
                .fetch_max(wake_now_ns, Ordering::Relaxed);
            if prev != 0 && wake_now_ns.abs_diff(prev) <= WAKE_OVERSUB_WINDOW_NS {
                self.note_oversubscription(wake_now_ns.max(prev));
            } else if wake_lat > WAKE_OVERSUB_SEVERE_NS {
                self.note_oversubscription(wake_now_ns);
            }
        }
        wake_lat
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(not(target_arch = "wasm32"))]
enum SpinOutcome {
    FoundWork,
    TimedOut,
    Skipped,
}

/// Selects the timestamp to charge as wakeup completion: for an integrated netpoller that
/// stamped `wake_at_ns` inside `poll_blocking`'s `on_wake` callback (right when `epoll_wait`/
/// `kevent` returned, before delivering ready I/O callbacks), uses `wake_at_ns` without
/// sampling `fallback_now_ns` so socket delivery time is never mistaken for OS scheduler
/// wakeup latency.
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn resolve_park_wake_ns(wake_at_ns: u64, fallback_now_ns: impl FnOnce() -> u64) -> u64 {
    if wake_at_ns != 0 {
        wake_at_ns
    } else {
        fallback_now_ns()
    }
}

/// Handles post-park wakeup accounting for a single sleep cycle. Ignores skipped parks
/// (`!did_park`), stale wakeup timestamps (`sent_ns < park_start_ns`), and late wakeups
/// racing `on_wake` (`sent_ns > wake_now_ns`), records valid wakeup delays into `oversub`,
/// and returns `true` when `spin_misses` should reset to 0.
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn observe_park_wakeup(
    oversub: &OversubscriptionBackoff,
    did_park: bool,
    sent_ns: u64,
    park_start_ns: u64,
    wake_now_ns: u64,
    spin_ns: u64,
) -> bool {
    if !did_park || sent_ns < park_start_ns || sent_ns > wake_now_ns {
        return false;
    }
    let wake_lat = oversub.observe_wake_latency(wake_now_ns, sent_ns);
    should_reset_spin_misses(wake_lat, sent_ns, park_start_ns, spin_ns)
}

/// Minimum arrival window (50 µs) after parking that still resets `consecutive_spin_misses`,
/// decoupled from `DEFAULT_SPIN_US` so platforms with 25–100 µs baseline wakeup latency do not
/// stay locked out of spinning when default idle spin is shorter.
#[cfg(not(target_arch = "wasm32"))]
const MIN_SPIN_RESET_WINDOW_NS: u64 = 50_000;

/// Returns true when a completed park wakeup indicates spinning would be productive again:
/// either the OS woke the thread quickly (`< FAST_WAKE_RESET_NS`), or new work arrived
/// shortly after parking (`sent_ns - park_start_ns < spin_ns.max(MIN_SPIN_RESET_WINDOW_NS)`,
/// preventing permanent spin-miss lockout on platforms whose baseline wake latency is 25–100 us).
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn should_reset_spin_misses(wake_lat: u64, sent_ns: u64, park_start_ns: u64, spin_ns: u64) -> bool {
    wake_lat < FAST_WAKE_RESET_NS
        || sent_ns.saturating_sub(park_start_ns) < spin_ns.max(MIN_SPIN_RESET_WINDOW_NS)
}

pub struct Runtime {
    pub config: Config,
    pub schedulers: Vec<Scheduler>,
    #[cfg(not(target_arch = "wasm32"))]
    pub dirty_cpu: DirtyPool,
    #[cfg(not(target_arch = "wasm32"))]
    pub dirty_io: DirtyPool,
    pub start: Instant,
    #[cfg(target_arch = "wasm32")]
    step_time_ms: AtomicU64,
    /// The scope the program runs in.
    pub(crate) root: Scope,
    /// The other scopes.
    pub(crate) scopes: scope::Directory,
    #[cfg(not(target_arch = "wasm32"))]
    sleepers: AtomicUsize,
    /// Idle schedulers currently in their busy-wait window. Work is left for the holder of a slot
    /// to find (`wake_spinner`), so none is held by a thread that gives its CPU away.
    #[cfg(not(target_arch = "wasm32"))]
    spinners: AtomicUsize,
    /// Runtime-wide oversubscription backoff state shared across schedulers.
    #[cfg(not(target_arch = "wasm32"))]
    oversub: OversubscriptionBackoff,
    /// Total queued `max`/`high` priority processes across all schedulers (skips O(N) urgent
    /// steal scans on the 99.99% normal-priority path).
    #[cfg(not(target_arch = "wasm32"))]
    urgent_total: AtomicUsize,
    rr: AtomicUsize,
}

/// Default idle busy-wait window before an idle scheduler parks.
/// Kept short (10 us) so genuine sub-10 us wakeups avoid futex sleep/wake while multi-node
/// and oversubscribed clusters do not burn user CPU spinning across shared cores.
pub const DEFAULT_SPIN_US: u64 = 10;
/// Extended handoff wait window (ns) used while a recent (<= `DIRTY_SHORT_JOB_LIMIT_NS`)
/// dirty-CPU job is actively in flight so the returning process is picked up without a kernel
/// futex wake. After `DIRTY_HANDOFF_HOT_SPIN_NS` of tight `spin_loop()`, the remainder uses
/// cooperative `yield_now()` (`sched_yield`) so sibling threads and dirty workers are never
/// starved while still avoiding futex sleep/wake overhead.
#[cfg(not(target_arch = "wasm32"))]
const DIRTY_HANDOFF_SPIN_NS: u64 = 350_000;
#[cfg(not(target_arch = "wasm32"))]
const DIRTY_HANDOFF_HOT_SPIN_NS: u64 = 50_000;
/// Maximum age (ns) of the most recent dirty-CPU push that qualifies for the extended handoff
/// spin window (symmetric with `dirty::SHORT_JOB_LIMIT`, 2 ms). Long-running dirty NIFs fall
/// back to the normal `spin_ns` window so schedulers do not repeatedly spin.
#[cfg(not(target_arch = "wasm32"))]
const DIRTY_SHORT_JOB_LIMIT_NS: u64 = 2_000_000;
/// Single-step wall-clock jump above which a hot-spinning scheduler assumes real OS CFS
/// preemption / CPU oversubscription and immediately aborts spinning to park (80 us
/// tolerates normal Linux timer IRQ / softirq jitter while catching ms-scale preemption).
#[cfg(not(target_arch = "wasm32"))]
const SPIN_PREEMPT_THRESHOLD_NS: u64 = 80_000;
/// Higher single-step wall-clock jump threshold during cooperative `yield_phase` (`yield_now()`):
/// normal cooperative yields take ~10–300 us under moderate load, while a >1 ms stall indicates
/// real CFS oversubscription and activates oversubscription backoff so the spinner releases its slot.
#[cfg(not(target_arch = "wasm32"))]
const YIELD_CONTENTION_THRESHOLD_NS: u64 = 1_000_000;
#[cfg(not(target_arch = "wasm32"))]
const _: () = assert!(
    SPIN_PREEMPT_THRESHOLD_NS as u128 == crate::dirty::SPIN_PREEMPT_THRESHOLD.as_nanos(),
    "scheduler and dirty spin preempt thresholds must stay aligned"
);
#[cfg(not(target_arch = "wasm32"))]
const _: () = assert!(
    YIELD_CONTENTION_THRESHOLD_NS as u128 == crate::dirty::YIELD_CONTENTION_THRESHOLD.as_nanos(),
    "scheduler and dirty yield contention thresholds must stay aligned"
);
#[cfg(not(target_arch = "wasm32"))]
const _: () = assert!(
    SPIN_BACKOFF_COOLDOWN_NS as u128 == crate::dirty::SPIN_BACKOFF_COOLDOWN.as_nanos(),
    "scheduler and dirty spin backoff cooldowns must stay aligned"
);
#[cfg(not(target_arch = "wasm32"))]
const _: () = assert!(
    DIRTY_SHORT_JOB_LIMIT_NS as u128 == crate::dirty::SHORT_JOB_LIMIT.as_nanos(),
    "scheduler and dirty short-job limits must stay aligned"
);
/// Cooldown (ns) after OS preemption during which wake compaction and dirty-CPU backoff stay
/// active (5 ms, aligned with `dirty::SPIN_BACKOFF_COOLDOWN`).
#[cfg(not(target_arch = "wasm32"))]
const SPIN_BACKOFF_COOLDOWN_NS: u64 = 5_000_000;
/// Decoupled cooldown (ns) during which idle schedulers skip busy-waiting after observing
/// oversubscription (15 ms). Kept separate from `SPIN_BACKOFF_COOLDOWN_NS` so oversubscribed
/// hosts suppress idle spin bursts without starving peer wakeups or locking normal hosts for long.
#[cfg(not(target_arch = "wasm32"))]
const SPIN_SKIP_COOLDOWN_NS: u64 = 15_000_000;
/// Park-wakeup scheduling delay (ns) indicating CPU oversubscription (on an uncontended host
/// `unpark()` resumes in ~3–15 µs; under oversubscription threads wait 100–4,000 µs in the OS
/// runqueue). Two wakes above this threshold within `WAKE_OVERSUB_WINDOW_NS` (or one wake
/// above `WAKE_OVERSUB_SEVERE_NS`) activate the runtime-wide spin backoff.
#[cfg(not(target_arch = "wasm32"))]
const WAKE_OVERSUB_THRESHOLD_NS: u64 = 100_000;
#[cfg(not(target_arch = "wasm32"))]
const WAKE_OVERSUB_SEVERE_NS: u64 = 250_000;
#[cfg(not(target_arch = "wasm32"))]
const WAKE_OVERSUB_WINDOW_NS: u64 = 10_000_000;
/// Wakeup delay (ns) below which a scheduler considers the host uncontended and resets its
/// consecutive spin-miss backoff immediately.
#[cfg(not(target_arch = "wasm32"))]
const FAST_WAKE_RESET_NS: u64 = 25_000;
/// Minimum local run-queue age (ns) before waking a sleeping peer scheduler for a normal-priority
/// local backlog while CPU oversubscription backoff is active. Short fanout bursts that drain in
/// tens of microseconds on the active scheduler(s) avoid paying >=250 us CFS wakeup/preemption
/// stalls (BEAM `+scl`-style compaction), while sustained or CPU-bound backlogs still scale out.
/// Note: if the running process enters a non-preemptible long NIF/BIF/large-heap GC stretch while
/// a local wake is deferred, waking a sleeping peer is bounded by the next `enqueue()` or
/// `run_loop` pop after that stretch returns (urgent and off-scheduler enqueues are never deferred).
#[cfg(not(target_arch = "wasm32"))]
const OVERSUB_WAKE_AGE_NS: u64 = 200_000;

/// Local run-queue depth at or above which an active scheduler immediately wakes a sleeping
/// peer even while oversubscription backoff is active, preventing parallel fanout bursts
/// (e.g. pub/sub fanout or multi-connection RPC waves) from serializing on a single core
/// while still compacting small 2–3 process handoff bursts for [`OVERSUB_WAKE_AGE_NS`].
#[cfg(not(target_arch = "wasm32"))]
const OVERSUB_WAKE_LEN_THRESHOLD: usize = 4;

/// Returns whether a local normal-priority backlog of `len` runnable processes on an already
/// running scheduler should wake a sleeping peer. Uncontended hosts wake immediately (`len > 1`);
/// under oversubscription backoff, small bursts (`len < OVERSUB_WAKE_LEN_THRESHOLD`) stay compact
/// on active schedulers until the backlog has persisted for at least [`OVERSUB_WAKE_AGE_NS`]
/// (failing open if `last_push_ns == 0`), while deeper bursts wake peers immediately.
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn should_wake_peer_for_local_backlog(
    len: usize,
    oversub_active: bool,
    now_ns: u64,
    last_push_ns: u64,
) -> bool {
    if len <= 1 {
        return false;
    }
    if !oversub_active || last_push_ns == 0 || len >= OVERSUB_WAKE_LEN_THRESHOLD {
        return true;
    }
    now_ns.saturating_sub(last_push_ns) >= OVERSUB_WAKE_AGE_NS
}
/// Consecutive spin-misses after which a scheduler drops its effective spin budget to 0 until
/// a spin-hit or a fast (`< FAST_WAKE_RESET_NS`) wakeup indicates uncontended cores.
#[cfg(not(target_arch = "wasm32"))]
const SPIN_MISS_CUTOFF: u8 = 3;
/// A lone runnable process freshly queued on a *running* scheduler (it was just woken by the
/// process running there, which is about to block or yield) is not stolen by idle peers for
/// this long: the owner picks it up from its warm local queue instead of bouncing every
/// message hop across cores (Go's `runnext` grace, BEAM's local run-queue affinity).
#[cfg(not(target_arch = "wasm32"))]
const STEAL_GRACE_NS: u64 = 10_000;
/// Maximum consecutive in-place reduction-slice continuations for a lone runnable process
/// before returning to `run_loop` (ensuring bounded latency for `pterm::reap()`, work-stealing
/// checks, and periodic maintenance; note `spin_handoff` only targets sleeping schedulers).
#[cfg(not(target_arch = "wasm32"))]
const SOLO_YIELD_CONTINUE_CAP: u8 = 8;

static RT: OnceLock<Runtime> = OnceLock::new();
pub(crate) static NEXT_REF: crate::pad::CachePadded<AtomicU64> =
    crate::pad::CachePadded::new(AtomicU64::new(1));

thread_local! {
    static SCHED_ID: Cell<usize> = const { Cell::new(usize::MAX) };
}

/// The locks of what is there before the runtime and all of it uses. (That of the literals of the
/// program and that of the builtins are taken as a program is put in and looks one up.)
fn make_locks() {
    crate::binary::make_locks();
    crate::exports::make_locks();
    crate::heap::make_locks();
    crate::mailbox::make_locks();
    make_lock(&EXIT_WAITERS);
    #[cfg(not(target_arch = "wasm32"))]
    {
        crate::asm_ctx::make_locks();
        crate::sys::memory::make_locks();
        make_lock(&USER_EXIT.m);
        USER_EXIT.cv.notify_one();
    }
}

/// Starts the runtime with `config` (no-op if already running). Returns the runtime.
pub fn start(#[cfg_attr(target_arch = "wasm32", allow(unused_variables))] config: Config) -> &'static Runtime {
    crate::port::ignore_sigpipe();
    #[cfg(not(target_arch = "wasm32"))]
    let mut fresh = false;
    let rt = RT.get_or_init(|| {
        #[cfg(not(target_arch = "wasm32"))]
        {
            crate::io_poller::enable_integrated_mode();
            fresh = true;
        }
        #[cfg(target_arch = "wasm32")]
        let config = Config::default();
        let n = config.schedulers;
        make_locks();
        let runtime = Runtime {
            schedulers: (0..n).map(Scheduler::new).collect(),
            #[cfg(not(target_arch = "wasm32"))]
            dirty_cpu: DirtyPool::new(false, config.dirty_cpu),
            #[cfg(not(target_arch = "wasm32"))]
            dirty_io: DirtyPool::new(true, config.dirty_io),
            start: Instant::now(),
            #[cfg(target_arch = "wasm32")]
            step_time_ms: AtomicU64::new(0),
            root: Scope::new(1),
            scopes: Default::default(),
            #[cfg(not(target_arch = "wasm32"))]
            sleepers: AtomicUsize::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            spinners: AtomicUsize::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            oversub: OversubscriptionBackoff::new(),
            #[cfg(not(target_arch = "wasm32"))]
            urgent_total: AtomicUsize::new(0),
            rr: AtomicUsize::new(0),
            config,
        };
        // Before anybody else has it.
        runtime.schedulers.iter().for_each(Scheduler::make_locks);
        #[cfg(not(target_arch = "wasm32"))]
        for pool in [&runtime.dirty_cpu, &runtime.dirty_io] {
            pool.queue.make_locks();
        }
        runtime
    });
    #[cfg(not(target_arch = "wasm32"))]
    if fresh {
        for i in 0..rt.schedulers.len() {
            let h = crate::sys::thread::Builder::new()
                .name(format!("beamrt-sched-{i}"))
                .stack_size(rt.config.os_stack)
                .spawn(move || runtime().schedulers[i].run_loop())
                .expect("spawn scheduler thread");
            let _ = rt.schedulers[i].thread.set(h.thread().clone());
        }
    }
    #[cfg(target_arch = "wasm32")]
    scope::rest_in(rt.root());
    rt
}

/// The runtime (started with the default configuration on first use).
pub fn runtime() -> &'static Runtime {
    match RT.get() {
        Some(r) => r,
        None => start(Config::default()),
    }
}

pub fn new_ref_id() -> u64 {
    NEXT_REF.fetch_add(1, Ordering::Relaxed)
}

impl Runtime {
    pub fn now_ms(&self) -> u64 {
        #[cfg(target_arch = "wasm32")]
        return self.step_time_ms.load(Ordering::Relaxed);
        #[cfg(not(target_arch = "wasm32"))]
        return self.start.elapsed().as_millis() as u64;
    }
    /// [`Self::now_ms`] rounded up: what a timer's time is counted from, and what is left of it, when
    /// asked for, counted to. From the time rounded down a timer would be over up to a millisecond
    /// early, which OTP's never is. (On Wasm the clock is the host's, in milliseconds: there is nothing to
    /// round, and a timer may be over that much early.)
    pub(crate) fn now_ms_up(&self) -> u64 {
        #[cfg(target_arch = "wasm32")]
        return self.now_ms();
        #[cfg(not(target_arch = "wasm32"))]
        return self.start.elapsed().as_nanos().div_ceil(1_000_000) as u64;
    }
    /// Nanoseconds since the runtime started (never 0 once running).
    pub fn now_ns(&self) -> u64 {
        #[cfg(target_arch = "wasm32")]
        return self.now_ms().saturating_mul(1_000_000).saturating_add(1);
        #[cfg(not(target_arch = "wasm32"))]
        return self.start.elapsed().as_nanos() as u64 + 1;
    }
    #[inline]
    pub(crate) fn root(&self) -> ScopeRef {
        ScopeRef::new(&self.root)
    }
    /// The number of live processes of the program.
    pub fn process_count(&self) -> usize {
        self.root.process_count()
    }
}

/// Looks up a live process of the current scope by pid id.
pub fn lookup(id: u64) -> Option<ProcRef> {
    scope::current().find(id)
}

pub(crate) fn wake_literal_readers(scope: ScopeRef, generation: u64, caller: Option<&mut Process>) {
    let mut readers = Vec::new();
    for shard in scope.shards() {
        let processes = shard.read().unwrap_or_else(|e| e.into_inner());
        readers.extend(
            processes
                .values()
                .filter(|process| {
                    process.sh.alive.load(Ordering::Acquire)
                        && process.sh.literal_generation.load(Ordering::Acquire) < generation
                })
                .cloned(),
        );
    }
    let me = caller.as_ref().map(|p| p.id);
    for reader in readers {
        if me != Some(reader.sh.id) {
            push_signal(&reader, Signal::LiteralSweep, false);
        }
    }
    if let Some(p) = caller {
        if p.shared().literal_generation.load(Ordering::Acquire) < generation {
            p.pending_work |= WORK_LITERAL_SWEEP;
        }
    }
}

pub(crate) fn oldest_literal_generation(scope: ScopeRef, mut generation: u64) -> Option<u64> {
    for shard in scope.shards() {
        let processes = match shard.try_read() {
            Ok(processes) => processes,
            Err(std::sync::TryLockError::Poisoned(e)) => e.into_inner(),
            Err(std::sync::TryLockError::WouldBlock) => return None,
        };
        for process in processes.values() {
            generation = generation.min(process.sh.literal_generation.load(Ordering::Acquire));
        }
    }
    Some(generation)
}

pub fn is_alive(pid: Eterm) -> bool {
    pid.is_local_pid() && scope::current().with(pid.pid_id(), |_| ()).is_some()
}

pub(crate) fn is_system_process(_: &mut Process, args: &[Eterm]) -> crate::bif::BifResult {
    let pid = args[0];
    if pid.is_local_pid() {
        return Ok(Eterm::from_bool(
            lookup(pid.pid_id()).is_some_and(|c| c.sh.system.load(Ordering::Acquire)),
        ));
    }
    if pid.is_pid() && crate::term::node_of(pid) == crate::term::local_node() {
        return Ok(Eterm::FALSE);
    }
    Err(crate::bif::Exc::badarg())
}

pub(crate) fn is_process_executing_dirty(_: &mut Process, args: &[Eterm]) -> crate::bif::BifResult {
    let pid = args[0];
    if !pid.is_local_pid() {
        return Err(crate::bif::Exc::badarg());
    }
    Ok(Eterm::from_bool(lookup(pid.pid_id()).is_some_and(|c| {
        c.sh.state.load(Ordering::Acquire) == ST_DIRTY_RUNNING
    })))
}

pub(crate) fn processes_next(p: &mut Process, args: &[Eterm]) -> crate::bif::BifResult {
    let limit = p.scope.next_pid.load(Ordering::Acquire);
    let first = args[0]
        .as_small()
        .and_then(|n| u64::try_from(n).ok())
        .filter(|&n| n <= limit)
        .ok_or_else(crate::bif::Exc::badarg)?;
    let std::ops::Range { start: first, end } = p.scope.numbers_from(first);
    if first == end {
        return Ok(crate::atom!("none"));
    }
    let budget = p.ctx.reds_left.clamp(1, abi::CONTEXT_REDS) as usize;
    let end = end.min(first.saturating_add(budget as u64 * 25));
    let mut cursor = first;
    let mut pids = Vec::new();
    while cursor < end && pids.len() < budget {
        if lookup(cursor).is_some() {
            pids.push(Eterm::from_pid(cursor));
        }
        cursor += 1;
    }
    crate::bif::charge(p, ((cursor - first) / 25 + 1) as i64);
    let list = heap::make_list(p, &pids);
    let next = heap::make_int_i128(p, i128::from(cursor));
    Ok(heap::make_tuple(p, &[next, list]))
}

pub(crate) fn no_aux_work_threads(_: &mut Process, _: &[Eterm]) -> crate::bif::BifResult {
    // Every normal scheduler runs auxiliary work, as does the port I/O worker.
    Ok(Eterm::small(runtime().schedulers.len() as i64 + 1))
}

// ------------------------------------------------------------------------------------------
// Name registry
// ------------------------------------------------------------------------------------------

/// `register(Name, PidOrPort)`; false if the name is taken or the process already has one.
pub fn register_name(name: Eterm, who: Eterm) -> bool {
    if !name.is_atom() || name == crate::atom!("undefined") {
        return false;
    }
    // Only a local process or an open local port can be registered (OTP 29 `register/2`:
    // `badarg` for any other term, `erts/emulator/beam/register.c` `erts_register_name`). The
    // port check runs before the name lock is taken.
    if !who.is_local_pid() && !crate::port::is_open(who) {
        return false;
    }
    let scope = scope::current();
    let mut n = scope.names.lock().unwrap_or_else(|e| e.into_inner());
    if n.contains_key(&name.atom_id()) || n.values().any(|v| *v == who) {
        return false;
    }
    if who.is_local_pid() {
        let Some(c) = lookup(who.pid_id()) else {
            return false;
        };
        // A process exiting concurrently clears `alive` and then reads `named` (`finalize`):
        // set `named` first, then look at `alive` again after the insert. Either this sees the
        // exit and takes the registration back here, or the exit sees `named` and removes the
        // name under this lock (both SeqCst: one order).
        c.sh.named.store(true, Ordering::SeqCst);
        unsafe { c.proc_mut().name = Some(name) };
        n.insert(name.atom_id(), who);
        if !c.sh.alive.load(Ordering::SeqCst) {
            n.remove(&name.atom_id());
            unsafe { c.proc_mut().name = None };
            return false;
        }
    } else {
        n.insert(name.atom_id(), who);
    }
    drop(n);
    // A port that closed between the check above and the insert has already run its name
    // cleanup (`port.rs`, table removal then unregistration): look again and take the name back,
    // so a closed port never keeps one.
    if !who.is_local_pid() && !crate::port::is_open(who) {
        unregister_name_of(name, who);
        return false;
    }
    crate::trace::procs::procs_of(who, "register", name);
    true
}

/// Removes the registration of `name`; false if `name` is not an atom or not registered.
pub fn unregister_name(name: Eterm) -> bool {
    if !name.is_atom() {
        return false;
    }
    let who = scope::current()
        .names
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&name.atom_id());
    if let Some(who) = who {
        crate::trace::procs::procs_of(who, "unregister", name);
    }
    who.is_some()
}

/// Unregisters `name` if it is registered to `who`.
pub fn unregister_name_of(name: Eterm, who: Eterm) -> bool {
    let scope = scope::current();
    let mut n = scope.names.lock().unwrap_or_else(|e| e.into_inner());
    if n.get(&name.atom_id()) == Some(&who) {
        n.remove(&name.atom_id());
        drop(n);
        crate::trace::procs::procs_of(who, "unregister", name);
        return true;
    }
    false
}

/// The process or port registered as `name`; `None` if `name` is not an atom (the registry is
/// keyed by atom index, so another term must not be looked up by its bits) or not registered.
pub fn whereis(name: Eterm) -> Option<Eterm> {
    whereis_in(scope::current(), name)
}

/// [`whereis`] in `scope`, for a caller that has its process at hand.
#[inline]
pub(crate) fn whereis_in(scope: ScopeRef, name: Eterm) -> Option<Eterm> {
    if name.is_atom() { scope.named(name.atom_id()) } else { None }
}

pub(crate) fn registered_name(id: Eterm) -> Option<Eterm> {
    scope::current()
        .names
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .find_map(|(&name, &target)| (target == id).then(|| Eterm::from_atom(name)))
}

pub fn registered() -> Vec<Eterm> {
    scope::current()
        .names
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .keys()
        .map(|&a| Eterm::from_atom(a))
        .collect()
}

// ------------------------------------------------------------------------------------------
// Timer wheel
// ------------------------------------------------------------------------------------------

const WHEEL_SLOTS: usize = 1024;
const WHEEL_WORDS: usize = WHEEL_SLOTS / u64::BITS as usize;
const NO_TIMER: usize = usize::MAX;
#[cfg(not(target_arch = "wasm32"))]
const IDLE_HEAP_DELAY_MS: u64 = 500;

#[derive(Clone, Copy)]
pub(crate) struct TimerRef {
    deadline: u64,
    dest: Eterm,
    scheduler: usize,
    node: usize,
}

impl TimerRef {
    /// Milliseconds left, `None` when its destination has ended: OTP ends a process's timers
    /// with it.
    fn remaining(&self, now: u64) -> Option<u64> {
        let ended = self.dest.is_local_pid() && !scope::is_alive_anywhere(self.dest);
        (!ended).then(|| self.deadline.saturating_sub(now))
    }
}

enum TimerKind {
    /// `receive ... after` of process `pid`, valid while its wait generation is `gen`.
    Recv { pid: u64, gen: u64 },
    /// A maintenance timer, which never delivers a user message.
    #[cfg(not(target_arch = "wasm32"))]
    IdleHeap { pid: u64 },
    /// `send_after` / `start_timer`; dropped when the ref was cancelled. `msg` is a term of the
    /// scope the timer was set in, which has to stay for as long: it is dropped after it.
    Send {
        msg: OwnedTerm,
        scope: Option<SendTimer>,
        tref: u64,
        dest: Eterm,
    },
}

struct Timer {
    deadline: u64,
    kind: TimerKind,
}

pub(crate) struct TimerNode {
    timer: Option<Timer>,
    prev: usize,
    next: usize,
}

/// A send timer borrows a wheel node until cancellation or delivery. The
/// scope stays alive until both the message and this charge have gone.
struct SendTimer(scope::Stay);

impl SendTimer {
    fn new(owner: scope::Stay) -> Self {
        owner.account().line().add_other(size_of::<TimerNode>() as i64);
        Self(owner)
    }
}

impl Drop for SendTimer {
    // Keep the wheel's existing None fast path inlined when dropping a timer.
    #[inline(never)]
    fn drop(&mut self) {
        self.0.account().line().add_other(-(size_of::<TimerNode>() as i64));
    }
}

struct TimerQueue {
    head: usize,
    tail: usize,
}

impl Default for TimerQueue {
    fn default() -> Self {
        Self {
            head: NO_TIMER,
            tail: NO_TIMER,
        }
    }
}

/// The first deadline needs no separate allocation. Extra revolutions sharing
/// this slot each have their own queue of timers with the same absolute deadline.
#[derive(Default)]
struct TimerSlot {
    first: Option<(u64, TimerQueue)>,
    later: BTreeMap<u64, TimerQueue>,
}

impl TimerSlot {
    fn insert_queue(&mut self, deadline: u64) -> &mut TimerQueue {
        let first = self.first.get_or_insert((deadline, TimerQueue::default()));
        if deadline > first.0 {
            return account::allocations::shared(|| self.later.entry(deadline).or_default());
        }
        if deadline < first.0 {
            let (previous, queue) = std::mem::replace(first, (deadline, TimerQueue::default()));
            account::allocations::shared(|| self.later.insert(previous, queue));
        }
        &mut first.1
    }

    fn queue_mut(&mut self, deadline: u64) -> Option<&mut TimerQueue> {
        match &mut self.first {
            Some((time, queue)) if *time == deadline => Some(queue),
            _ => self.later.get_mut(&deadline),
        }
    }

    fn remove_empty_queue(&mut self, deadline: u64) {
        if self.deadline() == Some(deadline) {
            self.first = self.later.pop_first();
        } else {
            self.later.remove(&deadline);
        }
    }

    fn deadline(&self) -> Option<u64> {
        self.first.as_ref().map(|(deadline, _)| *deadline)
    }
}

/// Hashed timing wheel with 1 ms slots. Timer references name stable nodes;
/// each deadline's doubly linked queue retains insertion order.
pub struct TimerWheel {
    slots: Vec<TimerSlot>,
    occupied: [u64; WHEEL_WORDS],
    occupied_words: u16,
    /// The leaves hold slot minima. Each parent holds the minimum of its children.
    minima: Box<[u64; WHEEL_SLOTS * 2]>,
    nodes: Vec<TimerNode>,
    free_node: usize,
    /// Timers held: nodes in use (for tests).
    #[cfg(test)]
    held: usize,
    cursor: u64,
}

impl TimerWheel {
    fn new() -> Self {
        TimerWheel {
            slots: (0..WHEEL_SLOTS).map(|_| TimerSlot::default()).collect(),
            occupied: [0; WHEEL_WORDS],
            occupied_words: 0,
            minima: Box::new([u64::MAX; WHEEL_SLOTS * 2]),
            nodes: Vec::new(),
            free_node: NO_TIMER,
            #[cfg(test)]
            held: 0,
            cursor: 0,
        }
    }

    fn insert(&mut self, mut timer: Timer) -> usize {
        timer.deadline = timer.deadline.max(self.cursor.saturating_add(1));
        let deadline = timer.deadline;
        let slot = deadline as usize % WHEEL_SLOTS;
        let queue = self.slots[slot].insert_queue(deadline);

        let node = TimerNode {
            timer: Some(timer),
            prev: queue.tail,
            next: NO_TIMER,
        };
        #[cfg(test)]
        {
            self.held += 1;
        }
        let index = self.free_node;
        let index = if index == NO_TIMER {
            let index = self.nodes.len();
            crate::account::allocations::cache_push(&mut self.nodes, node);
            index
        } else {
            self.free_node = self.nodes[index].next;
            self.nodes[index] = node;
            index
        };

        if queue.tail == NO_TIMER {
            queue.head = index;
        } else {
            self.nodes[queue.tail].next = index;
        }
        queue.tail = index;
        let word = slot / 64;
        self.occupied[word] |= 1 << (slot % 64);
        self.occupied_words |= 1 << word;
        if deadline < self.minima[WHEEL_SLOTS + slot] {
            self.set_slot_minimum(slot, deadline);
        }
        index
    }

    fn cancel(&mut self, index: usize, tref: u64) -> Option<Timer> {
        // An extracted timer's index may already have been reused before
        // the expiring scheduler gets to the shared reference registry.
        self.remove_if(index, |kind| {
            matches!(kind, TimerKind::Send { tref: id, .. } if *id == tref)
        })
    }

    /// Removes the `receive ... after` timer of `pid`'s wait `gen`, if node `index` still holds it:
    /// a timer that fired, or whose node was reused, is left alone.
    fn cancel_recv(&mut self, index: usize, pid: u64, gen: u64) -> Option<Timer> {
        self.remove_if(index, |kind| {
            matches!(kind, TimerKind::Recv { pid: p, gen: g } if *p == pid && *g == gen)
        })
    }

    /// Unlinks node `index` from its deadline's queue when it holds a timer `holds` accepts.
    fn remove_if(&mut self, index: usize, holds: impl FnOnce(&TimerKind) -> bool) -> Option<Timer> {
        let node = self.nodes.get(index)?;
        let timer = node.timer.as_ref()?;
        if !holds(&timer.kind) {
            return None;
        }
        let (deadline, prev, next) = (timer.deadline, node.prev, node.next);
        let slot = deadline as usize % WHEEL_SLOTS;
        let queue = self.slots[slot].queue_mut(deadline)?;
        if prev == NO_TIMER {
            queue.head = next;
        } else {
            self.nodes[prev].next = next;
        }
        if next == NO_TIMER {
            queue.tail = prev;
        } else {
            self.nodes[next].prev = prev;
        }
        let empty = queue.head == NO_TIMER;
        let removed = self.take_node(index);
        if empty {
            self.slots[slot].remove_empty_queue(deadline);
            // No shrinking here: a lone wait empties the wheel each time it ends. The capacity
            // goes back only when an expiry empties the wheel (`release_empty_nodes`).
            self.update_slot(slot);
        }
        removed
    }

    fn take_node(&mut self, index: usize) -> Option<Timer> {
        let node = &mut self.nodes[index];
        node.next = self.free_node;
        self.free_node = index;
        let timer = node.timer.take();
        #[cfg(test)]
        {
            self.held -= usize::from(timer.is_some());
        }
        timer
    }

    /// Gives the node array back when the wheel holds no timer. Only `advance` does this, once
    /// it has taken every due timer (a call stopped by its limit does not, and removal does not
    /// shrink). A wheel that never empties on expiry (native `IdleHeap` timers,
    /// a long `send_after`) keeps its peak capacity and reuses it: nothing leaks.
    fn release_empty_nodes(&mut self) {
        if self.occupied_words == 0 {
            self.nodes.clear();
            self.nodes.shrink_to(1);
            self.free_node = NO_TIMER;
        }
    }

    /// Takes at most `limit` timers due by `now` into `fired`, earliest first; `false` when
    /// due timers remain (the caller fires them later, as OTP's `erts_bump_timers` yields after
    /// a bounded amount of work and resumes where it stopped).
    ///
    /// Timers leave in deadline order, and in insertion order within a deadline: each round
    /// takes the head of the queue of the earliest deadline, which the minima tree names
    /// (`minima[1]`), so the order does not depend on which slots a scan visits, and nothing
    /// needs sorting afterwards (a slot-by-slot scan over more than a revolution did).
    ///
    /// The cursor keeps one invariant: every timer with `deadline <= cursor` has fired. When
    /// the limit stops the round, the timers still due all have deadlines in
    /// `(cursor, now]`: the cursor stays just below the earliest of them, `next_deadline`
    /// returns that deadline (`<= now`, so the scheduler does not wait), and a timer inserted
    /// meanwhile is clamped to `cursor + 1`, due as well, behind the timers of that deadline
    /// already queued. Only when nothing due is left does the cursor move to `now`.
    fn advance(&mut self, now: u64, limit: usize, fired: &mut Vec<Timer>) -> bool {
        let mut taken = 0;
        while let Some(deadline) = self.next_deadline().filter(|&deadline| deadline <= now) {
            if taken == limit {
                // Inserts clamp to `cursor + 1`, so `deadline > cursor` here.
                self.cursor = deadline - 1;
                return false;
            }
            let slot = deadline as usize % WHEEL_SLOTS;
            let head = self.slots[slot]
                .queue_mut(deadline)
                .expect("the minimum deadline has a queue")
                .head;
            fired.extend(self.remove_if(head, |_| true));
            taken += 1;
        }
        self.cursor = self.cursor.max(now);
        self.release_empty_nodes();
        true
    }

    fn update_slot(&mut self, slot: usize) {
        let deadline = self.slots[slot].deadline();
        if deadline.is_none() {
            self.clear_slot(slot);
        }
        self.set_slot_minimum(slot, deadline.unwrap_or(u64::MAX));
    }

    fn clear_slot(&mut self, index: usize) {
        let word = index / 64;
        self.occupied[word] &= !(1 << (index % 64));
        if self.occupied[word] == 0 {
            self.occupied_words &= !(1 << word);
        }
    }

    fn set_slot_minimum(&mut self, index: usize, mut deadline: u64) {
        let mut node = WHEEL_SLOTS + index;
        while self.minima[node] != deadline {
            self.minima[node] = deadline;
            if node == 1 {
                break;
            }
            deadline = deadline.min(self.minima[node ^ 1]);
            node /= 2;
        }
    }

    fn next_deadline(&self) -> Option<u64> {
        (self.occupied_words != 0).then_some(self.minima[1])
    }

    /// The earliest deadline with a timer `live` accepts. Timers it rejects at the front are
    /// removed on the way, so each is looked at once: O(1) amortized per removed timer, plus
    /// one look at the front queue, instead of a walk over every pending timer. Wasm only (and
    /// tests): removing what `live` rejects needs a single thread. On native a `Send` timer
    /// missing from `timer_refs` may only be between the two steps of `cancel_timer`.
    #[cfg(any(target_arch = "wasm32", test))]
    fn next_live_deadline(&mut self, mut live: impl FnMut(&TimerKind) -> bool) -> Option<u64> {
        loop {
            let deadline = self.next_deadline()?;
            let slot = deadline as usize % WHEEL_SLOTS;
            let mut index = self.slots[slot].queue_mut(deadline)?.head;
            let mut stale = Vec::new();
            while index != NO_TIMER {
                let node = &self.nodes[index];
                if node.timer.as_ref().is_some_and(|timer| live(&timer.kind)) {
                    break;
                }
                stale.push(index);
                index = node.next;
            }
            for &node in &stale {
                self.remove_if(node, |_| true);
            }
            if index != NO_TIMER {
                return Some(deadline);
            }
        }
    }

    fn pending_timers(&self) -> impl Iterator<Item = &Timer> {
        self.slots
            .iter()
            .flat_map(|slot| {
                slot.first
                    .iter()
                    .map(|(_, queue)| queue)
                    .chain(slot.later.values())
            })
            .flat_map(move |queue| {
                let mut index = queue.head;
                std::iter::from_fn(move || {
                    let node = self.nodes.get(index)?;
                    index = node.next;
                    node.timer.as_ref()
                })
            })
    }
}

// ------------------------------------------------------------------------------------------
// Schedulers
// ------------------------------------------------------------------------------------------

/// Runnable processes by priority. A scheduler has one, and so has every scope whose processes
/// run in the turns of one process of the root scope (`scope::Island`).
#[derive(Default)]
pub(crate) struct RunQueues {
    q: [VecDeque<ProcRef>; 4],
    normal_picks: u32,
}

impl RunQueues {
    pub(crate) fn push(&mut self, prio: usize, pr: ProcRef) {
        self.q[prio].push_back(pr);
    }

    /// The next process to run, with its priority: `low` runs once per 8 `normal` ones.
    pub(crate) fn pick(&mut self) -> Option<(usize, ProcRef)> {
        let pick = if !self.q[0].is_empty() {
            0
        } else if !self.q[1].is_empty() {
            1
        } else if !self.q[3].is_empty() && (self.q[2].is_empty() || self.normal_picks >= 8) {
            self.normal_picks = 0;
            3
        } else if !self.q[2].is_empty() {
            self.normal_picks += 1;
            2
        } else {
            return None;
        };
        #[cfg(target_arch = "wasm32")]
        let next = self.q[pick].remove(crate::wasm::schedule::choose(self.q[pick].len()));
        #[cfg(not(target_arch = "wasm32"))]
        let next = self.q[pick].pop_front();
        next.map(|pr| (pick, pr))
    }
}

/// Sentinel for [`Scheduler::next_timer_deadline`] when no timer is armed.
const NO_TIMER_DEADLINE: u64 = u64::MAX;

/// Due timers one [`Scheduler::run_timers`] call fires at most, as OTP's `erts_bump_timers`
/// fires at most `ERTS_TWHEEL_BUMP_YIELD_LIMIT / ERTS_TW_COST_TIMEOUT` = 10000 / 100 timeouts
/// before it yields (`erts/emulator/beam/time.c`).
pub(crate) const TIMERS_PER_RUN: usize = 100;

/// Reductions a fired timer costs a Wasm step: OTP bumps its timers once per scheduled
/// process, whose slice is `CONTEXT_REDS`, firing at most [`TIMERS_PER_RUN`].
#[cfg(any(target_arch = "wasm32", test))]
pub(crate) const TIMER_FIRE_REDS: u64 = abi::CONTEXT_REDS as u64 / TIMERS_PER_RUN as u64;

/// The part of a Wasm step's remaining `budget` its due timers may use: all of it, or half
/// with processes runnable, which keep the rest. A fired timer is charged at most this share,
/// so the one timer every step fires leaves a budget of 1 to a runnable process.
#[cfg(any(target_arch = "wasm32", test))]
pub(crate) fn timer_share(budget: u64, runnable: bool) -> u64 {
    if runnable {
        budget / 2
    } else {
        budget
    }
}

/// How many due timers a Wasm step may fire now: what its budget pays for at [`TIMER_FIRE_REDS`]
/// each, at most [`TIMERS_PER_RUN`] a call, and at least one in a step that fired none yet.
#[cfg(any(target_arch = "wasm32", test))]
pub(crate) fn timer_limit(budget: u64, fired_this_step: bool) -> usize {
    let paid = (budget / TIMER_FIRE_REDS).min(TIMERS_PER_RUN as u64) as usize;
    if paid == 0 && !fired_this_step {
        1
    } else {
        paid
    }
}

pub struct Scheduler {
    pub id: usize,
    rq: Mutex<RunQueues>,
    len: AtomicUsize,
    /// Queued `max` + `high` processes (checked by peers for priority stealing).
    #[cfg(not(target_arch = "wasm32"))]
    urgent: AtomicUsize,
    #[cfg(not(target_arch = "wasm32"))]
    sleeping: AtomicBool,
    /// True while this sleeping scheduler is parked inside `io_poller::poll_blocking()`
    /// rather than `crate::sys::thread::park()`, so `wake()` interrupts it via `break_netpoll()`.
    #[cfg(not(target_arch = "wasm32"))]
    netpoller: AtomicBool,
    /// Set by [`wake_spinner`] together with unparking this scheduler: the wake-up also handed
    /// it one `Runtime::spinners` slot (it starts spinning instead of being counted again).
    #[cfg(not(target_arch = "wasm32"))]
    spin_handoff: AtomicBool,
    /// A process is executing on this scheduler right now.
    #[cfg(not(target_arch = "wasm32"))]
    running: AtomicBool,
    /// [`Runtime::now_ns`] of the last push onto this run queue.
    #[cfg(not(target_arch = "wasm32"))]
    last_push_ns: AtomicU64,
    /// [`Runtime::now_ns`] deadline until which this scheduler skips idle spinning after
    /// detecting OS preemption / CPU oversubscription.
    #[cfg(not(target_arch = "wasm32"))]
    spin_backoff_until_ns: AtomicU64,
    #[cfg(all(test, not(target_arch = "wasm32")))]
    spin_loop_entries: AtomicUsize,
    /// [`Runtime::now_ns`] stamped by `wake()` / `wake_as_spinner()` immediately before
    /// `unpark()`; read by the woken scheduler on return from `park()` to detect OS runqueue
    /// oversubscription without any extra syscall.
    #[cfg(not(target_arch = "wasm32"))]
    wake_sent_ns: AtomicU64,
    /// Set by `enqueue()` when oversubscription compaction suppressed a local peer wakeup, so
    /// `run_loop` only re-checks backlog age on the pop path when a wake was actually deferred.
    #[cfg(not(target_arch = "wasm32"))]
    wake_deferred: AtomicBool,
    #[cfg(not(target_arch = "wasm32"))]
    thread: OnceLock<Thread>,
    timers: Mutex<TimerWheel>,
    /// Cached earliest deadline in `timers` (clamped to `< NO_TIMER_DEADLINE`), or
    /// `NO_TIMER_DEADLINE` when empty. Single source of truth for timer presence and
    /// earliest expiry; lets `run_timers`, `spin_for_work`, `next_timer`, and
    /// `live_timer_pending` skip locking `timers` whenever no timer is due.
    next_timer_deadline: AtomicU64,
    /// `run_timers` took timers off the wheel and has not delivered all of them yet. Set before
    /// the wheel's lock is released, so a timer is always in the wheel, announced here, or delivered.
    #[cfg(not(target_arch = "wasm32"))]
    firing: AtomicBool,
    pub context_switches: AtomicU64,
    pub steals: AtomicU64,
    pub(crate) wall_time: crate::scheduler_diag::WallTime,
    controls: Mutex<Vec<crate::scheduler_diag::Control>>,
    controls_pending: AtomicBool,
}

/// RAII guard for [`Scheduler::timers`] that automatically republishes
/// [`Scheduler::next_timer_deadline`] before releasing the mutex.
struct TimersGuard<'a> {
    sched: &'a Scheduler,
    wheel: std::sync::MutexGuard<'a, TimerWheel>,
}

impl std::ops::Deref for TimersGuard<'_> {
    type Target = TimerWheel;
    fn deref(&self) -> &TimerWheel {
        &self.wheel
    }
}

impl std::ops::DerefMut for TimersGuard<'_> {
    fn deref_mut(&mut self) -> &mut TimerWheel {
        &mut self.wheel
    }
}

impl Drop for TimersGuard<'_> {
    fn drop(&mut self) {
        self.sched.publish_next_deadline(&self.wheel);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(not(target_arch = "wasm32"))]
enum IdlePeerState {
    WorkAvailable,
    Grace(u64),
    Idle,
}

#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn classify_peer(
    len: usize,
    urgent: usize,
    running: bool,
    last_push_ns: u64,
    now_ns: u64,
) -> IdlePeerState {
    if len == 0 {
        return IdlePeerState::Idle;
    }
    if len >= 2 || urgent > 0 || !running {
        return IdlePeerState::WorkAvailable;
    }
    let age = now_ns.saturating_sub(last_push_ns);
    if age >= STEAL_GRACE_NS {
        IdlePeerState::WorkAvailable
    } else {
        IdlePeerState::Grace(STEAL_GRACE_NS - age)
    }
}

/// Computes the adaptive per-scheduler spin budget (ns) given the configured `base_spin_ns`
/// and the number of consecutive spin-misses since the last spin-hit or fast wakeup.
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn effective_spin_budget_ns(base_spin_ns: u64, consecutive_misses: u8) -> u64 {
    if base_spin_ns == 0 || consecutive_misses >= SPIN_MISS_CUTOFF {
        return 0;
    }
    base_spin_ns >> consecutive_misses
}

/// Returns `true` when the scheduler must bypass idle spinning (including dirty-CPU
/// handoff spin) and park directly.
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn should_skip_idle_spin(
    config_spin_ns: u64,
    now_ns: u64,
    sched_backoff_until_ns: u64,
    oversub_active: bool,
    budget_ns: u64,
    dirty_in_flight: usize,
) -> bool {
    config_spin_ns == 0
        || now_ns < sched_backoff_until_ns
        || oversub_active
        || (budget_ns == 0 && dirty_in_flight == 0)
}

/// Computes the exact idle park duration for a scheduler with no immediately runnable work.
/// Returns `None` when no timer, peer locality grace, or deferred large-block release is pending
/// (allowing an indefinite event-driven `crate::sys::thread::park()` with zero periodic polling).
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn compute_idle_park_wait(
    now_ms: u64,
    next_timer_ms: Option<u64>,
    min_grace_ns: Option<u64>,
    release_heap_blocks_at: Option<u64>,
) -> Option<Duration> {
    let mut wait = next_timer_ms.map(|d| Duration::from_millis(d.saturating_sub(now_ms)));
    if let Some(left) = min_grace_ns {
        let grace_wait = Duration::from_nanos(left.saturating_add(1_000));
        wait = Some(wait.map_or(grace_wait, |w| w.min(grace_wait)));
    }
    if let Some(release_at) = release_heap_blocks_at {
        let rel_wait = Duration::from_millis(release_at.saturating_sub(now_ms).max(1));
        wait = Some(wait.map_or(rel_wait, |w| w.min(rel_wait)));
    }
    wait
}

impl Scheduler {
    fn new(id: usize) -> Self {
        Scheduler {
            id,
            rq: Mutex::new(RunQueues::default()),
            len: AtomicUsize::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            urgent: AtomicUsize::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            sleeping: AtomicBool::new(false),
            #[cfg(not(target_arch = "wasm32"))]
            netpoller: AtomicBool::new(false),
            #[cfg(not(target_arch = "wasm32"))]
            spin_handoff: AtomicBool::new(false),
            #[cfg(not(target_arch = "wasm32"))]
            running: AtomicBool::new(false),
            #[cfg(not(target_arch = "wasm32"))]
            last_push_ns: AtomicU64::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            spin_backoff_until_ns: AtomicU64::new(0),
            #[cfg(all(test, not(target_arch = "wasm32")))]
            spin_loop_entries: AtomicUsize::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            wake_sent_ns: AtomicU64::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            wake_deferred: AtomicBool::new(false),
            #[cfg(not(target_arch = "wasm32"))]
            thread: OnceLock::new(),
            timers: Mutex::new(TimerWheel::new()),
            next_timer_deadline: AtomicU64::new(NO_TIMER_DEADLINE),
            #[cfg(not(target_arch = "wasm32"))]
            firing: AtomicBool::new(false),
            context_switches: AtomicU64::new(0),
            steals: AtomicU64::new(0),
            wall_time: Default::default(),
            controls: Mutex::new(Vec::new()),
            controls_pending: AtomicBool::new(false),
        }
    }

    /// See [`make_lock`].
    fn make_locks(&self) {
        make_lock(&self.rq);
        make_lock(&self.timers);
        make_lock(&self.controls);
    }

    pub(crate) fn submit_control(&self, control: crate::scheduler_diag::Control) {
        let mut pending = self.controls.lock().unwrap_or_else(|e| e.into_inner());
        pending.push(control);
        self.controls_pending.store(true, Ordering::SeqCst);
        drop(pending);
        #[cfg(not(target_arch = "wasm32"))]
        self.wake();
    }

    fn run_controls(&self) {
        if !self.controls_pending.load(Ordering::Acquire) {
            return;
        }
        let mut pending = self.controls.lock().unwrap_or_else(|e| e.into_inner());
        let tasks = std::mem::take(&mut *pending);
        self.controls_pending.store(false, Ordering::SeqCst);
        drop(pending);
        for task in tasks {
            task.run(self);
        }
    }

    fn push(&self, pr: ProcRef) {
        let prio = pr.sh.priority.load(Ordering::Relaxed) as usize;
        if prio >= scope::PRIORITIES {
            return scope::make_ready(pr);
        }
        let mut rq = self.rq.lock().unwrap_or_else(|e| e.into_inner());
        rq.push(prio, pr);
        // Publish `last_push_ns` with `Release` before incrementing `len` (`SeqCst`) so any peer
        // observing `len == 1` in `idle_peer_state` sees the matching push timestamp.
        #[cfg(not(target_arch = "wasm32"))]
        if self.len.load(Ordering::Relaxed) == 0 && self.running.load(Ordering::Relaxed) {
            self.last_push_ns
                .store(runtime().now_ns(), Ordering::Release);
        }
        #[cfg(not(target_arch = "wasm32"))]
        if prio <= 1 {
            self.urgent.fetch_add(1, Ordering::SeqCst);
            runtime().urgent_total.fetch_add(1, Ordering::Release);
        }
        self.len.fetch_add(1, Ordering::SeqCst);
    }

    fn pop(&self) -> Option<ProcRef> {
        if self.len.load(Ordering::Relaxed) == 0 {
            return None;
        }
        let mut rq = self.rq.lock().unwrap_or_else(|e| e.into_inner());
        let (_pick, pr) = rq.pick()?;
        self.len.fetch_sub(1, Ordering::SeqCst);
        #[cfg(not(target_arch = "wasm32"))]
        if _pick <= 1 {
            self.urgent.fetch_sub(1, Ordering::SeqCst);
            runtime().urgent_total.fetch_sub(1, Ordering::Release);
        }
        Some(pr)
    }

    /// Steals from peers: `urgent_only` takes one queued max/high process; otherwise half of
    /// the victim's highest non-empty queue.
    #[cfg(not(target_arch = "wasm32"))]
    fn steal(&self, rt: &Runtime, urgent_only: bool) -> Option<ProcRef> {
        let n = rt.schedulers.len();
        for k in 1..n {
            let v = &rt.schedulers[(self.id + k) % n];
            if let Some(first) = self.steal_from(v, rt, urgent_only) {
                return Some(first);
            }
        }
        None
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn steal_from(&self, v: &Scheduler, rt: &Runtime, urgent_only: bool) -> Option<ProcRef> {
        let has = if urgent_only {
            v.urgent.load(Ordering::Relaxed) > 0
        } else {
            v.stealable(rt)
        };
        if !has {
            return None;
        }
        let Ok(mut rq) = v.rq.try_lock() else {
            return None;
        };
        let pick = (0..4).find(|&i| !rq.q[i].is_empty())?;
        if urgent_only && pick > 1 {
            return None;
        }
        let take = if urgent_only {
            1
        } else {
            rq.q[pick].len().div_ceil(2)
        };
        const STACK_STEAL_CAP: usize = 16;
        if take <= STACK_STEAL_CAP {
            let mut buf: [Option<ProcRef>; STACK_STEAL_CAP] = [const { None }; STACK_STEAL_CAP];
            let mut count = 0usize;
            for slot in buf.iter_mut().take(take) {
                if let Some(p) = rq.q[pick].pop_back() {
                    *slot = Some(p);
                    count += 1;
                } else {
                    break;
                }
            }
            v.len.fetch_sub(count, Ordering::SeqCst);
            if pick <= 1 {
                v.urgent.fetch_sub(count, Ordering::SeqCst);
                rt.urgent_total.fetch_sub(count, Ordering::Release);
            }
            drop(rq);
            self.steals.fetch_add(1, Ordering::Relaxed);
            let first = count.checked_sub(1).and_then(|i| buf[i].take());
            for slot in buf.iter_mut().take(count.saturating_sub(1)) {
                if let Some(p) = slot.take() {
                    self.push(p);
                }
            }
            return first;
        }
        let mut stolen: Vec<ProcRef> = Vec::with_capacity(take);
        for _ in 0..take {
            if let Some(p) = rq.q[pick].pop_back() {
                stolen.push(p);
            }
        }
        v.len.fetch_sub(stolen.len(), Ordering::SeqCst);
        if pick <= 1 {
            v.urgent.fetch_sub(stolen.len(), Ordering::SeqCst);
            rt.urgent_total.fetch_sub(stolen.len(), Ordering::Release);
        }
        drop(rq);
        self.steals.fetch_add(1, Ordering::Relaxed);
        let first = stolen.pop();
        for p in stolen {
            self.push(p);
        }
        first
    }

    /// Whether an idle peer may steal from this queue: a backlog (two or more), or a lone
    /// process that its own (busy) scheduler has not picked up within [`STEAL_GRACE_NS`] or
    /// that sits on a scheduler not running anything (parked or about to pop it).
    #[inline]
    #[cfg(not(target_arch = "wasm32"))]
    fn stealable(&self, rt: &Runtime) -> bool {
        match self.len.load(Ordering::Relaxed) {
            0 => false,
            // Queued max/high work is never held back by the locality grace.
            _ if self.urgent.load(Ordering::Relaxed) > 0 => true,
            1 => {
                !self.running.load(Ordering::Relaxed)
                    || rt
                        .now_ns()
                        .saturating_sub(self.last_push_ns.load(Ordering::Relaxed))
                        >= STEAL_GRACE_NS
            }
            _ => true,
        }
    }

    /// Timestamp-reusing variant of [`Self::stealable`] for [`Self::spin_for_work`], avoiding
    /// per-peer `clock_gettime` vDSO calls on every spin iteration.
    #[inline]
    #[cfg(not(target_arch = "wasm32"))]
    fn stealable_at(&self, now_ns: u64) -> bool {
        match self.len.load(Ordering::Relaxed) {
            0 => false,
            _ if self.urgent.load(Ordering::Relaxed) > 0 => true,
            1 => {
                !self.running.load(Ordering::Relaxed)
                    || now_ns.saturating_sub(self.last_push_ns.load(Ordering::Relaxed))
                        >= STEAL_GRACE_NS
            }
            _ => true,
        }
    }

    /// Single-snapshot classification of local + peer work before parking. Using one `now_ns`
    /// and `SeqCst` loads guarantees a peer with `len > 0` can never slip between a
    /// `work_available` check and a separate `grace_left` check into an indefinite `park()`.
    #[cfg(not(target_arch = "wasm32"))]
    fn idle_peer_state(&self, rt: &Runtime, now_ns: u64) -> IdlePeerState {
        if self.len.load(Ordering::SeqCst) > 0 || self.controls_pending.load(Ordering::SeqCst) {
            return IdlePeerState::WorkAvailable;
        }
        let mut min_grace: Option<u64> = None;
        for s in &rt.schedulers {
            if std::ptr::eq(s, self) {
                continue;
            }
            let len = s.len.load(Ordering::SeqCst);
            if len == 0 {
                continue;
            }
            match classify_peer(
                len,
                s.urgent.load(Ordering::SeqCst),
                s.running.load(Ordering::SeqCst),
                s.last_push_ns.load(Ordering::Acquire),
                now_ns,
            ) {
                IdlePeerState::WorkAvailable => return IdlePeerState::WorkAvailable,
                IdlePeerState::Grace(left) => {
                    min_grace = Some(min_grace.map_or(left, |cur| cur.min(left)));
                }
                IdlePeerState::Idle => {}
            }
        }
        match min_grace {
            Some(left) => IdlePeerState::Grace(left),
            None => IdlePeerState::Idle,
        }
    }

    /// Work this scheduler could run now: its own queue or stealable work on a peer.
    #[cfg(not(target_arch = "wasm32"))]
    fn work_available(&self, rt: &Runtime) -> bool {
        if self.len.load(Ordering::SeqCst) > 0 || self.controls_pending.load(Ordering::SeqCst) {
            return true;
        }
        rt.schedulers
            .iter()
            .any(|s| !std::ptr::eq(s, self) && s.stealable(rt))
    }

    #[inline]
    #[cfg(not(target_arch = "wasm32"))]
    fn work_available_at(&self, rt: &Runtime, now_ns: u64) -> bool {
        if self.len.load(Ordering::Acquire) > 0 || self.controls_pending.load(Ordering::Acquire) {
            return true;
        }
        rt.schedulers
            .iter()
            .any(|s| !std::ptr::eq(s, self) && s.stealable_at(now_ns))
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn wake(&self) -> bool {
        // Claim the sleeping -> awake transition once so concurrent enqueues do not issue
        // redundant futex(FUTEX_WAKE) syscalls for the same parked scheduler.
        if self
            .sleeping
            .compare_exchange(true, false, Ordering::SeqCst, Ordering::Relaxed)
            .is_ok()
        {
            let rt = runtime();
            rt.sleepers.fetch_sub(1, Ordering::SeqCst);
            self.wake_sent_ns.store(rt.now_ns(), Ordering::Relaxed);
            if self.netpoller.load(Ordering::SeqCst) {
                crate::io_poller::break_netpoll();
            } else if let Some(t) = self.thread.get() {
                t.unpark();
            }
            return true;
        }
        false
    }

    /// Like [`Scheduler::wake`], but the woken scheduler inherits a spinner slot the caller
    /// already counted in `Runtime::spinners`. The flag is published before the unpark, so the
    /// thread observes it on its next pass through the loop at the latest.
    #[cfg(not(target_arch = "wasm32"))]
    fn wake_as_spinner(&self) -> bool {
        if self
            .sleeping
            .compare_exchange(true, false, Ordering::SeqCst, Ordering::Relaxed)
            .is_ok()
        {
            let rt = runtime();
            rt.sleepers.fetch_sub(1, Ordering::SeqCst);
            self.spin_handoff.store(true, Ordering::SeqCst);
            self.wake_sent_ns.store(rt.now_ns(), Ordering::Relaxed);
            if self.netpoller.load(Ordering::SeqCst) {
                crate::io_poller::break_netpoll();
            } else if let Some(t) = self.thread.get() {
                t.unpark();
            }
            return true;
        }
        false
    }

    #[inline]
    fn publish_next_deadline(&self, wheel: &TimerWheel) {
        let next = wheel
            .next_deadline()
            .map(|d| d.min(NO_TIMER_DEADLINE - 1))
            .unwrap_or(NO_TIMER_DEADLINE);
        self.next_timer_deadline.store(next, Ordering::SeqCst);
    }

    #[inline]
    fn lock_timers(&self) -> TimersGuard<'_> {
        TimersGuard {
            sched: self,
            wheel: self.timers.lock().unwrap_or_else(|e| e.into_inner()),
        }
    }

    /// Arms a `receive ... after` timer; returns its wheel node for [`Self::remove_recv_timer`].
    pub fn add_recv_timer(&self, deadline: u64, pid: u64, gen: u64) -> usize {
        let mut wheel = self.lock_timers();
        let node = wheel.insert(Timer {
            deadline,
            kind: TimerKind::Recv { pid, gen },
        });
        drop(wheel);
        #[cfg(not(target_arch = "wasm32"))]
        if SCHED_ID.with(|s| s.get()) != self.id {
            self.wake();
        }
        node
    }

    /// Removes a `receive ... after` timer whose wait ended before it fired. Leaving it until
    /// its deadline would keep one wheel node per wait ended within the timeout.
    fn remove_recv_timer(&self, node: usize, pid: u64, gen: u64) {
        let mut wheel = self.lock_timers();
        let removed = wheel.cancel_recv(node, pid, gen);
        drop(wheel);
        drop(removed);
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn add_idle_heap_timer(&self, deadline: u64, pid: u64) {
        let mut wheel = self.lock_timers();
        wheel.insert(Timer {
            deadline,
            kind: TimerKind::IdleHeap { pid },
        });
        drop(wheel);
        if SCHED_ID.with(|s| s.get()) != self.id {
            self.wake();
        }
    }

    fn add_send_timer(&self, scope: ScopeRef, deadline: u64, tref: u64, dest: Eterm, msg: OwnedTerm) {
        let mut wheel = self.lock_timers();
        let node = wheel.insert(Timer {
            deadline,
            kind: TimerKind::Send { msg, scope: scope.stay().map(SendTimer::new), tref, dest },
        });
        // Publish the ref before releasing the wheel to the expiry path.
        scope
            .timer_refs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(
                tref,
                TimerRef {
                    deadline,
                    dest,
                    scheduler: self.id,
                    node,
                },
            );
        drop(wheel);
        #[cfg(not(target_arch = "wasm32"))]
        self.wake();
    }

    fn remove_send_timer(&self, node: usize, tref: u64) {
        let mut wheel = self.lock_timers();
        let removed = wheel.cancel(node, tref);
        drop(wheel);
        drop(removed);
    }

    /// Fires at most `limit` due timers, earliest first; the number fired. The rest stay due
    /// and `next_timer_deadline` (republished as the wheel lock drops, `TimersGuard`) stays
    /// at or before now, so the next call fires them: on native the scheduler loop calls this
    /// every iteration and does not park while a deadline has passed; on Wasm the step charges
    /// what fired to its budget (`TIMER_FIRE_REDS`).
    fn run_timers(&self, rt: &Runtime, limit: usize) -> usize {
        let next = self.next_timer_deadline.load(Ordering::Relaxed);
        if next == NO_TIMER_DEADLINE {
            return 0;
        }
        let now = rt.now_ms();
        if now < next {
            return 0;
        }
        let mut fired = Vec::new();
        let mut wheel = self.lock_timers();
        wheel.advance(now, limit, &mut fired);
        let count = fired.len();
        #[cfg(not(target_arch = "wasm32"))]
        if count != 0 {
            self.firing.store(true, Ordering::SeqCst);
        }
        drop(wheel);
        for t in fired {
            match t.kind {
                TimerKind::Recv { pid, gen } => {
                    let fire = |c: &ProcRef| {
                        let waits = c.sh.wait_gen.load(Ordering::SeqCst) == gen;
                        if waits {
                            c.sh.timed_out.store(gen, Ordering::SeqCst);
                            wake_process(c);
                        }
                        waits
                    };
                    let fired = match lookup(pid) {
                        Some(c) => fire(&c),
                        None => scope::with_process(pid, fire).unwrap_or(false),
                    };
                    // Kept as a defence: the wait ended after this timer left the wheel.
                    if !fired {
                        STALE_RECV_TIMERS.fetch_add(1, Ordering::Relaxed);
                    }
                }
                #[cfg(not(target_arch = "wasm32"))]
                TimerKind::IdleHeap { pid } => {
                    if let Some(pr) = lookup(pid) {
                        self.collect_waiting_heap(pr, now);
                    }
                }
                TimerKind::Send { msg, scope: set_in, tref, dest } => {
                    let scope = set_in.as_ref().map_or(rt.root(), |owner| *owner.0);
                    // The message is freed in its scope, whether it is delivered or not.
                    let _in = scope::enter(scope);
                    let live = scope
                        .timer_refs
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .remove(&tref)
                        .is_some();
                    if live {
                        deliver_owned(dest, msg);
                    } else {
                        drop(msg);
                    }
                }
            }
        }
        #[cfg(not(target_arch = "wasm32"))]
        if count != 0 {
            self.firing.store(false, Ordering::SeqCst);
        }
        count
    }

    /// Whether a timer is due, its deadline at or before now: a call of [`Self::run_timers`]
    /// stopped at its limit, or the clock has reached a deadline not fired yet.
    #[cfg(target_arch = "wasm32")]
    pub(crate) fn timers_due(&self, rt: &Runtime) -> bool {
        let next = self.next_timer_deadline.load(Ordering::Relaxed);
        next != NO_TIMER_DEADLINE && next <= rt.now_ms()
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn collect_waiting_heap(&self, pr: ProcRef, now: u64) {
        let deadline = pr.sh.idle_heap_deadline.load(Ordering::Acquire);
        if deadline == 0 {
            return;
        }
        if deadline > now {
            self.add_idle_heap_timer(deadline, pr.sh.id);
            return;
        }
        // Claim the process without resuming its BEAM stack. A signal racing the
        // claim is either already queued with a runnable process or seen by park_process.
        if pr.sh.state.compare_exchange(
            ST_WAITING, ST_RUNNING, Ordering::SeqCst, Ordering::SeqCst,
        ).is_err() {
            // Let an active process arm a new timer at its next park. If it already
            // updated the deadline while this timer was armed, retain that appointment.
            if let Err(next) = pr.sh.idle_heap_deadline.compare_exchange(
                deadline, 0, Ordering::AcqRel, Ordering::Acquire,
            ) {
                self.add_idle_heap_timer(next, pr.sh.id);
            }
            return;
        }

        // SAFETY: the successful state transition grants exclusive process access.
        let p = unsafe { pr.proc_mut() };
        let timer = p.recv_timer;
        let latest = pr.sh.idle_heap_deadline.load(Ordering::Acquire);
        if latest > now {
            self.add_idle_heap_timer(latest, pr.sh.id);
        } else {
            pr.sh.idle_heap_deadline.store(0, Ordering::Release);
            if (timer.is_none() || p.recv_timer_deadline > now)
                && pr.sh.inbound.is_empty()
                && crate::gc::idle_heap_gc_candidate(p)
            {
                crate::gc::collect_idle_heap(p);
                if p.gc.is_some() {
                    return collecting(pr);
                }
            }
        }
        park_process(pr, false, timer);
    }

    fn next_timer(&self) -> Option<u64> {
        // `SeqCst` pairs with `sleeping.store(true, SeqCst)` before parking and
        // `publish_next_deadline(&wheel); wake()` on timer insertion (Dekker pair).
        let d = self.next_timer_deadline.load(Ordering::SeqCst);
        (d != NO_TIMER_DEADLINE).then_some(d)
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn run_loop(&self) {
        crate::os_signals::block_on_scheduler().expect("block scheduler signals");
        // Publish thread handle before any `sleeping = true` / `park()` so an early wake can
        // never race with the spawning thread's `OnceLock::set`.
        let _ = self.thread.set(crate::sys::thread::current());
        SCHED_ID.with(|s| s.set(self.id));
        scope::rest_in(runtime().root());
        crate::nif::set_thread_type(crate::nif::ffi::ERL_NIF_THR_NORMAL_SCHEDULER);
        let mut mfa_cache = Box::new(crate::exports::fast_mfa::Cache::new());
        let mfa_cache_ptr = &raw mut *mfa_cache;
        let rt = runtime();
        let mut idle_parked = false;
        // Holds one `Runtime::spinners` slot: from entering the busy-wait window (or being
        // woken by `wake_spinner`) until it finds work, starts to yield its CPU, or gives up and
        // parks.
        let mut spinning = false;
        let mut spin_deadline_ns = 0u64;
        let mut spin_misses = 0u8;
        let mut release_heap_blocks_at = None;
        let mut poll_tick = 0u32;
        loop {
            if self.spin_handoff.load(Ordering::Acquire)
                && self.spin_handoff.swap(false, Ordering::SeqCst)
            {
                if spinning {
                    // A late hand-off while already spinning: give the extra slot back.
                    rt.spinners.fetch_sub(1, Ordering::SeqCst);
                }
                spinning = true;
                spin_deadline_ns = 0;
                idle_parked = false;
            }
            pterm::reap(rt.root());
            self.run_controls();
            self.run_timers(rt, TIMERS_PER_RUN);
            // When all schedulers are busy (no idle netpoller blocked in `epoll_wait`/
            // `kevent`), periodically poll ready I/O non-blockingly so CPU-saturated
            // workloads (e.g. `4b HoL`) never starve network readiness.
            poll_tick = poll_tick.wrapping_add(1);
            if poll_tick & 15 == 0 && crate::io_poller::needs_busy_poll() {
                crate::io_poller::poll_nonblocking(self.id);
            }
            // Urgent work queued on a busy peer beats our own normal/low work.
            let mut next = None;
            if self.urgent.load(Ordering::Relaxed) == 0
                && rt.urgent_total.load(Ordering::Acquire) > 0
            {
                next = self.steal(rt, true);
            }
            if next.is_none() {
                next = self.pop();
            }
            if next.is_none() {
                next = self.steal(rt, false);
            }
            if next.is_none() && crate::io_poller::poll_nonblocking(self.id) {
                next = self.pop();
            }
            if let Some(pr) = next {
                if spinning {
                    spinning = false;
                    spin_deadline_ns = 0;
                    self.stop_spinning(rt);
                }
                // Under oversubscription compaction, `enqueue()` sets `wake_deferred` only when
                // it actually suppressed a local peer wakeup. Re-check backlog age only in that
                // case so quiet/recovered runtimes pay zero clock or `wake_spinner` overhead here.
                if self.wake_deferred.load(Ordering::Relaxed) {
                    let rem = self.len.load(Ordering::Relaxed);
                    if rem == 0 {
                        self.wake_deferred.store(false, Ordering::Relaxed);
                    } else {
                        let now = rt.now_ns();
                        if should_wake_peer_for_local_backlog(
                            rem + 1,
                            rt.oversub.is_active(now),
                            now,
                            self.last_push_ns.load(Ordering::Relaxed),
                        ) {
                            self.wake_deferred.store(false, Ordering::Relaxed);
                            wake_spinner(rt);
                        }
                    }
                }
                // Busy until the queue drains: a lone process this scheduler just woke stays
                // here (warm caches) instead of being stolen mid-hop, see `stealable`.
                self.running.store(true, Ordering::Relaxed);
                idle_parked = false;
                release_heap_blocks_at = None;
                self.wall_time.begin();
                self.run(pr, mfa_cache_ptr);
                self.wall_time.end();
                continue;
            }
            self.running.store(false, Ordering::SeqCst);
            // Idle: busy-wait for a short window (bounded number of concurrent spinners) so
            // that a wake-up arriving within it costs no OS futex wake / C-state exit, then
            // park until work or the next timer (idle CPU returns to ~0%).
            // Only right after running work or when woken to spin (not after a timed-out park):
            // a long-idle scheduler that wakes for its periodic timer check goes straight back
            // to sleep. A scheduler that gives up spinning has released its slot before the
            // `sleepers`/`work_available` re-check below (Dekker pair with `wake_spinner`).
            if spinning || !idle_parked {
                let budget_ns = effective_spin_budget_ns(rt.config.spin_ns, spin_misses);
                match self.spin_for_work_budget(rt, &mut spinning, &mut spin_deadline_ns, budget_ns)
                {
                    SpinOutcome::FoundWork => {
                        spin_misses = 0;
                        continue;
                    }
                    SpinOutcome::TimedOut => {
                        spin_misses = spin_misses.saturating_add(1).min(SPIN_MISS_CUTOFF);
                    }
                    SpinOutcome::Skipped => {}
                }
            }
            // Clear any stale wakeup timestamp before publishing `sleeping = true` so only a
            // wake issued for this sleep cycle can contribute to oversubscription detection.
            self.wake_sent_ns.store(0, Ordering::Relaxed);
            // In Go-`netpoll` integrated mode, at most one idle scheduler claims the netpoller
            // role and sleeps directly inside `epoll_wait`/`kevent` instead of `thread::park`.
            // Publish `netpoller = true` BEFORE `sleeping = true` (`SeqCst`) so any racing
            // `wake()` that claims `sleeping: true -> false` knows to call `break_netpoll()`.
            let mut as_netpoller = crate::io_poller::try_claim_netpoller();
            if as_netpoller {
                self.netpoller.store(true, Ordering::SeqCst);
            }
            // Increment `sleepers` before publishing `sleeping = true` so a racing `wake()`
            // claiming `true -> false` can never underflow `rt.sleepers`. Both are `SeqCst`
            // before re-checking `work_available(rt)` (Dekker pair with `push()`/`wake()`).
            rt.sleepers.fetch_add(1, Ordering::SeqCst);
            self.sleeping.store(true, Ordering::SeqCst);
            let now_ns = rt.now_ns();
            let mut did_park = false;
            let mut wake_at_ns = 0u64;
            match self.idle_peer_state(rt, now_ns) {
                IdlePeerState::WorkAvailable => {}
                peer_state @ (IdlePeerState::Grace(_) | IdlePeerState::Idle) => {
                    let min_grace_ns = match peer_state {
                        IdlePeerState::Grace(left) => Some(left),
                        IdlePeerState::Idle => None,
                        IdlePeerState::WorkAvailable => unreachable!(),
                    };
                    let now = rt.now_ms();
                    let next_timer_ms = self.next_timer();
                    let mut wait = compute_idle_park_wait(now, next_timer_ms, min_grace_ns, None);
                    if wait != Some(Duration::ZERO) {
                        if let Some(release_at) = release_heap_blocks_at {
                            if now >= release_at {
                                heap::release_idle_large_blocks();
                                release_heap_blocks_at = heap::has_idle_large_blocks()
                                    .then_some(now + heap::LARGE_BLOCK_IDLE_MS);
                            }
                        } else if heap::has_idle_large_blocks() {
                            release_heap_blocks_at = Some(now + heap::LARGE_BLOCK_IDLE_MS);
                        }
                        wait = compute_idle_park_wait(
                            now,
                            next_timer_ms,
                            min_grace_ns,
                            release_heap_blocks_at,
                        );
                        match wait {
                            Some(d) if d.is_zero() => {}
                            other => {
                                // Re-check netpoller claim after publishing `sleeping = true`
                                // so if a previous netpoller released its claim (or `POLLERS`
                                // just initialized), we never fall into an unbounded
                                // `thread::park()` with no netpoller watching sockets/timers.
                                if !as_netpoller && crate::io_poller::try_claim_netpoller() {
                                    self.netpoller.store(true, Ordering::SeqCst);
                                    if !self.sleeping.load(Ordering::SeqCst) {
                                        // A racing `wake()` already cleared `sleeping` and
                                        // called `unpark()` before seeing `netpoller = true`.
                                        self.netpoller.store(false, Ordering::SeqCst);
                                        crate::io_poller::release_netpoller();
                                    } else {
                                        as_netpoller = true;
                                    }
                                }
                                if as_netpoller {
                                    crate::io_poller::poll_blocking(other, || {
                                        // Record wakeup time right when `epoll_wait`/`kevent`
                                        // returns, before `poll_blocking` delivers ready I/O
                                        // callbacks, so socket delivery time is never charged as
                                        // OS scheduler wakeup latency.
                                        wake_at_ns = rt.now_ns();
                                        if self.sleeping.swap(false, Ordering::SeqCst) {
                                            rt.sleepers.fetch_sub(1, Ordering::SeqCst);
                                        }
                                        self.netpoller.store(false, Ordering::SeqCst);
                                        crate::io_poller::release_netpoller();
                                    });
                                    as_netpoller = false;
                                    did_park = true;
                                    idle_parked = true;
                                } else if self.sleeping.load(Ordering::SeqCst) {
                                    match other {
                                        Some(d) => crate::sys::thread::park_timeout(d),
                                        None => crate::sys::thread::park(),
                                    }
                                    did_park = true;
                                    idle_parked = true;
                                }
                            }
                        }
                    }
                }
            }
            if self.sleeping.swap(false, Ordering::SeqCst) {
                rt.sleepers.fetch_sub(1, Ordering::SeqCst);
            }
            if as_netpoller {
                self.netpoller.store(false, Ordering::SeqCst);
                crate::io_poller::release_netpoller();
            }
            // Always drain `wake_sent_ns` so a `wake()` racing a skipped park (`WorkAvailable`)
            // or a timed-out park can never leak a stale timestamp into a future sleep cycle.
            let sent = self.wake_sent_ns.swap(0, Ordering::Relaxed);
            let wake_now_ns = resolve_park_wake_ns(wake_at_ns, || rt.now_ns());
            if observe_park_wakeup(
                &rt.oversub,
                did_park,
                sent,
                now_ns,
                wake_now_ns,
                rt.config.spin_ns,
            ) {
                spin_misses = 0;
            }
        }
    }

    #[cfg(test)]
    #[cfg(not(target_arch = "wasm32"))]
    fn spin_for_work(&self, rt: &Runtime, spinning: &mut bool, spin_deadline_ns: &mut u64) -> bool {
        self.spin_for_work_budget(rt, spinning, spin_deadline_ns, rt.config.spin_ns)
            == SpinOutcome::FoundWork
    }

    /// Busy-waits up to `budget_ns` for runnable work; returns `FoundWork` when some was found (the
    /// caller then still holds its spinner slot, if `spinning`, released by
    /// [`Scheduler::stop_spinning`] once it picks the work up), `TimedOut` only when a non-zero
    /// normal spin ran to its deadline without finding work, and `Skipped` when spinning was
    /// bypassed (cooldown, zero budget, spinner cap, or mid-spin OS preemption). Without a slot it
    /// first takes one, Go-style: at most half of the schedulers spin, and spinners stay fewer than
    /// half of the schedulers not parked, so an idle runtime with one busy scheduler keeps a single
    /// spinner instead of a herd. Those that yield (below) hold no slot and come on top, at most
    /// one per dirty-CPU job in flight. When a short (`<= DIRTY_SHORT_JOB_LIMIT_NS`) dirty-CPU job
    /// is actively in flight, at most `dirty_cpu.in_flight` spinners extend their wait up to
    /// `DIRTY_HANDOFF_SPIN_NS` (switching to cooperative `yield_now()`, without a slot, after
    /// `DIRTY_HANDOFF_HOT_SPIN_NS`) and exit early once `in_flight` drains past the base
    /// `budget_ns` window. If a single hot-spin step jumps by `> SPIN_PREEMPT_THRESHOLD_NS`, or a
    /// cooperative `yield_phase` step (including on the `FoundWork` hit exit) jumps by `>
    /// YIELD_CONTENTION_THRESHOLD_NS`, spinning activates the runtime-wide
    /// `SPIN_BACKOFF_COOLDOWN_NS` cooldown (and aborts spinning on miss).
    #[cfg(not(target_arch = "wasm32"))]
    fn spin_for_work_budget(
        &self,
        rt: &Runtime,
        spinning: &mut bool,
        spin_deadline_ns: &mut u64,
        budget_ns: u64,
    ) -> SpinOutcome {
        self.spin_for_work_budget_clock(rt, spinning, spin_deadline_ns, budget_ns, || rt.now_ns())
    }

    #[inline]
    #[cfg(not(target_arch = "wasm32"))]
    fn latch_spin_backoff(&self, rt: &Runtime, cur: u64) {
        self.spin_backoff_until_ns
            .store(cur + SPIN_BACKOFF_COOLDOWN_NS, Ordering::Relaxed);
        rt.oversub.note_oversubscription(cur);
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn spin_for_work_budget_clock(
        &self,
        rt: &Runtime,
        spinning: &mut bool,
        spin_deadline_ns: &mut u64,
        budget_ns: u64,
        now_fn: impl FnMut() -> u64,
    ) -> SpinOutcome {
        self.spin_for_work_budget_clock_with(
            rt,
            spinning,
            spin_deadline_ns,
            budget_ns,
            now_fn,
            |sched, rt, ts| sched.work_available_at(rt, ts),
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg(not(target_arch = "wasm32"))]
    fn spin_for_work_budget_clock_with(
        &self,
        rt: &Runtime,
        spinning: &mut bool,
        spin_deadline_ns: &mut u64,
        budget_ns: u64,
        mut now_fn: impl FnMut() -> u64,
        mut has_work: impl FnMut(&Self, &Runtime, u64) -> bool,
        forced_dirty_handoff: Option<bool>,
    ) -> SpinOutcome {
        let now = now_fn();
        let dirty_in_flight = forced_dirty_handoff
            .map_or_else(|| rt.dirty_cpu.in_flight.load(Ordering::Relaxed), usize::from);
        // Direct mid-spin OS preemption on this scheduler (`self.spin_backoff_until_ns`),
        // runtime-wide oversubscription backoff (`rt.oversub`), or `config.spin_ns == 0`
        // always skips spinning (including dirty-CPU handoff wait: waiting 350 us for a
        // dirty NIF on an oversubscribed host starves the dirty thread itself).
        // Consecutive spin-miss decay (`budget_ns == 0` on a quiet host) still permits bounded
        // `DIRTY_HANDOFF_SPIN_NS` when a short dirty-CPU job is actively in flight.
        if should_skip_idle_spin(
            rt.config.spin_ns,
            now,
            self.spin_backoff_until_ns.load(Ordering::Relaxed),
            rt.oversub.is_spin_skipped(now),
            budget_ns,
            dirty_in_flight,
        ) {
            if has_work(self, rt, now) {
                return SpinOutcome::FoundWork;
            }
            if std::mem::take(spinning) {
                *spin_deadline_ns = 0;
                rt.spinners.fetch_sub(1, Ordering::SeqCst);
            }
            return SpinOutcome::Skipped;
        }
        if !*spinning {
            let n = rt.schedulers.len();
            let max_spinners = (n / 2).max(1);
            let awake = n.saturating_sub(rt.sleepers.load(Ordering::SeqCst));
            if 2 * rt.spinners.load(Ordering::SeqCst) >= awake {
                return if has_work(self, rt, now) {
                    SpinOutcome::FoundWork
                } else {
                    SpinOutcome::Skipped
                };
            }
            if rt.spinners.fetch_add(1, Ordering::SeqCst) >= max_spinners {
                rt.spinners.fetch_sub(1, Ordering::SeqCst);
                return if has_work(self, rt, now) {
                    SpinOutcome::FoundWork
                } else {
                    SpinOutcome::Skipped
                };
            }
            *spinning = true;
            *spin_deadline_ns = now + budget_ns;
        } else if *spin_deadline_ns == 0 {
            *spin_deadline_ns = now + budget_ns;
        }
        let _dirty_handoff_guard = if forced_dirty_handoff.is_none() {
            rt.dirty_cpu.try_acquire_handoff_spinner(now)
        } else {
            None
        };
        let dirty_handoff = forced_dirty_handoff.unwrap_or_else(|| _dirty_handoff_guard.is_some());
        let base_deadline = *spin_deadline_ns;
        let deadline = if dirty_handoff {
            base_deadline.max(now + DIRTY_HANDOFF_SPIN_NS)
        } else {
            base_deadline
        };
        if now >= deadline {
            if has_work(self, rt, now) {
                return SpinOutcome::FoundWork;
            }
            *spinning = false;
            *spin_deadline_ns = 0;
            rt.spinners.fetch_sub(1, Ordering::SeqCst);
            return SpinOutcome::Skipped;
        }
        #[cfg(test)]
        self.spin_loop_entries.fetch_add(1, Ordering::Relaxed);
        let mut prev_ns = now;
        let mut iter = 0u32;
        let mut preempted = false;
        // During dirty-CPU handoff, switch from hot `spin_loop()` to cooperative `yield_now()`
        // after `DIRTY_HANDOFF_HOT_SPIN_NS` (50 us), independent of any larger custom
        // `BEAMRT_SPIN_US` so dirty waits stay cooperative.
        let hot_deadline = dirty_handoff.then_some(now + DIRTY_HANDOFF_HOT_SPIN_NS);
        let mut yield_phase = false;
        loop {
            if has_work(self, rt, prev_ns) {
                if yield_phase {
                    let cur = now_fn();
                    if cur.saturating_sub(prev_ns) > YIELD_CONTENTION_THRESHOLD_NS {
                        self.latch_spin_backoff(rt, cur);
                    }
                }
                return SpinOutcome::FoundWork;
            }
            iter = iter.wrapping_add(1);
            // Skip scheduler-side `epoll_wait(0)` while waiting on an in-flight dirty-CPU job:
            // avoids redundant syscalls during dirty-NIF loops while `beamrt-io` continues
            // polling sockets independently. Check for mid-spin OS preemption right before the
            // every-16th-iteration `poll_nonblocking` probe so preemption during hot-spin is
            // caught without falsely charging callback delivery time.
            if !dirty_handoff && iter & 15 == 0 {
                let pre_poll = now_fn();
                if pre_poll.saturating_sub(prev_ns) > SPIN_PREEMPT_THRESHOLD_NS {
                    self.latch_spin_backoff(rt, pre_poll);
                    preempted = true;
                    break;
                }
                prev_ns = pre_poll;
                if crate::io_poller::poll_nonblocking(self.id) {
                    return SpinOutcome::FoundWork;
                }
            }
            if yield_phase || iter & 3 == 0 {
                let next_d = self.next_timer_deadline.load(Ordering::Relaxed);
                if next_d != NO_TIMER_DEADLINE && next_d <= rt.now_ms() {
                    if yield_phase {
                        let cur = now_fn();
                        if cur.saturating_sub(prev_ns) > YIELD_CONTENTION_THRESHOLD_NS {
                            self.latch_spin_backoff(rt, cur);
                        }
                    }
                    return SpinOutcome::FoundWork;
                }
                let cur = now_fn();
                let step_limit = if yield_phase {
                    YIELD_CONTENTION_THRESHOLD_NS
                } else {
                    SPIN_PREEMPT_THRESHOLD_NS
                };
                if cur.saturating_sub(prev_ns) > step_limit {
                    self.latch_spin_backoff(rt, cur);
                    preempted = true;
                    break;
                }
                prev_ns = cur;
                let still_in_flight = forced_dirty_handoff
                    .map_or_else(|| rt.dirty_cpu.in_flight.load(Ordering::Relaxed), usize::from);
                if cur >= deadline
                    || (dirty_handoff && cur >= base_deadline && still_in_flight == 0)
                {
                    break;
                }
                if !yield_phase && hot_deadline.is_some_and(|h| cur >= h) {
                    yield_phase = true;
                    // `yield_now()` may keep this thread off the CPU for a whole time slice (10 ms
                    // on a loaded macOS host), and no enqueue wakes a sleeper while a slot is held.
                    if std::mem::take(spinning) {
                        *spin_deadline_ns = 0;
                        self.stop_spinning(rt);
                    }
                    // Look again before the first yield: work queued while the slot was still held
                    // woke nobody.
                    continue;
                }
            }
            if yield_phase {
                for _ in 0..32 {
                    std::hint::spin_loop();
                }
                if iter & 3 == 0 {
                    crate::sys::thread::yield_now();
                }
            } else {
                for _ in 0..32 {
                    std::hint::spin_loop();
                }
            }
        }
        if std::mem::take(spinning) {
            rt.spinners.fetch_sub(1, Ordering::SeqCst);
        }
        *spin_deadline_ns = 0;
        if !preempted && budget_ns > 0 && prev_ns >= base_deadline {
            SpinOutcome::TimedOut
        } else {
            SpinOutcome::Skipped
        }
    }

    /// Releases this scheduler's spinner slot after it found work, or before it yields its CPU
    /// while it waits for a dirty job. The last spinner to leave hands the search on (Go's
    /// `resetspinning`): if more work is still queued or stealable, it wakes one parked peer as the
    /// new spinner, so parallelism ramps up one wake at a time while there is a backlog instead of
    /// one wake per enqueue.
    #[cfg(not(target_arch = "wasm32"))]
    fn stop_spinning(&self, rt: &Runtime) {
        if rt.spinners.fetch_sub(1, Ordering::SeqCst) == 1 {
            // Pairs with an enqueue that pushes (`SeqCst` `len`) and then reads `spinners`: either
            // it sees the slot free, or the (partly weaker) loads below see its work.
            std::sync::atomic::fence(Ordering::SeqCst);
            if self.work_available(rt) {
                wake_spinner(rt);
            }
        }
    }

    /// `exit_work` is what of an exit may be done at once.
    fn prepare_slice(&self, pr: ProcRef, exit_work: usize) -> Option<ProcRef> {
        let cell: &ProcCell = &pr;
        cell.sh.state.store(ST_RUNNING, Ordering::SeqCst);
        cell.sh.home.store(self.id, Ordering::Relaxed);
        let p = unsafe { cell.proc_mut() };
        fetch_signals(p);
        if p.pending_work != 0 && p.pending_exit.is_none() && !do_pending_work(p) {
            if p.gc.is_some() {
                collecting(pr);
            } else {
                requeue(pr);
            }
            return None;
        }
        if p.pending_work & WORK_TELL != 0 && p.pending_exit.is_none() {
            // (No collection is under way, and none is begun before all is told.)
            tell_slice(pr, abi::CONTEXT_REDS);
            return None;
        }
        if p.pending_exit.is_some() && !p.ends_by_itself() {
            let r = p.pending_exit.take().expect("pending exit");
            finalize(pr, r, exit_work);
            return None;
        }
        if run_system_tasks(p) && !p.ends_by_itself() {
            if let Some(reason) = p.pending_exit.take() {
                finalize(pr, reason, exit_work);
                return None;
            }
            if p.gc.is_some() {
                collecting(pr);
                return None;
            }
        }
        if !p.suspended_by.is_empty() && p.pending_exit.is_none() {
            park_process(pr, false, None);
            return None;
        }
        // A sender whose op waits in a busy reactor host port's queue runs again once the op
        // is done (the port sent it, or closed).
        #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
        if let Some(slot) = &p.host_port_wait {
            if p.pending_exit.is_none() && crate::port::host_op_queued(slot) {
                park_process(pr, false, None);
                return None;
            }
            p.host_port_wait = None;
        }
        if p.hibernating {
            if p.mbox.is_empty() && p.pending_exit.is_none() {
                park_process(pr, false, None);
                return None;
            }
            p.hibernating = false;
        }
        Some(pr)
    }

    /// Gives `pr` one turn of at most `quantum` reductions in its scope, which the caller has
    /// entered; the reductions it cost, at least one. What a Wasm step does with every process,
    /// and a scope's runner with those of the scope ([`scope::Runner`]).
    pub(crate) fn turn(
        &self,
        pr: ProcRef,
        quantum: i64,
        #[cfg(not(target_arch = "wasm32"))] mfa_cache: *mut crate::exports::fast_mfa::Cache,
    ) -> u64 {
        let state = pr.sh.state.load(Ordering::Acquire);
        if state >= ST_EXITED {
            if state == ST_COLLECTING {
                return collect_slice(pr, quantum as u64);
            }
            if state == ST_TELLING {
                return tell_slice(pr, quantum);
            }
            let work = (quantum as u64 / EXIT_REDS_PER_WORK).clamp(1, EXIT_WORK_PER_SLICE as u64);
            let used = finalize_slice(pr, work as usize) as u64;
            return used.max(1) * EXIT_REDS_PER_WORK;
        }
        // A scope's runner looks at how its first process ended before that goes on with its exit.
        const EXIT_WORK: usize = 0;
        let Some(pr) = self.prepare_slice(pr, EXIT_WORK) else {
            return 1;
        };
        #[cfg(target_arch = "wasm32")]
        let quantum = crate::wasm::schedule::slice_limit(quantum);
        let p = unsafe { pr.proc_mut() };
        let budget = refill_reductions(p, quantum);
        if budget <= 0 {
            // A turn spent entirely on debt consumes scheduling credit, but
            // the work itself was already counted on the preceding switch-out.
            requeue(pr);
            return quantum as u64;
        }
        p.ctx.set_scheduler_ptr(self as *const Scheduler as *mut u8);
        p.yield_reason = Y_NONE;
        p.started = true;
        p.context_switches += 1;
        self.context_switches.fetch_add(1, Ordering::Relaxed);
        let system_monitor = crate::trace::system::schedule_in(p);
        #[cfg(target_arch = "wasm32")]
        unsafe {
            crate::wasm::run_slice(pr.ctx());
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            p.set_fast_mfa_cache(mfa_cache);
            unsafe { beamrt_ctx_switch_in(p.ctx_ptr()) };
            p.set_fast_mfa_cache(core::ptr::null_mut());
        }
        let p = unsafe { pr.proc_mut() };
        if let Some(slice) = system_monitor {
            slice.complete(p);
        }
        let used = reductions_used(p, budget).max(1);
        // An island has no NIFs (`NO_NIF_MODULES`) and may not ask for the dirty pools: a thread of
        // theirs would have the process while the runner ends the scope.
        #[cfg(not(target_arch = "wasm32"))]
        assert!(p.yield_reason != Y_DIRTY, "a process of an island for the dirty pools");
        after_switch_out(pr, false, budget, EXIT_WORK);
        used
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn run(&self, pr: ProcRef, mfa_cache: *mut crate::exports::fast_mfa::Cache) {
        let _in = scope::enter(pr.scope());
        let state = pr.sh.state.load(Ordering::Acquire);
        if state >= ST_EXITED {
            match state {
                ST_COLLECTING => _ = collect_slice(pr, EXIT_WORK_PER_SLICE as u64 * EXIT_REDS_PER_WORK),
                ST_TELLING => _ = tell_slice(pr, abi::CONTEXT_REDS),
                _ => _ = finalize_slice(pr, EXIT_WORK_PER_SLICE),
            }
            return;
        }
        let Some(pr) = self.prepare_slice(pr, EXIT_WORK_AT_ONCE) else {
            return;
        };
        let cell: &ProcCell = &pr;
        let p = unsafe { cell.proc_mut() };
        let rt = runtime();
        let mut solo_continuations = 0u8;
        let mut budget = refill_reductions(p, abi::CONTEXT_REDS);
        if budget <= 0 {
            requeue(pr);
            return;
        }
        loop {
            p.ctx.set_scheduler_ptr(self as *const Scheduler as *mut u8);
            p.yield_reason = Y_NONE;
            p.started = true;
            p.context_switches += 1;
            self.context_switches.fetch_add(1, Ordering::Relaxed);
            let system_monitor = crate::trace::system::schedule_in(p);
            p.set_fast_mfa_cache(mfa_cache);
            unsafe { beamrt_ctx_switch_in(p.ctx_ptr()) };
            #[cfg(all(test, not(target_arch = "wasm32")))]
            crate::rt_calls::happened(p.id, || crate::rt_calls::Event::SwitchedOut(p.yield_reason));
            p.set_fast_mfa_cache(core::ptr::null_mut());
            if let Some(slice) = system_monitor {
                slice.complete(p);
            }
            if p.yield_reason == Y_YIELD
                && solo_continuations < SOLO_YIELD_CONTINUE_CAP
                && p.ctx.reds_left > -abi::CONTEXT_REDS
                && self.can_continue_solo_yield(rt, cell, p)
            {
                debug_assert!(!p.hibernating);
                check_stack_overflow(p);
                account_reductions(p, budget);
                budget = refill_reductions(p, abi::CONTEXT_REDS);
                solo_continuations += 1;
                continue;
            }
            break;
        }
        after_switch_out(pr, false, budget, EXIT_WORK_AT_ONCE);
    }

    /// Returns `true` when a process that just yielded on reduction exhaustion (`Y_YIELD`) is
    /// the sole runnable work on this scheduler with no pending signals, GC, controls, due
    /// timers, or integrated netpoller busy-poll demand, so it can refill its reduction budget
    /// in place without a `run_loop` roundtrip.
    #[inline]
    #[cfg(not(target_arch = "wasm32"))]
    fn can_continue_solo_yield(&self, rt: &Runtime, cell: &ProcCell, p: &Process) -> bool {
        self.can_continue_solo_yield_inner(
            rt,
            cell,
            p,
            rt.urgent_total.load(Ordering::Relaxed) != 0,
            crate::io_poller::needs_busy_poll(),
        )
    }

    #[inline]
    #[cfg(not(target_arch = "wasm32"))]
    fn can_continue_solo_yield_inner(
        &self,
        rt: &Runtime,
        cell: &ProcCell,
        p: &Process,
        urgent_pending: bool,
        busy_poll: bool,
    ) -> bool {
        if self.len.load(Ordering::Relaxed) != 0
            || urgent_pending
            || self.controls_pending.load(Ordering::Relaxed)
            || busy_poll
            || p.gc_wanted()
            || p.pending_exit.is_some()
            || p.pending_work != 0
            || !p.suspended_by.is_empty()
            || !p.system_tasks.is_empty()
            || !cell.sh.inbound.is_empty()
            || !p.late_downs.is_empty()
        {
            return false;
        }
        let next_timer = self.next_timer_deadline.load(Ordering::Relaxed);
        next_timer == NO_TIMER_DEADLINE || rt.now_ms() < next_timer
    }
}

#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn check_stack_overflow(p: &Process) {
    if let Some(s) = &p.stack {
        if !s.sp_ok(p.switch_sp()) {
            crate::fatal::report_stack_overflow(p.id, ((s.hi - s.lo) / 1024) as u64);
            std::process::abort();
        }
    }
}

/// Discard unused credit and carry an overrun across scheduling turns.
fn refill_reductions(p: &mut Process, quantum: i64) -> i64 {
    p.ctx.reds_left = p.ctx.reds_left.min(0) + quantum;
    p.ctx.reds_left
}

fn reductions_used(p: &Process, budget: i64) -> u64 {
    if budget > p.ctx.reds_left {
        budget.abs_diff(p.ctx.reds_left)
    } else {
        0
    }
}

fn account_reductions(p: &mut Process, budget: i64) {
    p.reductions = p.reductions.saturating_add(reductions_used(p, budget));
}

/// The process tells what it was asked (`process_request::tell`), a turn of it. Until that is done it does nothing
/// else: it is `ST_TELLING`, and takes no signal. The reductions the turn cost.
#[cold]
#[inline(never)]
fn tell_slice(pr: ProcRef, quantum: i64) -> u64 {
    pr.sh.state.store(ST_RUNNING, Ordering::SeqCst);
    let p = unsafe { pr.proc_mut() };
    let most = copy::work_of(quantum);
    let mut budget = most;
    if crate::process_request::tell(p, &mut budget) {
        requeue(pr);
    } else {
        pr.sh.state.store(ST_TELLING, Ordering::SeqCst);
        enqueue(pr);
    }
    copy::reductions_of(most - budget)
}

fn requeue(pr: ProcRef) {
    pr.sh.state.store(ST_RUNNABLE, Ordering::SeqCst);
    enqueue(pr);
}

/// Has `pr` take its next turns for the steps of the collection that has begun.
#[cold]
fn collecting(pr: ProcRef) {
    pr.sh.state.store(ST_COLLECTING, Ordering::SeqCst);
    enqueue(pr);
}

/// A turn of a process that is collecting: at most `reds` reductions; those it cost, at least one.
#[cold]
#[inline(never)]
fn collect_slice(pr: ProcRef, reds: u64) -> u64 {
    // SAFETY: the process came out of a run queue, so its turn is this thread's.
    let p = unsafe { pr.proc_mut() };
    let mut gc = p.gc.take().expect("a collecting process has a collection");
    let mut turn = crate::gc::steps::Turn::new(reds);
    // Its signals wait until the collection is done, but not one that kills it, and the end of its
    // scope has marked it. Rust frames are left first, which need the heap whole.
    let killed = p.shared().killed.load(Ordering::SeqCst);
    let given_up = gc.is_given_up() || (killed || p.pending_exit.is_some()) && !p.ends_by_itself();
    let done = if given_up { gc.abandon(p, &mut turn) } else { gc.step(p, &mut turn) };
    if done && given_up && p.pending_exit.is_none() {
        fetch_signals_of_killed(p);
    }
    let used = turn.used();
    p.reductions = p.reductions.saturating_add(used);
    if done {
        // `prepare_slice` goes on from here, also with a process that is to wait or to end.
        requeue(pr);
    } else {
        p.gc = Some(gc);
        enqueue(pr);
    }
    used
}

/// Does what `Process::pending_work` asks for; `false` if it takes more turns.
#[cold]
#[inline(never)]
fn do_pending_work(p: &mut Process) -> bool {
    #[cfg(not(target_arch = "wasm32"))]
    if p.resume_fn() == finish_call as *const () as usize {
        p.set_resume_fn(p.finishing);
    }
    if p.pending_work & WORK_COPY_CLEANUP != 0 && !p.scope.is_ending() {
        let mut work = EXIT_WORK_PER_SLICE;
        if !p.drain_copy_cleanup(&mut work) {
            return false;
        }
    }
    if p.pending_work & WORK_LITERAL_SWEEP != 0 {
        crate::gc::sweep_at_suspend(p);
    }
    if p.pending_work & WORK_COLLECT != 0 {
        let collected = crate::gc::collect_at_suspend(p, false);
        #[cfg(target_arch = "wasm32")]
        let _ = collected; // `wasm::resume_compiled` looks for the request itself.
        #[cfg(not(target_arch = "wasm32"))]
        if collected == crate::gc::Collected::Later && p.resume_fn() != 0 {
            p.finishing = p.resume_fn();
            p.set_resume_fn(finish_call as *const () as usize);
        }
    }
    p.gc.is_none()
}

/// Resumes a call that was suspended, as `resume_fn` would have been, for a process that is to be
/// collected: as soon as the call returns, not after as many more as the turn allows.
#[cfg(not(target_arch = "wasm32"))]
extern "C" fn finish_call(ctx: *mut ProcessCtx, a: u64, b: u64, c: u64) -> u64 {
    // SAFETY: called in the place of a helper of this signature, for the running process. No
    // reference to it is held across the call, which may suspend and never come back here.
    unsafe {
        let p = from_ctx(ctx);
        let call = p.finishing;
        p.set_resume_fn(call);
        let call = core::mem::transmute::<usize, extern "C" fn(*mut ProcessCtx, u64, u64, u64) -> u64>(call);
        let result = call(ctx, a, b, c);
        let p = from_ctx(ctx);
        p.ctx.reds_left = p.ctx.reds_left.min(0);
        result
    }
}

/// Runs the system tasks the process has taken from its signals (`garbage_collect/2`), unless it is inside a trap, a dirty
/// call or a NIF: they stay for when it next runs, or waits. A call that waits for another process's answer is no such
/// trap: that process may be waiting for this one's (two that collect each other). The collection itself is then left for
/// after the answer, a task in the queue again. Whether there were any to run; one may have ended the process.
#[inline]
fn run_system_tasks(p: &mut Process) -> bool {
    !p.system_tasks.is_empty() && run_waiting_tasks(p)
}

#[cold]
#[inline(never)]
fn run_waiting_tasks(p: &mut Process) -> bool {
    let trapped = p.trap.as_ref().is_some_and(|trap| !crate::process_request::waits_for_answer(trap));
    if p.pending_exit.is_some() || trapped || p.dirty.is_some() || p.nif_call.is_some() || p.gc.is_some() {
        return false;
    }
    let mut tasks = std::mem::take(&mut p.system_tasks).into_iter();
    while p.gc.is_none() {
        let Some(task) = tasks.next() else { break };
        task.run(Some(p));
    }
    // One has begun a collection, and left its answer for when that is done. So are the others.
    p.system_tasks.extend(tasks);
    true
}

/// Handles a process that just switched out (normal or dirty scheduler).
fn after_switch_out(pr: ProcRef, on_dirty: bool, budget: i64, exit_work: usize) {
    let p = unsafe { pr.proc_mut() };
    #[cfg(not(target_arch = "wasm32"))]
    check_stack_overflow(p);
    account_reductions(p, budget);
    send_late_downs(p);
    match p.yield_reason {
        Y_EXIT => {
            let (reason, long) = exit_reason_at_exit(p);
            let ending = begin_exit(&pr, reason, long);
            finalize_with(pr, ending, exit_work);
        }
        Y_WAIT => {
            if p.hibernating {
                p.heap.last_live = 0;
                let _ = crate::gc::collect_at_suspend(p, true);
            }
            // `receive` has taken the signals, the request for a sweep among them: with an empty queue nothing
            // would bring the process back to `prepare_slice`, and what it borrowed would stay for as long as it waits.
            // (Inside a trap, a dirty call or a NIF nothing can be swept: the flag stays, for when it next runs.)
            if p.pending_work != 0 && p.pending_exit.is_none() {
                if p.pending_work & (WORK_COPY_CLEANUP | WORK_TELL) != 0 {
                    requeue(pr);
                    return;
                }
                if p.pending_work & WORK_LITERAL_SWEEP != 0 {
                    crate::gc::sweep_at_suspend(p);
                }
                if p.pending_work & WORK_COLLECT != 0 {
                    let _ = crate::gc::collect_at_suspend(p, false);
                }
            }
            // Nor would anything bring it back for a system task that `receive` took, or that came while a call was
            // suspended which has returned since: whoever asked for it would wait for the answer for ever.
            run_system_tasks(p);
            if p.gc.is_some() {
                return collecting(pr);
            }
            let timer = p.recv_timer;
            let exiting = p.pending_exit.is_some();
            #[cfg(not(target_arch = "wasm32"))]
            if !on_dirty && !exiting && crate::gc::idle_heap_gc_candidate(p) {
                if p.scope.island.is_some() {
                    // Its turns are the runner's, which no timer interrupts: now, then.
                    crate::gc::collect_idle_heap(p);
                    if p.gc.is_some() {
                        return collecting(pr);
                    }
                    return park_process(pr, false, timer);
                }
                let deadline = runtime().now_ms() + IDLE_HEAP_DELAY_MS;
                // Waiting again can extend an armed timer without adding a duplicate.
                if pr.sh.idle_heap_deadline.swap(deadline, Ordering::AcqRel) == 0 {
                    current_scheduler(p).add_idle_heap_timer(deadline, p.id);
                }
            }
            #[cfg(target_arch = "wasm32")]
            if !exiting {
                if crate::gc::idle_heap_gc_candidate(p) {
                    crate::gc::collect_idle_heap(p);
                } else if p.gc_wanted() {
                    let _ = crate::gc::collect_at_suspend(p, false);
                }
                if p.gc.is_some() {
                    return collecting(pr);
                }
            }
            #[cfg(target_arch = "wasm32")]
            let exiting = p.pending_exit.is_some();
            park_process(pr, exiting, timer);
        }
        Y_HIBERNATE => {
            reset_hibernating_process(p);
            run_system_tasks(p);
            if p.gc.is_some() {
                return collecting(pr);
            }
            let runnable = !p.mbox.is_empty()
                || p.pending_exit.is_some() || p.pending_work & (WORK_COPY_CLEANUP | WORK_TELL) != 0;
            park_process(pr, runnable, None);
        }
        #[cfg(not(target_arch = "wasm32"))]
        Y_DIRTY => {
            let io = p.dirty.as_ref().is_some_and(|call| call.io);
            enqueue_dirty_process(pr, io);
        }
        Y_COLLECT => match crate::gc::collect_or_begin(p, false) {
            crate::gc::Collected::Begun => collecting(pr),
            _ => requeue(pr),
        },
        _ => {
            // Y_YIELD, Y_DIRTY_DONE, Y_NONE: runnable again.
            // Runtime helpers (map updates, BIFs) allocate in the overflow fragment once the
            // young heap is full and only lower `heap_limit`, so a loop whose compiled code
            // never allocates itself would never reach `beamrt_gc_alloc`: its garbage would
            // pile up for the whole loop. A reduction yield is a mapped safepoint, so collect
            // there when the heap asks for it (ERTS likewise collects at schedule-out).
            if !on_dirty && p.yield_reason == Y_YIELD {
                let collect = p.gc_wanted();
                #[cfg(target_arch = "wasm32")]
                let collect = collect || crate::wasm::stress_gc();
                if collect && crate::gc::collect_at_suspend(p, false) == crate::gc::Collected::Begun {
                    return collecting(pr);
                }
            }
            requeue(pr);
        }
    }
}

fn park_process(pr: ProcRef, runnable: bool, timer: Option<u64>) {
    if runnable {
        requeue(pr);
        return;
    }
    let shared = &pr.sh;
    // From here until the exchange below a process that a timer or a signal has woken already is
    // `ST_WAITING`: `user_state` tells it by the same two conditions.
    shared.state.store(ST_WAITING, Ordering::SeqCst);
    let fired = timer.is_some_and(|g| shared.timed_out.load(Ordering::SeqCst) == g);
    if (fired || !shared.inbound.is_empty())
        && shared
            .state
            .compare_exchange(ST_WAITING, ST_RUNNABLE, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
    {
        enqueue(pr);
    }
}

fn reset_hibernating_process(p: &mut Process) {
    #[cfg(not(target_arch = "wasm32"))]
    let Entry::Compiled(entry) = p.entry else {
        unreachable!("a native process cannot hibernate");
    };
    #[cfg(not(target_arch = "wasm32"))]
    {
        let ctx = p.ctx_ptr();
        let before = p.stack_window();
        if let Some(stack) = &p.stack {
            // The process has switched out and does not resume the abandoned stack.
            let sp = unsafe { asm_ctx::init_stack(stack, ctx, entry) };
            p.ctx.set_stack_limit(((stack.hi & !15) - asm_ctx::STACK_INITIAL) as *mut u64);
            p.set_switch_sp(sp);
        }
        account::other(p.stack_window() as i64 - before as i64);
    }
    #[cfg(target_arch = "wasm32")]
    {
        drop(p.stack.take());
        p.set_stack_lo(0);
        p.set_stack_hi(0);
        p.ctx.set_stack_limit(core::ptr::null_mut());
        p.wasm.reset();
        p.release_wasm_x_extra();
    }
    p.ctx.set_saved_pc(0);
    p.ctx.set_saved_sp(0);
    p.ctx.set_catch_sp(core::ptr::null_mut());
    p.ctx.exc_class = abi::EXC_NONE;
    p.ctx.exc_reason = Eterm::NIL.0;
    p.ctx.exc_trace = Eterm::NIL.0;
    p.ctx.x_regs[1..].fill(Eterm::NIL.0);
    p.raw_trace.clear();
    p.roots.clear();
    #[cfg(not(target_os = "wasi"))]
    p.clear_inet_cache();
    p.live_x = 1;
    p.trap = None;
    p.set_resume_fn(0);
    p.resume_args = [0; 3];
    p.mbox.reset();
    disarm_recv_timer(p);
    p.heap.last_live = 0;
    let _ = crate::gc::collect_or_begin(p, true);
    p.hibernating = true;
}

/// Makes `pr` runnable on the current scheduler (or its home when called off-scheduler).
#[cfg(target_arch = "wasm32")]
pub fn enqueue(pr: ProcRef) {
    runtime().schedulers[0].push(pr);
}

#[cfg(not(target_arch = "wasm32"))]
pub fn enqueue(pr: ProcRef) {
    let rt = runtime();
    let cur = SCHED_ID.with(|s| s.get());
    let (idx, local) = if cur < rt.schedulers.len() {
        (cur, true)
    } else {
        (
            pr.sh.home.load(Ordering::Relaxed) % rt.schedulers.len(),
            false,
        )
    };
    let s = &rt.schedulers[idx];
    let urgent = pr.sh.priority.load(Ordering::Relaxed) <= 1;
    s.push(pr);
    if s.sleeping.load(Ordering::SeqCst) {
        s.wake();
        return;
    }
    // Backlog, urgent work, or a remote enqueue onto a busy scheduler: make sure some idle
    // peer looks for it so it can steal. Under active oversubscription backoff, compact short
    // local normal-priority bursts onto the already-running scheduler until the backlog ages
    // past `OVERSUB_WAKE_AGE_NS`.
    if urgent || !local {
        wake_spinner(rt);
    } else {
        let len = s.len.load(Ordering::Relaxed);
        if len > 1 {
            if !rt.oversub.may_be_active() {
                wake_spinner(rt);
            } else if rt.sleepers.load(Ordering::SeqCst) > 0 {
                let now = rt.now_ns();
                if should_wake_peer_for_local_backlog(
                    len,
                    rt.oversub.is_active(now),
                    now,
                    s.last_push_ns.load(Ordering::Relaxed),
                ) {
                    s.wake_deferred.store(false, Ordering::Relaxed);
                    wake_spinner(rt);
                } else {
                    s.wake_deferred.store(true, Ordering::Relaxed);
                }
            }
        }
    }
}

/// Gets one idle scheduler searching for work, unless one already is (Go's `wakep`): a
/// spinning scheduler is bound to see the work just pushed, and a sleeper woken here starts
/// out spinning, holding the slot taken by the `0 -> 1` claim below, so at most one such wake
/// is in flight at a time. Lost-wakeup freedom: the enqueuer pushes (`SeqCst` `len`) before it
/// reads `spinners`/`sleepers`; a spinner releases its slot (`SeqCst`) and a parking scheduler
/// bumps `sleepers` and publishes `sleeping` before re-checking `work_available` — whichever
/// side comes second in the total order sees the other's write.
#[cfg(not(target_arch = "wasm32"))]
fn wake_spinner(rt: &Runtime) {
    if rt.sleepers.load(Ordering::SeqCst) == 0 || rt.spinners.load(Ordering::SeqCst) != 0 {
        return;
    }
    if rt
        .spinners
        .compare_exchange(0, 1, Ordering::SeqCst, Ordering::SeqCst)
        .is_err()
    {
        return;
    }
    // Prefer waking a regular `thread::park` sleeper first so the netpoller stays calmly
    // parked inside `epoll_wait`/`kevent` without unnecessary `wake_writer` interrupts.
    for pass in 0..2 {
        for x in &rt.schedulers {
            if pass == 0 && x.netpoller.load(Ordering::Relaxed) {
                continue;
            }
            if x.sleeping.load(Ordering::SeqCst) && x.wake_as_spinner() {
                return;
            }
        }
    }
    rt.spinners.fetch_sub(1, Ordering::SeqCst);
}

/// Wakes one sleeping normal scheduler (if any) so it can pick up the integrated
/// netpoller role after an external non-scheduler thread arms an I/O watch or timer.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn wake_for_netpoll() {
    let Some(rt) = RT.get() else {
        return;
    };
    if rt.sleepers.load(Ordering::SeqCst) == 0 {
        return;
    }
    for x in &rt.schedulers {
        if x.sleeping.load(Ordering::SeqCst) && x.wake() {
            return;
        }
    }
}

pub(crate) fn wake_process(c: &ProcRef) {
    if c.sh
        .state
        .compare_exchange(ST_WAITING, ST_RUNNABLE, Ordering::SeqCst, Ordering::SeqCst)
        .is_ok()
    {
        enqueue(c.clone());
    }
}

pub(crate) fn current_scheduler(p: &Process) -> &'static Scheduler {
    let rt = runtime();
    if !p.ctx.scheduler_ptr().is_null() {
        let s = p.ctx.scheduler_ptr() as *const Scheduler;
        if rt.schedulers.iter().any(|x| std::ptr::eq(x, s)) {
            return unsafe { &*s };
        }
    }
    &rt.schedulers[p.shared().home.load(Ordering::Relaxed) % rt.schedulers.len()]
}

/// `erlang:system_info(scheduler_id)`: the 1-based id of the normal scheduler running `p`.
pub(crate) fn scheduler_id(p: &Process) -> usize {
    current_scheduler(p).id + 1
}

#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
/// The 0-based index of the normal scheduler running on this thread; `None` on any other
/// thread (and while the thread-local is being torn down).
pub(crate) fn current_scheduler_index() -> Option<usize> {
    SCHED_ID
        .try_with(|id| id.get())
        .ok()
        .filter(|&id| id != usize::MAX)
}

pub(crate) fn on_normal_scheduler() -> bool {
    SCHED_ID
        .try_with(|id| id.get() != usize::MAX)
        .unwrap_or(false)
}

// ------------------------------------------------------------------------------------------
// Dirty schedulers
// ------------------------------------------------------------------------------------------

#[cfg(not(target_arch = "wasm32"))]
pub struct DirtyPool {
    pub io: bool,
    queue: crate::dirty::DirtyQueue<ProcRef>,
    /// Isolated per-role cache lines to eliminate cross-core false sharing between
    /// normal schedulers pushing dirty calls, dirty workers executing them, and
    /// idle normal schedulers checking handoff spinner slots.
    pub executed: crate::pad::CachePadded<AtomicU64>,
    pub(crate) in_flight: crate::pad::CachePadded<AtomicUsize>,
    pub(crate) last_push_ns: AtomicU64,
    /// Normal schedulers currently extending their idle spin for a short dirty-CPU handoff.
    /// Capped at `in_flight` so a single dirty job never keeps multiple schedulers spinning.
    pub(crate) handoff_spinners: crate::pad::CachePadded<AtomicUsize>,
    pub(crate) wall_time: Vec<crate::scheduler_diag::WallTime>,
    started: std::sync::Once,
}

#[cfg(not(target_arch = "wasm32"))]
impl DirtyPool {
    fn new(io: bool, threads: usize) -> Self {
        DirtyPool {
            io,
            queue: crate::dirty::DirtyQueue::new(crate::bif::logical_cpus() > 1),
            executed: crate::pad::CachePadded::new(AtomicU64::new(0)),
            in_flight: crate::pad::CachePadded::new(AtomicUsize::new(0)),
            last_push_ns: AtomicU64::new(0),
            handoff_spinners: crate::pad::CachePadded::new(AtomicUsize::new(0)),
            wall_time: (0..threads).map(|_| Default::default()).collect(),
            started: std::sync::Once::new(),
        }
    }

    fn ensure_started(&self) {
        self.started.call_once(|| {
            for i in 0..self.wall_time.len() {
                spawn_dirty_thread(self.io, i);
            }
        });
    }
    fn push(&self, pr: ProcRef, now_ns: u64) {
        self.last_push_ns.store(now_ns, Ordering::Relaxed);
        self.in_flight.fetch_add(1, Ordering::Relaxed);
        self.queue.push(pr);
    }

    /// Reserves an extended dirty-handoff spinner slot when a recent (`<= DIRTY_SHORT_JOB_LIMIT_NS`)
    /// job is in flight and fewer than `in_flight` schedulers are already extending their spin.
    fn try_acquire_handoff_spinner(&self, now_ns: u64) -> Option<InFlightGuard<'_>> {
        let in_flight = self.in_flight.load(Ordering::Relaxed);
        if in_flight == 0
            || now_ns.saturating_sub(self.last_push_ns.load(Ordering::Relaxed))
                > DIRTY_SHORT_JOB_LIMIT_NS
        {
            return None;
        }
        let mut cur = self.handoff_spinners.load(Ordering::Relaxed);
        while cur < in_flight {
            match self.handoff_spinners.compare_exchange_weak(
                cur,
                cur + 1,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Some(InFlightGuard(&self.handoff_spinners)),
                Err(actual) => cur = actual,
            }
        }
        None
    }
}

#[cfg(not(target_arch = "wasm32"))]
struct InFlightGuard<'a>(&'a AtomicUsize);

#[cfg(not(target_arch = "wasm32"))]
impl Drop for InFlightGuard<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn enqueue_dirty_process(pr: ProcRef, io: bool) {
    let rt = runtime();
    let pool = if io { &rt.dirty_io } else { &rt.dirty_cpu };
    pool.ensure_started();
    pool.push(pr, rt.now_ns());
}

#[cfg(not(target_arch = "wasm32"))]
fn spawn_dirty_thread(io: bool, i: usize) {
    let name = format!("beamrt-dirty-{}-{i}", if io { "io" } else { "cpu" });
    crate::sys::thread::Builder::new()
        .name(name)
        .stack_size(runtime().config.os_stack)
        .spawn(move || {
            crate::os_signals::block_on_scheduler().expect("block dirty scheduler signals");
            let rt = runtime();
            let pool = if io { &rt.dirty_io } else { &rt.dirty_cpu };
            let mut worker = crate::dirty::DirtyWorker::default();
            loop {
                let oversub_active = rt.oversub.may_be_active() && rt.oversub.is_active(rt.now_ns());
                let pr = pool.queue.pop_with_oversub(&mut worker, oversub_active, || {
                    rt.oversub.note_oversubscription(rt.now_ns());
                });
                let _in_flight = InFlightGuard(&pool.in_flight);
                pool.executed.fetch_add(1, Ordering::Relaxed);
                pool.wall_time[i].begin();
                let _in = scope::enter(pr.scope());
                let p = unsafe { pr.proc_mut() };
                pr.sh.state.store(ST_DIRTY_RUNNING, Ordering::Release);
                p.ctx.set_scheduler_ptr(core::ptr::null_mut());
                p.yield_reason = Y_NONE;
                // The dirty worker inherits the remainder of the departing slice.
                let budget = p.ctx.reds_left;
                unsafe { beamrt_ctx_switch_in(p.ctx_ptr()) };
                after_switch_out(pr, true, budget, 0);
                drop(_in_flight);
                pool.wall_time[i].end();
            }
        })
        .unwrap_or_else(|_| {
            crate::fatal::thread_spawn_failed(if io {
                "dirty-io scheduler"
            } else {
                "dirty-cpu scheduler"
            })
        });
}

/// Implementation detail of [`run_dirty`]: executes the pending dirty call (on the dirty
/// thread's OS stack via the `beamrt_rt_dirty_exec` thunk).
#[cfg(not(target_arch = "wasm32"))]
extern "C" fn dirty_exec_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    if let Some(mut call) = p.dirty.take() {
        let f = std::mem::replace(&mut call.f, Box::new(|_| 0));
        call.result = f(p);
        let r = call.result;
        p.dirty = Some(call);
        r
    } else {
        0
    }
}

/// Runs a dirty process job. Native callers enter on the process stack so
/// the dedicated pool can migrate the caller out and back.
pub fn run_dirty(p: &mut Process, io: bool, f: Box<dyn FnOnce(&mut Process) -> u64 + Send>) -> u64 {
    #[cfg(target_arch = "wasm32")]
    {
        let _ = io;
        f(p)
    }
    #[cfg(not(target_arch = "wasm32"))]
    dispatch_dirty_process(p, DirtyCall { io, f, result: 0 })
}

#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn dispatch_dirty_process(p: &mut Process, call: DirtyCall) -> u64 {
    p.dirty = Some(call);
    p.yield_reason = Y_DIRTY;
    unsafe { beamrt_ctx_switch_out(p.ctx_ptr()) };
    // Now on a dirty thread.
    let r = unsafe { beamrt_rt_dirty_exec(p.ctx_ptr()) };
    p.dirty = None;
    p.yield_reason = Y_DIRTY_DONE;
    unsafe { beamrt_ctx_switch_out(p.ctx_ptr()) };
    // Back on a normal scheduler.
    r
}

#[cfg(not(target_arch = "wasm32"))]
crate::os_thunk!(
    /// Internal: runs the pending dirty call on the current (dirty) scheduler's OS stack.
    beamrt_rt_dirty_exec => dirty_exec_impl; (ctx: *mut ProcessCtx)
);

// ------------------------------------------------------------------------------------------
// Spawning
// ------------------------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct SpawnOpts {
    pub link: bool,
    pub monitor: bool,
    pub monitor_alias: Option<AliasMode>,
    pub monitor_tag: Option<Eterm>,
    pub monitor_priority: bool,
    pub priority: Priority,
    pub min_heap: usize,
    pub min_bin_vheap_size: Option<usize>,
    pub max_heap_raw: Option<u64>,
    pub stack_reserve: usize,
    pub trap_exit: bool,
    pub name: Option<Eterm>,
    pub fullsweep_after: Option<u32>,
    pub async_dist: bool,
    pub message_queue_data: crate::mailbox::MessageQueueData,
    pub system: bool,
    pub initial_call: Option<(Eterm, Eterm, u32)>,
}

impl Default for SpawnOpts {
    fn default() -> Self {
        SpawnOpts {
            link: false,
            monitor: false,
            monitor_alias: None,
            monitor_tag: None,
            monitor_priority: false,
            priority: Priority::Normal,
            min_heap: MIN_HEAP_SIZE,
            min_bin_vheap_size: None,
            max_heap_raw: None,
            stack_reserve: asm_ctx::STACK_RESERVE_DEFAULT,
            trap_exit: false,
            name: None,
            fullsweep_after: None,
            async_dist: false,
            message_queue_data: crate::mailbox::MessageQueueData::default(),
            system: false,
            initial_call: None,
        }
    }
}

/// Result of a spawn with `monitor`: `(pid, monitor ref)`.
pub struct Spawned {
    pub pid: Eterm,
    pub monitor: Option<Eterm>,
}

#[cfg(not(target_arch = "wasm32"))]
extern "C" fn rust_entry(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let f = match &mut p.entry {
        Entry::Rust(f) => f.take(),
        Entry::Compiled(_) | Entry::UserIo(_) | Entry::Scope(_) => None,
    };
    if let Some(f) = f {
        let mut h = unsafe { Proc::from_raw(p) };
        // Only a `KillToken` (`die_now` in an unwinding build) ends the body early. Any panic
        // ends the instance: a program's panic hook (`fatal::panicked`) aborts before anything
        // unwinds, and in a Rust host without it the panic is not turned into an exit reason
        // either.
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&mut h)));
        if let Err(e) = r {
            if !e.is::<KillToken>() {
                std::process::abort();
            }
        }
    }
    Eterm::NORMAL.0
}

pub(crate) fn make_process(
    entry: Entry,
    opts: &SpawnOpts,
    parent: Option<&mut Process>,
) -> (ProcRef, Option<Eterm>) {
    let stack = asm_ctx::alloc_stack(opts.stack_reserve);
    make_process_on(entry, opts, parent, stack)
}

/// [`make_process`] on a stack already allocated.
pub(crate) fn make_process_on(
    entry: Entry,
    opts: &SpawnOpts,
    parent: Option<&mut Process>,
    stack: asm_ctx::Stack,
) -> (ProcRef, Option<Eterm>) {
    make_process_on_with(entry, opts, parent, stack, |_| {})
}

/// The initializer runs while the process cell is still private. Linking,
/// monitoring, registration and enqueue must observe only prepared arguments.
fn make_process_on_with(
    entry: Entry,
    opts: &SpawnOpts,
    parent: Option<&mut Process>,
    stack: asm_ctx::Stack,
    prepare: impl FnOnce(&mut Process),
) -> (ProcRef, Option<Eterm>) {
    let rt = runtime();
    let scope = scope::current();
    let id = scope.new_pid();
    #[cfg(not(target_arch = "wasm32"))]
    let code = match &entry {
        Entry::Compiled(c) => *c,
        Entry::Rust(_) => rust_entry as *const () as usize,
        Entry::UserIo(_) => crate::stdio::user_entry as *const () as usize,
        Entry::Scope(_) => scope::runner_entry as *const () as usize,
    };
    let place = Arc::<ProcCell>::new_uninit();
    let cell = ProcCell {
        p: UnsafeCell::new(Process::in_scope(id, scope, entry, opts.min_heap, stack)),
        sh: Shared {
            id,
            state: AtomicU32::new(ST_RUNNABLE),
            inbound: Default::default(),
            prio_hint: AtomicUsize::new(0),
            killed: AtomicBool::new(false),
            timed_out: AtomicU64::new(0),
            wait_gen: AtomicU64::new(0),
            idle_heap_deadline: AtomicU64::new(0),
            priority: AtomicU8::new(scope.priority_base + opts.priority as u8),
            home: AtomicUsize::new(rt.rr.fetch_add(1, Ordering::Relaxed) % rt.schedulers.len()),
            alive: AtomicBool::new(true),
            system: AtomicBool::new(opts.system),
            named: AtomicBool::new(false),
            literal_generation: AtomicU64::new(pterm::NO_BORROW),
            group_leader: Mutex::new(None),
            trace: Default::default(),
        },
    };
    // SAFETY: nobody else has the place yet, and it is written whole.
    let cell = unsafe {
        Arc::as_ptr(&place).cast_mut().cast::<ProcCell>().write(cell);
        place.assume_init()
    };
    let p = unsafe { cell.proc_mut() };
    #[cfg(not(target_arch = "wasm32"))]
    {
        let ctx = p.ctx_ptr();
        p.set_switch_sp(unsafe { asm_ctx::init_stack(p.stack.as_ref().expect("stack"), ctx, code) });
    }
    #[cfg(target_arch = "wasm32")]
    {
        p.wasm.reserve = opts.stack_reserve;
    }
    p.trap_exit = opts.trap_exit;
    p.async_dist = opts.async_dist;
    p.mbox.set_data(opts.message_queue_data);
    if let Some(call) = opts.initial_call {
        p.initial_call = call;
    }
    if let Some(f) = opts.fullsweep_after {
        p.heap.fullsweep_after = f;
    }
    if let Some(min_bin) = opts.min_bin_vheap_size {
        p.heap.set_binary_heap_floor(min_bin);
    }
    if let Some(max_heap_raw) = opts.max_heap_raw {
        p.max_heap = crate::max_heap::MaxHeap::from_raw(max_heap_raw);
    }
    prepare(p);
    crate::trace::procs::inherit(parent.as_deref().map(|parent| parent.shared()), &cell.sh);
    let mut mon = None;
    if let Some(parent) = parent {
        p.spawned_by = parent.pid();
        let leader = parent
            .shared()
            .group_leader
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(leader) = leader.as_ref() {
            crate::stdio::install_group_leader(&cell.sh, OwnedTerm::copy_of(leader.term));
        }
        drop(leader);
        if opts.link {
            parent.add_link(p.pid(), None);
            p.add_link(parent.pid(), None);
        }
        if opts.monitor {
            let rid = new_ref_id();
            if let Some(mode) = opts.monitor_alias {
                install_monitor_alias(parent, rid, mode, opts.monitor_priority);
            }
            parent.monitors.push(MonEntry::Out {
                ref_id: rid,
                target: p.pid(),
                registered_name: None,
                tag: opts.monitor_tag.unwrap_or(crate::atom!("DOWN")),
                priority: opts.monitor_priority,
            });
            p.monitors.push(MonEntry::In {
                ref_id: rid,
                watcher: parent.pid(),
                priority: opts.monitor_priority,
            });
            mon = Some(heap::make_ref(parent, rid, parent.id));
        }
    }
    scope
        .shard(id)
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, cell.clone());
    #[cfg(not(target_arch = "wasm32"))]
    let initial = asm_ctx::STACK_INITIAL;
    #[cfg(target_arch = "wasm32")]
    let initial = 0;
    debug_assert_eq!(p.stack_window(), initial);
    account::process_new(initial);
    #[cfg(target_arch = "wasm32")]
    if !opts.system {
        scope.user_processes.fetch_add(1, Ordering::Relaxed);
    }
    if let Some(n) = opts.name {
        register_name(n, Eterm::from_pid(id));
    }
    (cell, mon)
}

/// Starts the standard I/O service with a process-owned continuation.
pub(crate) fn spawn_user_io(io: crate::stdio::UserIo) -> Eterm {
    let opts = SpawnOpts {
        stack_reserve: crate::exports::COMPILED_STACK_RESERVE,
        system: true,
        // As OTP's `group` (`group.erl:133`): an exit signal other than `kill` is a message,
        // which the server ignores.
        trap_exit: true,
        ..Default::default()
    };
    let state = Entry::UserIo(Some(Box::new(io)));
    let (cell, _) = make_process(state, &opts, None);
    let pid = cell.pid();
    enqueue(cell);
    pid
}

/// Spawns a Rust-native process.
#[cfg(not(target_arch = "wasm32"))]
pub fn spawn_rust(
    f: impl FnOnce(&mut Proc) + Send + 'static,
    opts: SpawnOpts,
    parent: Option<&mut Process>,
) -> Eterm {
    spawn_rust_ex(Box::new(f), opts, parent).pid
}

#[cfg(not(target_arch = "wasm32"))]
pub fn spawn_rust_ex(
    f: Box<dyn FnOnce(&mut Proc) + Send + 'static>,
    opts: SpawnOpts,
    parent: Option<&mut Process>,
) -> Spawned {
    let (cell, monitor) = make_process(Entry::Rust(Some(f)), &opts, parent);
    let pid = cell.pid();
    enqueue(cell);
    Spawned { pid, monitor }
}

/// Deep-copies `args` into the fresh process's heap and `x_regs[0..]`. Only the arguments
/// already copied (`x[0..i]`) are GC roots while argument `i` is copied: the `x_extra`
/// area lives at the bottom of a (possibly reused) process stack, so `x[i..]` may still
/// hold a previous owner's words.
fn copy_args(p: &mut Process, args: &[Eterm]) {
    for (i, a) in args.iter().enumerate().take(abi::CTX_X_MAX_ARGS) {
        p.live_x = i;
        let Some(need) = heap::copy_words(*a) else {
            // A refused copy is not an immediate or a literal.
            let t = heap::stub(*a, p);
            p.set_x(i, t);
            continue;
        };
        if p.heap_free() < need {
            crate::gc::collect_or_make_room(p, need);
            if p.pending_exit.is_some() {
                // Only `x[0..i]` hold this process's terms.
                return;
            }
        }
        let t = heap::copy_sized_arg(*a, p, need);
        p.set_x(i, t);
    }
    p.live_x = abi::CTX_X_REG_COUNT;
}

/// Spawns compiled code: `entry` is a boxed entry `extern "C" fn(*mut ProcessCtx) -> u64`;
/// `args` are deep-copied into the new heap and placed in `x_regs[0..]`.
pub fn spawn_compiled(
    entry: usize,
    args: &[Eterm],
    opts: SpawnOpts,
    parent: Option<&mut Process>,
) -> Spawned {
    let stack = asm_ctx::alloc_stack(opts.stack_reserve);
    start_compiled(entry, args, opts, parent, stack, |child| copy_args(child, args))
}

/// The stack of a process a spawn from Erlang code makes: `None` when its address-space
/// reservation fails (`asm_ctx::try_alloc_stack`). That is where such a spawn reaches the process
/// limit: it raises `system_limit` and the instance runs on, as OTP's at its process limit
/// (`erl_create_process`), which logs `Too many processes` to the caller's group leader. A
/// spawn the runtime makes itself still ends the instance there (`asm_ctx::alloc_stack`).
pub(crate) fn spawn_stack(opts: &SpawnOpts, caller: Option<&mut Process>) -> Option<asm_ctx::Stack> {
    let stack = asm_ctx::try_alloc_stack(opts.stack_reserve);
    if stack.is_none() {
        if let Some(caller) = caller {
            crate::system_logger::too_many_processes(caller);
        }
    }
    stack
}

fn start_compiled(
    entry: usize,
    args: &[Eterm],
    opts: SpawnOpts,
    parent: Option<&mut Process>,
    stack: asm_ctx::Stack,
    initialize: impl FnOnce(&mut Process),
) -> Spawned {
    let parent_pid = parent.as_deref().map_or(Eterm::UNDEFINED, Process::pid);
    let parent_sh = parent.as_deref().map(Process::shared);
    let (cell, monitor) = make_process_on_with(Entry::Compiled(entry), &opts, parent, stack, initialize);
    let spawned = Spawned {
        pid: cell.pid(),
        monitor,
    };
    if crate::trace::procs::spawn_traced(parent_sh, &cell.sh) {
        let child = unsafe { cell.proc_mut() };
        crate::trace::procs::spawned(parent_sh, parent_pid, &cell.sh, spawned.pid, child.initial_call, args);
        if opts.link {
            if let Some(parent_sh) = parent_sh {
                crate::trace::procs::procs(parent_sh, parent_pid, "link", spawned.pid);
            }
            crate::trace::procs::procs(&cell.sh, spawned.pid, "getting_linked", parent_pid);
        }
    }
    enqueue(cell);
    spawned
}

pub(crate) fn spawn_short(
    entry: usize,
    target: Option<(Eterm, usize)>,
    opts: SpawnOpts,
    p: &mut Process,
) -> Option<Spawned> {
    let stack = spawn_stack(&opts, Some(p))?;
    let arg = target.map(|(term, _)| term);
    let child = start_compiled(entry, arg.as_slice(), opts, Some(p), stack, |child| {
        if let Some((term, words)) = target {
            install_short_spawn_arg(child, term, words);
        }
    });
    Some(child)
}

/// Starts compiled code for a spawn request of a process of another node
/// (`DOP_SPAWN_REQUEST`): there is no local parent, the group leader is the requester's,
/// and `setup` gives the new process its link and monitor with the requester before it is
/// first scheduled (`erl_process.c` `erl_create_process`, distributed spawn).
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn spawn_compiled_remote(
    entry: usize,
    args: &[Eterm],
    opts: SpawnOpts,
    leader: Eterm,
    setup: impl FnOnce(&mut Process),
) -> Option<Eterm> {
    debug_assert!(!opts.link && !opts.monitor, "a remote spawn has no local parent");
    let stack = spawn_stack(&opts, None)?;
    let (cell, _) = make_process_on(Entry::Compiled(entry), &opts, None, stack);
    // SAFETY: the process was just made and is not enqueued yet, so this thread is the only
    // one that can reach it until `enqueue` below.
    let child = unsafe { cell.proc_mut() };
    copy_args(child, args);
    crate::stdio::install_group_leader(&cell.sh, OwnedTerm::copy_of(leader));
    setup(child);
    let pid = cell.pid();
    enqueue(cell);
    Some(pid)
}

/// Argument preparation done by the caller. A short argument still uses
/// the old direct copy. Large private fragments transfer in constant time.
pub(crate) enum SpawnArgument {
    Direct(Eterm, usize),
    Owned(OwnedTerm, usize),
}

impl SpawnArgument {
    pub(crate) fn term(&self) -> Eterm {
        match self {
            Self::Direct(term, _) => *term,
            Self::Owned(term, _) => term.term,
        }
    }

    pub(crate) fn take_fragment(self) -> Option<HeapFrag> {
        match self {
            Self::Owned(term, _) => Some(term.frag),
            Self::Direct(..) => None,
        }
    }
}

#[inline]
fn install_short_spawn_arg(child: &mut Process, term: Eterm, words: usize) {
    child.live_x = 0;
    if child.heap_free() < words {
        crate::gc::collect_or_make_room(child, words);
        if child.pending_exit.is_some() {
            return;
        }
    }
    let term = heap::copy_sized_arg(term, child, words);
    child.set_x(0, term);
    child.live_x = abi::CTX_X_REG_COUNT;
}

fn install_spawn_arg(child: &mut Process, arg: SpawnArgument) -> Option<HeapFrag> {
    match arg {
        SpawnArgument::Direct(term, words) => install_short_spawn_arg(child, term, words),
        SpawnArgument::Owned(term, binaries) => {
            child.live_x = 0;
            let words = term.frag.used_words();
            // Match the initial space check of copy_args before installing a
            // large argument. The first collection itself belongs to the child.
            if child.heap_free() < words && child.max_heap.size() != 0
                && !child.max_heap.allow_collection(child, crate::process::next_heap_size(words.max(child.heap.min_heap)))
            {
                return Some(term.frag);
            }
            child.set_x(0, term.term);
            child.heap.install_spawn_fragment(term.frag, binaries);
            child.live_x = abi::CTX_X_REG_COUNT;
        }
    }
    None
}

pub(crate) struct PreparedSpawn {
    pub(crate) stack: asm_ctx::Stack,
    pub(crate) arg: Option<SpawnArgument>,
    /// The parent and child trace events, respectively.
    pub(crate) traces: [Option<OwnedTerm>; 2],
    pub(crate) reply: Option<OwnedTerm>,
    /// The tag of the monitor, if it is long.
    pub(crate) long_tag: Option<OwnedTerm>,
}

pub(crate) fn publish_spawn(
    entry: usize,
    opts: SpawnOpts,
    p: &mut Process,
    prepared: PreparedSpawn,
    request: bool,
) -> Spawned {
    let PreparedSpawn { stack, arg, traces, reply, long_tag } = prepared;
    let short = matches!(arg, Some(SpawnArgument::Direct(..)) | None);
    let target = arg.as_ref().map(SpawnArgument::term);
    let mut rejected = None;
    let (cell, monitor) = make_process_on_with(
        Entry::Compiled(entry), &opts, Some(p), stack, |child| {
            if let Some(arg) = arg {
                rejected = install_spawn_arg(child, arg);
            }
        },
    );
    if let Some(rejected) = rejected {
        p.discard_copy(rejected);
    }
    if let Some(tag) = long_tag {
        p.monitors.keep_tag(monitor.expect("it has the tag").word(0), tag);
    }
    let pid = cell.pid();
    let parent_pid = p.pid();
    let mut traces = traces;
    if crate::trace::procs::spawn_traced(Some(p.shared()), &cell.sh) {
        if short {
            let args = target.as_slice();
            let child = unsafe { cell.proc_mut() };
            crate::trace::procs::spawned(Some(p.shared()), parent_pid, &cell.sh, pid, child.initial_call, args);
        } else {
            crate::trace::procs::spawned_copied(p, &cell.sh, pid, &mut traces);
        }
        if opts.link {
            crate::trace::procs::procs(p.shared(), parent_pid, "link", pid);
            crate::trace::procs::procs(&cell.sh, pid, "getting_linked", parent_pid);
        }
    }
    for trace in traces.into_iter().flatten() {
        p.discard_copy(trace.frag);
    }
    let monitor = if request {
        let reference = monitor.unwrap_or_else(|| heap::make_ref(p, new_ref_id(), 0));
        if let Some(tag) = reply {
            send_spawn_reply_copied(p, tag, reference, Ok(pid));
        }
        Some(reference)
    } else {
        monitor
    };
    enqueue(cell);
    Spawned { pid, monitor }
}

/// Wraps a prepared tag without traversing it. The child is enqueued only after this reply.
pub(crate) fn send_spawn_reply_copied(p: &mut Process, tag: OwnedTerm, reference: Eterm, result: Result<Eterm, Eterm>) {
    let (status, value) = match result {
        Ok(pid) => (Eterm::OK, pid),
        Err(reason) => (Eterm::ERROR, reason),
    };
    let mut reply = OwnedTerm::build(|frag| {
        let reference = heap::copy_term(reference, frag);
        heap::make_tuple(frag, &[tag.term, reference, status, value])
    });
    reply.frag.absorb(tag.frag);
    if let Err(Signal::Msg(reply)) = deliver_to_pid(p.scope, p.id, Signal::Msg(reply), false) {
        p.discard_copy(reply.frag);
    }
}

// ------------------------------------------------------------------------------------------
// Messages and signals
// ------------------------------------------------------------------------------------------

/// Hook for remote (distribution) sends, installed by the `dist` track.
pub static EXT_SEND: OnceLock<fn(dest: Eterm, msg: Eterm) -> bool> = OnceLock::new();

/// Error from [`send`]: the destination is invalid (`badarg`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BadDest;

/// `erlang:send/2,3`. `from` is the sending process (None for runtime/external threads).
pub fn send(
    from: Option<&mut Process>,
    dest: Eterm,
    msg: Eterm,
    priority: bool,
) -> Result<(), BadDest> {
    send_with(from, dest, msg, priority, false, true).map(|_| ())
}

/// What [`send_with`] did with a message it was given.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sent {
    /// Delivered, queued, or dropped as a send drops it (to a process that does not exist).
    Yes,
    /// `nosuspend`: a busy port did not take it (only a reactor host port can be busy).
    Busy,
    /// `noconnect`: there is no connection to the node of the destination, and none was set up.
    NoConnect,
}

/// [`send`] with `erlang:send/3`'s `nosuspend` and `noconnect` (`connect == false`).
pub fn send_with(
    from: Option<&mut Process>,
    dest: Eterm,
    msg: Eterm,
    priority: bool,
    nosuspend: bool,
    connect: bool,
) -> Result<Sent, BadDest> {
    if let Some(p) = from.as_deref() {
        if p.shared().trace.flags() & crate::trace::procs::SEND != 0 {
            trace_send(p, dest, msg)?;
        }
    }
    if nosuspend {
        let port = if dest.is_atom() { whereis(dest) } else { Some(dest) };
        if let Some(port) = port.filter(|d| d.is_local_port()) {
            let sender = from.as_ref().map_or(Eterm::UNDEFINED, |p| p.pid());
            return crate::port::port_message(from, port, sender, msg, true)
                .map(|taken| if taken { Sent::Yes } else { Sent::Busy })
                .map_err(|_| BadDest);
        }
    }
    #[cfg(all(test, not(target_arch = "wasm32")))]
    let pid = from.as_ref().map(|p| p.id);
    let sent = send_untraced(from, dest, msg, priority, connect);
    #[cfg(all(test, not(target_arch = "wasm32")))]
    let sent = sent.inspect(|_| {
        let event = || crate::rt_calls::Event::Sent(crate::rt_calls::show(dest), crate::rt_calls::show(msg));
        pid.map(|pid| crate::rt_calls::happened(pid, event)).unwrap_or(())
    });
    #[allow(clippy::let_and_return)] // tests record it in between
    sent
}

/// The `send` trace event of a send that will not fail with `badarg`.
#[cold]
fn trace_send(p: &Process, dest: Eterm, msg: Eterm) -> Result<(), BadDest> {
    let exists = if dest.is_atom() {
        whereis(dest).ok_or(BadDest)?;
        true
    } else if dest.is_local_pid() {
        lookup(dest.pid_id()).is_some()
    } else {
        true
    };
    crate::trace::procs::send(p, msg, dest, exists);
    Ok(())
}

fn send_untraced(
    from: Option<&mut Process>,
    dest: Eterm,
    msg: Eterm,
    priority: bool,
    connect: bool,
) -> Result<Sent, BadDest> {
    let sender = from.as_ref().map_or(Eterm::UNDEFINED, |p| p.pid());
    let scope = from.as_ref().map_or_else(scope::current, |p| p.scope);
    let dest = if dest.is_atom() {
        whereis_in(scope, dest).ok_or(BadDest)?
    } else if dest.is_tuple() && dest.tuple_elems().len() == 2 && dest.tuple_elems()[0].is_atom() {
        let [name, node] = [dest.tuple_elems()[0], dest.tuple_elems()[1]];
        if node == crate::term::local_node() {
            match whereis_in(scope, name) {
                Some(d) => d,
                None => return Ok(Sent::Yes),
            }
        } else {
            return send_remote(sender, dest, msg, connect);
        }
    } else {
        dest
    };
    if dest.is_local_pid() {
        let id = dest.pid_id();
        let delivered = if msg.is_immed() {
            deliver_to_pid(scope, id, Signal::Msg(OwnedTerm::immediate(msg)), false).is_ok()
        } else if let Some(msg) = InlineMessage::from_term(msg) {
            deliver_to_pid(scope, id, Signal::InlineMsg(msg), false).is_ok()
        } else {
            deliver_local_term(scope, id, false, msg, Signal::Msg)
        };
        if !delivered {
            scope::send(from, id, None, false, msg)?;
        }
        return Ok(Sent::Yes);
    }
    if dest.is_local_port() {
        return crate::port::port_message(from, dest, sender, msg, false)
            .map(|_| Sent::Yes)
            .map_err(|_| BadDest);
    }
    if dest.is_local_ref() {
        let owner = dest.word(1);
        if owner != 0 {
            let alias = dest.word(0);
            let delivered = if msg.is_immed() {
                let m = OwnedTerm::immediate(msg);
                if priority {
                    deliver_to_pid(scope, owner, Signal::PrioMsg { alias, msg: m }, true).is_ok()
                } else {
                    deliver_to_pid(scope, owner, Signal::AliasMsg { alias, msg: m }, false).is_ok()
                }
            } else if priority {
                deliver_local_term(scope, owner, true, msg, |m| Signal::PrioMsg { alias, msg: m })
            } else {
                deliver_local_term(scope, owner, false, msg, |m| Signal::AliasMsg { alias, msg: m })
            };
            if !delivered {
                scope::send(from, owner, Some(alias), priority, msg)?;
            }
        }
        return Ok(Sent::Yes);
    }
    // A local magic reference is a valid send destination but never an alias.
    if dest.resource_ref().is_some() {
        return Ok(Sent::Yes);
    }
    if dest.is_pid() || dest.is_port() || dest.is_ref() {
        return send_remote(sender, dest, msg, connect);
    }
    Err(BadDest)
}

fn send_remote(sender: Eterm, dest: Eterm, msg: Eterm, connect: bool) -> Result<Sent, BadDest> {
    if !scope::current().reaches_nodes() {
        if dest.is_pid() || dest.is_ref() || dest.is_tuple() && dest.tuple_elems()[1].is_atom() {
            return Ok(if connect { Sent::Yes } else { Sent::NoConnect });
        }
        return Err(BadDest);
    }
    if EXT_SEND.get().is_some_and(|f| f(dest, msg)) {
        return Ok(Sent::Yes);
    }
    match crate::dist::control::send_remote(sender, dest, msg, connect) {
        Some(true) => return Ok(Sent::Yes),
        None => return Ok(Sent::NoConnect),
        Some(false) => {}
    }
    Err(BadDest)
}

/// Pushes `sig` to local process `id` under its registry shard read lock without
/// cloning/dropping `Arc<ProcCell>` unless the receiver actually transitions
/// `ST_WAITING -> ST_RUNNABLE`. Drops the shard read lock before calling `enqueue()`.
/// Gives `sig` back if `scope` has no such process: it may be one of another scope.
#[inline]
pub(crate) fn deliver_to_pid(scope: ScopeRef, id: u64, sig: Signal, priority: bool) -> Result<(), Signal> {
    let shard = scope.shard(id).read().unwrap_or_else(|e| e.into_inner());
    let Some(c) = shard
        .get(&id)
        .filter(|p| p.sh.alive.load(Ordering::Acquire))
    else {
        return Err(sig);
    };
    c.sh.inbound.push(sig);
    if priority {
        c.sh.prio_hint.store(1, Ordering::SeqCst);
    }
    let to_wake = if c
        .sh
        .state
        .compare_exchange(ST_WAITING, ST_RUNNABLE, Ordering::SeqCst, Ordering::SeqCst)
        .is_ok()
    {
        Some(c.clone())
    } else {
        None
    };
    drop(shard);
    if let Some(pr) = to_wake {
        enqueue(pr);
    }
    Ok(())
}

/// Delivers a non-immediate term `msg` to local process `id`; whether `scope` has it.
///
/// Small flat tuples (`<= 128` words via [`heap::try_copy_small_owned`]) are copied in
/// O(1) under the shared registry shard read lock with zero `Arc<ProcCell>` refcount
/// traffic unless waking `id`. Larger or nested terms clone `Arc<ProcCell>`, drop the
/// shard read lock first, and deep-copy outside all registry locks so large copies never
/// block `spawn`/`exit` writers.
#[inline]
fn deliver_local_term(
    scope: ScopeRef,
    id: u64,
    priority: bool,
    msg: Eterm,
    wrap: impl FnOnce(OwnedTerm) -> Signal,
) -> bool {
    let shard = scope.shard(id).read().unwrap_or_else(|e| e.into_inner());
    let Some(c) = shard
        .get(&id)
        .filter(|p| p.sh.alive.load(Ordering::Acquire))
    else {
        return false;
    };
    if let Some(owned) = heap::try_copy_small_owned(msg) {
        c.sh.inbound.push(wrap(owned));
        if priority {
            c.sh.prio_hint.store(1, Ordering::SeqCst);
        }
        let to_wake = if c
            .sh
            .state
            .compare_exchange(ST_WAITING, ST_RUNNABLE, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
        {
            Some(c.clone())
        } else {
            None
        };
        drop(shard);
        if let Some(pr) = to_wake {
            enqueue(pr);
        }
        return true;
    }
    let cell = c.clone();
    drop(shard);
    push_signal(&cell, wrap(OwnedTerm::copy_of(msg)), priority);
    true
}

/// Delivers an already-owned message (timers, ports, external threads).
pub fn deliver_owned(dest: Eterm, msg: OwnedTerm) {
    let dest = if dest.is_atom() {
        match whereis(dest) {
            Some(d) => d,
            None => return,
        }
    } else {
        dest
    };
    if dest.is_local_pid() {
        if let Err(Signal::Msg(msg)) = deliver_to_pid(scope::current(), dest.pid_id(), Signal::Msg(msg), false) {
            // Nobody is left to be told that it cannot leave the scope.
            let _ = scope::send(None, dest.pid_id(), None, false, msg.term);
        }
    }
}

/// Sends a message from a non-process thread (tests, drivers, ports).
pub fn send_external(dest: Eterm, build: impl FnOnce(&mut HeapFrag) -> Eterm) {
    deliver_owned(dest, OwnedTerm::build(build));
}

/// Fast-paths a synchronous self-message (e.g. immediate `inet_reply` or synchronous
/// `TCP_RECV` `inet_async`) directly onto `p`'s heap and mailbox without allocating a
/// `HeapFrag` or touching `SignalQueue`, whenever `p` uses on-heap mailbox data and has
/// no queued inbound signals ahead of this message. Returns `false` if the caller must
/// fall back to [`send_external`].
#[cfg(not(target_os = "wasi"))]
pub(crate) fn try_deliver_self_direct(
    p: &mut Process,
    build: impl FnOnce(&mut Process) -> Eterm,
) -> bool {
    if p.mbox.data() != crate::mailbox::MessageQueueData::OnHeap
        || p.pending_exit.is_some()
        || !p.shared().inbound.is_empty()
    {
        return false;
    }
    let msg = build(p);
    p.enqueue_msg(OwnedTerm::on_receiver_heap(msg), false);
    crate::trace::system::message_queue_changed(p);
    true
}

/// Delivers a batch of ordinary messages sharing one `HeapFrag` to `dest` as a single signal.
#[cfg(not(target_os = "wasi"))]
pub(crate) fn deliver_owned_batch(dest: Eterm, frag: HeapFrag, terms: Vec<Eterm>) {
    if terms.is_empty() {
        return;
    }
    let dest = if dest.is_atom() {
        match whereis(dest) {
            Some(d) => d,
            None => return,
        }
    } else {
        dest
    };
    if dest.is_local_pid() {
        let sent = deliver_to_pid(scope::current(), dest.pid_id(), Signal::MsgBatch { frag, terms }, false);
        if let Err(Signal::MsgBatch { frag: _frag, terms }) = sent {
            for term in terms {
                let _ = scope::send(None, dest.pid_id(), None, false, term);
            }
        }
    }
}

#[cfg(test)]
pub(crate) struct TestProcGuard {
    id: u64,
    pub(crate) cell: ProcRef,
}

#[cfg(test)]
impl TestProcGuard {
    pub(crate) fn register(id: u64) -> Self {
        let proc = Process::new(
            id,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let cell = Arc::new(ProcCell {
            p: UnsafeCell::new(proc),
            sh: Shared {
                id,
                state: AtomicU32::new(ST_RUNNING),
                inbound: Default::default(),
                prio_hint: AtomicUsize::new(0),
                killed: AtomicBool::new(false),
                timed_out: AtomicU64::new(0),
                wait_gen: AtomicU64::new(0),
                idle_heap_deadline: AtomicU64::new(0),
                priority: AtomicU8::new(2),
                home: AtomicUsize::new(0),
                alive: AtomicBool::new(true),
                system: AtomicBool::new(false),
                named: AtomicBool::new(false),
                literal_generation: AtomicU64::new(pterm::NO_BORROW),
                group_leader: Mutex::new(None),
                trace: Default::default(),
            },
        });
        scope::current()
            .shard(id)
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert(id, cell.clone());
        Self { id, cell }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn pid(&self) -> Eterm {
        Eterm::from_pid(self.id)
    }
}

#[cfg(test)]
impl Drop for TestProcGuard {
    fn drop(&mut self) {
        scope::current()
            .shard(self.id)
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&self.id);
    }
}

pub fn push_signal(c: &ProcRef, sig: Signal, priority: bool) {
    // Priority messages travel in the same ordered signal queue (EEP-76 keeps signal order;
    // only the insertion point in the message queue changes); the hint makes the receiver
    // fetch them before scanning further.
    c.sh.inbound.push(sig);
    if priority {
        c.sh.prio_hint.store(1, Ordering::SeqCst);
    }
    wake_process(c);
}

/// Legacy direct exit or death of a linked peer.
pub fn send_exit(from: Eterm, to: Eterm, reason: Eterm, link: bool) {
    let kind = if link {
        ExitKind::Link
    } else {
        ExitKind::Direct {
            kill_self_on_normal: from == to,
        }
    };
    deliver_exit(from, to, reason, kind);
}

/// The `normal` exit of a port a process closed, to a linked process (see
/// [`ExitKind::PortClosed`]).
pub(crate) fn send_port_closed(port: Eterm, to: Eterm) {
    deliver_exit(port, to, Eterm::NORMAL, ExitKind::PortClosed);
}

/// The signal of `exit/2,3`; whether it is one that can be sent. Gives up its turn when the reason
/// takes more than one to copy ([`resume_exit`]).
pub(crate) fn send_exit_signal(
    p: &mut Process,
    to: Eterm,
    reason: Eterm,
    priority: bool,
    legacy: bool,
) -> Result<bool, crate::bif::Exc> {
    let from = p.pid();
    let (to, kind) = if to.is_local_ref() && to.word(1) != 0 {
        (Eterm::from_pid(to.word(1)), ExitKind::Alias { id: to.word(0), priority })
    } else {
        (to, ExitKind::Direct { kill_self_on_normal: legacy && from == to })
    };
    if !to.is_local_pid() {
        return Ok(deliver_exit(from, to, reason, kind));
    }
    if reason.is_immed() {
        return Ok(match lookup(to.pid_id()) {
            Some(cell) => {
                push_exit(&cell, from, OwnedTerm::immediate(reason), kind);
                true
            }
            None => !p.scope.is_foreign(to.pid_id()),
        });
    }
    exit_copy::send(p, to, reason, kind)
}

#[inline]
fn push_exit(to: &ProcRef, from: Eterm, reason: OwnedTerm, kind: ExitKind) {
    let priority = matches!(
        kind,
        ExitKind::Link | ExitKind::PortClosed | ExitKind::Alias { priority: true, .. }
    );
    let kills = reason.term == Eterm::KILL && matches!(kind, ExitKind::Direct { .. });
    push_signal(to, Signal::Exit { from, reason, kind }, priority);
    // After the signal, so whoever sees this finds it.
    if kills {
        to.sh.killed.store(true, Ordering::SeqCst);
    }
}

/// Whether it is a signal that can be sent: not to a process of another scope.
fn deliver_exit(from: Eterm, to: Eterm, reason: Eterm, kind: ExitKind) -> bool {
    if to.is_local_pid() {
        if let Some(c) = lookup(to.pid_id()) {
            push_exit(&c, from, OwnedTerm::copy_of(reason), kind);
        } else {
            return !scope::current().is_foreign(to.pid_id());
        }
    } else if to.is_local_port() {
        // A linked process that ends is not a process that sends `exit(Port, Reason)`.
        if matches!(kind, ExitKind::Link) {
            crate::port::owner_exited(to, from, reason);
        } else {
            crate::port::exit_signal(to, from, reason);
        }
    } else if to.is_pid() && scope::current().reaches_nodes() {
        // A process of another node: a link exit or an `exit/2` signal over the connection.
        crate::dist::control::exit(from, to, reason, matches!(kind, ExitKind::Link));
    }
    true
}

/// Delivers a signal from a process of another node to local process `to`. Returns whether
/// `to` was alive to take it.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn deliver_remote(to: Eterm, signal: RemoteSignal) -> bool {
    let Some(c) = to.is_local_pid().then(|| lookup(to.pid_id())).flatten() else {
        return false;
    };
    let priority = matches!(signal, RemoteSignal::Exit { link: true, .. });
    push_signal(&c, Signal::Remote(Box::new(signal)), priority);
    true
}

/// The process (or name) a monitor of local process `watcher` watches on another node is
/// gone, or the connection to that node is.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn remote_monitor_down(watcher: Eterm, ref_id: u64, reason: OwnedTerm) {
    if let Some(c) = watcher.is_local_pid().then(|| lookup(watcher.pid_id())).flatten() {
        push_signal(&c, Signal::MonitorDown { ref_id, reason }, false);
    }
}

/// A message to local alias `alias` from another node.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn deliver_alias(alias: Eterm, msg: OwnedTerm) {
    if alias.is_local_ref() && alias.word(1) != 0 {
        let (alias, id) = (alias.word(0), alias.word(1));
        let sent = deliver_to_pid(scope::current(), id, Signal::AliasMsg { alias, msg }, false);
        if let Err(Signal::AliasMsg { alias, msg }) = sent {
            let _ = scope::send(None, id, Some(alias), false, msg.term);
        }
    }
}

/// The link exit `p` gets from `remote` when a link to it cannot be made: `noconnection`
/// when its node cannot be reached, `noproc` for a pid of an earlier incarnation of this node.
fn failed_remote_link(p: &mut Process, remote: Eterm, reason: Eterm) {
    let signal = RemoteSignal::Exit {
        from: OwnedTerm::copy_of(remote),
        reason: OwnedTerm::immediate(reason),
        link: true,
    };
    p.shared().inbound.push(Signal::Remote(Box::new(signal)));
}

fn exit_msg(p: &mut Process, from: Eterm, reason: OwnedTerm) -> OwnedTerm {
    if from.is_immed() && reason.term.is_immed() && p.has_room_for_message(4) {
        return OwnedTerm::on_receiver_heap(heap::make_tuple(p, &[crate::atom!("EXIT"), from, reason.term]));
    }
    reason.wrap(|f, reason| {
        let from = heap::copy_term(from, f);
        heap::make_tuple(f, &[crate::atom!("EXIT"), from, reason])
    })
}

pub(crate) fn port_down(pid: Eterm, reference: u64, reason: Eterm) {
    send_monitor_down(pid, reference, reason, false);
}

#[cfg(not(target_os = "wasi"))]
pub(crate) fn demonitor_from_port(pid: Eterm, port: Eterm, ref_id: u64) {
    let demonitor = Signal::Demonitor { from: port, ref_id };
    // A process that ended has no monitors.
    let _ = deliver_to_pid(scope::current(), pid.pid_id(), demonitor, false);
}

pub(crate) fn send_monitor_down(watcher: Eterm, ref_id: u64, reason: Eterm, priority: bool) {
    if let Some(process) = lookup(watcher.pid_id()) {
        push_signal(
            &process,
            Signal::MonitorDown {
                ref_id,
                reason: OwnedTerm::copy_of(reason),
            },
            priority,
        );
    } else {
        scope::down(watcher, ref_id, reason, priority);
    }
}

fn down_msg(
    p: &mut Process,
    ref_id: u64,
    target: Eterm,
    name: Option<u32>,
    tag: Eterm,
    long_tag: Option<OwnedTerm>,
    reason: OwnedTerm,
) -> OwnedTerm {
    let watcher = p.id;
    let kind = if target.is_port() {
        crate::atom!("port")
    } else {
        crate::atom!("process")
    };
    // A reference and the tuple; the tag, which is on this heap already, is used as it is.
    if long_tag.is_none()
        && name.is_none()
        && target.is_immed()
        && reason.term.is_immed()
        && p.has_room_for_message(3 + 6)
    {
        let mref = heap::make_ref(p, ref_id, watcher);
        return OwnedTerm::on_receiver_heap(heap::make_tuple(p, &[tag, mref, kind, target, reason.term]));
    }
    let mut msg = reason.wrap(|f, r| {
        let mref = heap::make_ref(f, ref_id, watcher);
        let tag = match &long_tag {
            Some(tag) => tag.term,
            None => heap::copy_term(tag, f),
        };
        let object = match name {
            Some(name) => heap::make_tuple(f, &[Eterm::from_atom(name), crate::term::local_node()]),
            None => heap::copy_term(target, f),
        };
        heap::make_tuple(f, &[tag, mref, kind, object, r])
    });
    if let Some(tag) = long_tag {
        msg.frag.absorb(tag.frag);
    }
    msg
}

pub(crate) fn install_monitor_alias(
    process: &mut Process,
    ref_id: u64,
    mode: AliasMode,
    priority: bool,
) {
    process.aliases.push((ref_id, priority));
    process.monitor_aliases.push((ref_id, mode));
}

/// Applies the signals up to the one that kills `p`, whose collection was given up for it: only what
/// its end tells of, who is linked to it or monitors it, is whole in its heap. So no message comes any
/// more, and what would read the heap is answered by its end.
fn fetch_signals_of_killed(p: &mut Process) {
    let inbound: *const crate::mailbox::SignalQueue = &p.shared().inbound;
    let rest = crate::mailbox::SignalQueue::new();
    // SAFETY: as in `fetch_signals`.
    unsafe {
        (*inbound).drain_all(|signal| match signal {
            Signal::ProcessRequest(_) | Signal::SystemTask(_) => p.shared().inbound.push(signal),
            Signal::Msg(msg) | Signal::AliasMsg { msg, .. } | Signal::PrioMsg { msg, .. } | Signal::Foreign { msg, .. } => {
                p.discard_copy(msg.frag)
            }
            Signal::MsgBatch { frag, .. } => p.discard_copy(frag),
            Signal::InlineMsg(_) => {}
            Signal::MonitorDown { reason, .. } => p.drop_copy(reason.frag),
            _ => rest.push(signal),
        })
    };
    // SAFETY: the queue is this function's own.
    unsafe { handle_signals(p, &rest) };
    assert!(p.pending_exit.is_some(), "the signal is sent before the mark");
}

/// Moves pending signals into the process (messages to the queue; exits/links/monitors
/// applied). Must run in the process's own context.
///
/// Not inline: `tools/machev-probe` counts its calls, and looks at what each of them changed.
#[inline(never)]
pub fn fetch_signals(p: &mut Process) {
    let sh = p.shared();
    // A consumer can drain a priority signal before its producer publishes the
    // hint. Clear that late hint even if the queue looks empty, then recheck the
    // queue so a signal published before the clear is still processed.
    let had_hint = sh.prio_hint.load(Ordering::SeqCst) != 0;
    if !sh.inbound.is_empty() || had_hint {
        if had_hint {
            sh.prio_hint.store(0, Ordering::SeqCst);
        }
        // SAFETY: `ProcCell.sh` is disjoint from `ProcCell.p` and lives for the
        // duration of this running process.
        if unsafe { handle_signals(p, &sh.inbound) } != 0 {
            crate::trace::system::message_queue_changed(p);
        }
    }
}

/// Applies all signals of `queue`; how many there were.
///
/// # Safety
/// `queue` is no part of `p`, and lives as long as this runs.
#[inline(never)]
unsafe fn handle_signals(p: &mut Process, queue: *const crate::mailbox::SignalQueue) -> usize {
    // SAFETY: the caller's. `drain_all` detaches the chain before invoking `handle_signal`, so any
    // re-entrant push is lock-free.
    unsafe { (*queue).drain_all(|signal| handle_signal(p, signal)) }
}

fn kill_with(p: &mut Process, reason: OwnedTerm) {
    if p.pending_exit.is_none() {
        p.pending_exit = crate::process::PendingExit::Some(reason);
    } else {
        p.drop_copy(reason.frag);
    }
}

fn handle_signal(p: &mut Process, s: Signal) {
    match s {
        Signal::ProcessRequest(request) => {
            if p.pending_exit.is_some() {
                p.shared().inbound.push(Signal::ProcessRequest(request));
            } else {
                request.run(Some(p));
            }
        }
        Signal::SystemTask(task) => p.system_tasks.push(task),
        Signal::LiteralSweep => p.pending_work |= WORK_LITERAL_SWEEP,
        Signal::RequestComplete => {}
        // The process has ended for whoever sent a signal after the one that ends it, though it may still
        // look at the messages it has: no message, and no change that the message would have told of.
        Signal::Msg(msg) | Signal::AliasMsg { msg, .. } | Signal::PrioMsg { msg, .. }
        | Signal::Foreign { msg, .. } if p.pending_exit.is_some() => p.discard_copy(msg.frag),
        Signal::MsgBatch { frag, .. } if p.pending_exit.is_some() => p.discard_copy(frag),
        Signal::InlineMsg(_) if p.pending_exit.is_some() => {}
        Signal::MonitorDown { reason, .. } | Signal::Exit { reason, .. } if p.pending_exit.is_some() => {
            p.drop_copy(reason.frag);
        }
        Signal::Msg(mut m) => {
            if p.mbox.data() == MessageQueueData::OnHeap && p.max_heap.size() == 0 {
                if let Some(root) = m.frag.try_relocate_into_young(m.term, p) {
                    m = OwnedTerm::on_receiver_heap(root);
                }
            }
            p.enqueue_msg(m, false);
        }
        Signal::InlineMsg(msg) => {
            let words = msg.words();
            let owned = if p.has_room_for_message(words) {
                OwnedTerm::on_receiver_heap(msg.materialize(p))
            } else {
                OwnedTerm::build_with_capacity(words, |frag| msg.materialize(frag))
            };
            p.enqueue_msg(owned, false);
        }
        Signal::MsgBatch { mut frag, mut terms } => {
            if p.mbox.data() == crate::mailbox::MessageQueueData::OnHeap {
                if p.max_heap.size() != 0 || !frag.try_relocate_batch_into_young(&mut terms, p) {
                    p.attach_frag(frag);
                }
                for term in terms {
                    p.enqueue_msg(OwnedTerm::on_receiver_heap(term), false);
                }
            } else {
                for term in terms {
                    p.enqueue_msg(OwnedTerm::copy_of(term), false);
                }
            }
        }
        Signal::AliasMsg { alias, mut msg } => {
            if p.aliases.iter().any(|a| a.0 == alias) {
                if p.mbox.data() == MessageQueueData::OnHeap && p.max_heap.size() == 0 {
                    if let Some(root) = msg.frag.try_relocate_into_young(msg.term, p) {
                        msg = OwnedTerm::on_receiver_heap(root);
                    }
                }
                p.enqueue_msg(msg, false);
                alias_replied(p, alias);
            } else {
                p.discard_copy(msg.frag);
            }
        }
        Signal::PrioMsg { alias, mut msg } => {
            if let Some(&(_, alias_priority)) = p.aliases.iter().find(|a| a.0 == alias) {
                if p.mbox.data() == MessageQueueData::OnHeap && p.max_heap.size() == 0 {
                    if let Some(root) = msg.frag.try_relocate_into_young(msg.term, p) {
                        msg = OwnedTerm::on_receiver_heap(root);
                    }
                }
                p.enqueue_msg(msg, alias_priority);
                alias_replied(p, alias);
            } else {
                p.discard_copy(msg.frag);
            }
        }
        Signal::Foreign { alias: None, msg, .. } => p.enqueue_foreign(msg, false),
        Signal::Foreign { alias: Some(alias), priority, msg } => {
            if let Some(&(_, alias_priority)) = p.aliases.iter().find(|a| a.0 == alias.get()) {
                p.enqueue_foreign(msg, priority && alias_priority);
                alias_replied(p, alias.get());
            } else {
                p.discard_copy(msg.frag);
            }
        }
        Signal::Exit { from, reason, kind } => handle_exit(p, from, reason, kind),
        // Signals after the one that ends the process find it gone: `noproc`, not its exit reason.
        // Its exit answers them, once its name and its other links are gone too.
        signal @ (Signal::Link { .. } | Signal::Monitor { .. }) if p.pending_exit.is_some() => {
            p.shared().inbound.push(signal);
        }
        Signal::Remote(signal)
            if p.pending_exit.is_some()
                && matches!(*signal, RemoteSignal::Link { .. } | RemoteSignal::SpawnReply { .. }) =>
        {
            p.shared().inbound.push(Signal::Remote(signal));
        }
        Signal::Remote(signal)
            if p.pending_exit.is_some() && matches!(*signal, RemoteSignal::Exit { .. }) =>
        {
            if let RemoteSignal::Exit { reason, .. } = *signal {
                p.drop_copy(reason.frag);
            }
        }
        Signal::Link { from } => {
            if from.is_local_port() && !p.ports.contains(&from.port_id()) {
                p.ports.push(from.port_id());
            }
            if p.add_link(from, None) {
                crate::trace::procs::procs(p.shared(), p.pid(), "getting_linked", from);
            }
        }
        Signal::Unlink { from } => {
            if from.is_local_port() {
                p.ports.retain(|&id| id != from.port_id());
            }
            if p.remove_link(from).is_some() {
                crate::trace::procs::procs(p.shared(), p.pid(), "getting_unlinked", from);
            }
        }
        Signal::Monitor {
            from,
            ref_id,
            priority,
        } => p.monitors.push(MonEntry::In {
            ref_id,
            watcher: from,
            priority,
        }),
        Signal::MonitorDown { ref_id, reason } => {
            if let Some(MonEntry::Out {
                target,
                registered_name,
                tag,
                priority,
                ..
            }) = remove_monitor(p, ref_id)
            {
                let long_tag = (tag == LONG_TAG).then(|| p.monitors.take_tag(ref_id));
                let msg = down_msg(p, ref_id, target, registered_name, tag, long_tag, reason);
                p.enqueue_msg(msg, priority);
            } else {
                p.drop_copy(reason.frag);
            }
        }
        Signal::Demonitor { ref_id, .. } => p
            .monitors
            .retain(|m| !matches!(m, MonEntry::In { ref_id: r, .. } if *r == ref_id)),
        Signal::Remote(signal) => match *signal {
            RemoteSignal::Link { from } => {
                // The peer's fragment becomes part of the heap: the link list is a GC root.
                let OwnedTerm { term: peer, frag } = from;
                p.attach_frag(frag);
                if p.add_link(peer, None) {
                    crate::trace::procs::procs(p.shared(), p.pid(), "getting_linked", peer);
                }
            }
            RemoteSignal::Unlink { from } => {
                if p.remove_link(from.term).is_some() {
                    crate::trace::procs::procs(p.shared(), p.pid(), "getting_unlinked", from.term);
                }
            }
            RemoteSignal::Exit { from, reason, link } => {
                let kind = if link {
                    ExitKind::Link
                } else {
                    ExitKind::Direct {
                        kill_self_on_normal: false,
                    }
                };
                handle_exit(p, from.term, reason, kind);
                drop(from);
            }
            RemoteSignal::SpawnReply {
                ref_id,
                result,
                link,
                monitor,
                monitor_requested,
                monitor_tag,
                priority,
                tag,
            } => {
                // The fragment becomes part of the heap: the link list and the monitors are
                // GC roots.
                let OwnedTerm { term: result, frag } = result;
                p.attach_frag(frag);
                let spawned = result.is_pid();
                if spawned && link && p.add_link(result, None) {
                    crate::trace::procs::procs(p.shared(), p.pid(), "link", result);
                }
                if spawned && monitor {
                    let tag = match monitor_tag {
                        None => crate::atom!("DOWN"),
                        Some(tag) if is_long(&tag) => {
                            p.monitors.keep_tag(ref_id, tag);
                            LONG_TAG
                        }
                        Some(tag) => {
                            p.attach_frag(tag.frag);
                            tag.term
                        }
                    };
                    p.monitors.push(MonEntry::Out {
                        ref_id,
                        target: result,
                        registered_name: None,
                        tag,
                        priority,
                    });
                } else if monitor_requested {
                    // No monitor came with the reply (an error, or the other node set none
                    // up): its tag and its alias go.
                    if let Some(tag) = monitor_tag {
                        p.drop_copy(tag.frag);
                    }
                    forget_spawn_monitor(p, ref_id);
                }
                if let Some(tag) = tag {
                    let owner = if monitor { p.id } else { 0 };
                    let msg = OwnedTerm::build(|f| {
                        let tag = heap::copy_term(tag.term, f);
                        let reference = heap::make_ref(f, ref_id, owner);
                        let outcome = if spawned { Eterm::OK } else { Eterm::ERROR };
                        let result = heap::copy_term(result, f);
                        heap::make_tuple(f, &[tag, reference, outcome, result])
                    });
                    p.enqueue_msg(msg, false);
                }
            }
        },
    }
}

/// A message came through `alias`: the first one ends a `reply_demonitor` alias, with its monitor,
/// and a `reply` alias.
fn alias_replied(p: &mut Process, alias: u64) {
    let mode = p.monitor_aliases.iter().find(|m| m.0 == alias).map(|m| m.1);
    match mode {
        Some(AliasMode::ReplyDemonitor) => {
            demonitor_id(p, alias);
        }
        Some(AliasMode::Reply) => {
            remove_alias(p, alias);
        }
        _ => {}
    }
}

/// Applies an exit signal from `from` (a link exit for [`ExitKind::Link`]).
fn handle_exit(p: &mut Process, from: Eterm, reason: OwnedTerm, kind: ExitKind) {
    let port_closed = matches!(kind, ExitKind::PortClosed);
    let (linked, priority, kill_self_on_normal) = match kind {
        ExitKind::Link | ExitKind::PortClosed => {
            if from.is_local_port() {
                // A port exits only once it has closed.
                p.ports.retain(|&id| id != from.port_id());
            }
            let Some(link) = p.remove_link(from) else {
                return p.drop_copy(reason.frag);
            };
            (true, link.priority, false)
        }
        ExitKind::Direct {
            kill_self_on_normal,
        } => (false, false, kill_self_on_normal),
        ExitKind::Alias { id, priority } => {
            let Some(&(_, alias_priority)) = p.aliases.iter().find(|alias| alias.0 == id)
            else {
                return p.drop_copy(reason.frag);
            };
            (false, priority && alias_priority, false)
        }
    };
    let r = reason.term;
    if !linked && r == Eterm::KILL {
        kill_with(p, OwnedTerm::immediate(Eterm::KILLED));
    } else if p.trap_exit
        || (linked
            && !port_closed
            && from.is_port()
            && r == Eterm::NORMAL
            && crate::exports::is_first_process(p))
    {
        let msg = exit_msg(p, from, reason);
        p.enqueue_msg(msg, priority);
    } else if r != Eterm::NORMAL || kill_self_on_normal {
        kill_with(p, reason);
    }
}

/// Answers link/monitor requests that reached an already-dead process.
pub fn answer_dead_signals(id: u64, sigs: Vec<Signal>) {
    for signal in sigs {
        answer_dead_signal(id, signal, None);
    }
}

/// `exiting` is the exit reason of a process still exiting; `None` once it is gone.
fn answer_dead_signal(id: u64, signal: Signal, exiting: Option<Eterm>) {
    let me = Eterm::from_pid(id);
    let noproc = crate::atom!("noproc");
    match signal {
        Signal::ProcessRequest(request) | Signal::SystemTask(request) => request.run(None),
        Signal::Link { from } => send_exit(me, from, noproc, true),
        Signal::Remote(signal) => match *signal {
            RemoteSignal::Link { from } => send_exit(me, from.term, noproc, true),
            // The connection holds the link and the monitor of a spawn the process did not
            // live to see: end them as the process's own exit does, with its exit reason
            // (OTP `handle_dist_spawn_reply_exiting`).
            RemoteSignal::SpawnReply {
                ref_id,
                result,
                link,
                monitor,
                ..
            } => {
                if link && result.term.is_pid() {
                    send_exit(me, result.term, exiting.unwrap_or(noproc), true);
                }
                if monitor && result.term.is_pid() {
                    demonitor_remote(me, ref_id, result.term);
                }
            }
            _ => {}
        },
        Signal::Monitor {
            from,
            ref_id,
            priority,
        } if from.is_local_pid() => {
            send_monitor_down(from, ref_id, noproc, priority);
        }
        _ => {}
    }
}

pub fn link(p: &mut Process, target: Eterm) {
    link_with_priority(p, target, false);
}

/// Links `p` and `target`. Not if `target` is a process of another scope: whether it is not.
pub(crate) fn link_with_priority(p: &mut Process, target: Eterm, priority: bool) -> bool {
    if target == p.pid() || !p.add_link(target, Some(priority)) {
        return true;
    }
    crate::trace::procs::procs(p.shared(), p.pid(), "link", target);
    if target.is_local_pid() {
        match p.scope.find(target.pid_id()) {
            Some(c) => push_signal(&c, Signal::Link { from: p.pid() }, false),
            None if p.scope.is_foreign(target.pid_id()) => {
                p.remove_link(target);
                return false;
            }
            None => p.shared().inbound.push(Signal::Exit {
                from: target,
                reason: OwnedTerm::immediate(crate::atom!("noproc")),
                kind: ExitKind::Link,
            }),
        }
    } else if target.is_local_port() {
        crate::port::link(target, p.pid());
    } else if target.is_pid() {
        let linked = if scope::current().reaches_nodes() {
            crate::dist::control::link(p.pid(), target)
        } else {
            Err(crate::atom!("noconnection"))
        };
        if let Err(reason) = linked {
            failed_remote_link(p, target, reason);
        }
    }
    true
}

pub fn unlink(p: &mut Process, target: Eterm) {
    let linked = p.remove_link(target).is_some();
    if linked {
        crate::trace::procs::procs(p.shared(), p.pid(), "unlink", target);
    }
    if target.is_local_pid() {
        if let Some(c) = p.scope.find(target.pid_id()) {
            push_signal(&c, Signal::Unlink { from: p.pid() }, false);
        }
    } else if target.is_local_port() {
        crate::port::unlink(target, p.pid());
    } else if target.is_pid() && linked && scope::current().reaches_nodes() {
        crate::dist::control::unlink(p.pid(), target);
    }
}

fn monitored_local_name(target: Eterm) -> Option<Eterm> {
    if target.is_atom() {
        return Some(target);
    }
    if !target.is_tuple() {
        return None;
    }
    match target.tuple_elems() {
        [name, node] if name.is_atom() && *node == crate::term::local_node() => Some(*name),
        _ => None,
    }
}

/// A `{Name, Node}` of another node is one only while this node is distributed, as in OTP.
pub(crate) fn is_process_monitor_target(target: Eterm) -> bool {
    target.is_pid()
        || monitored_local_name(target).is_some()
        || (target.is_tuple()
            && matches!(target.tuple_elems(), [name, node] if name.is_atom() && node.is_atom())
            && crate::term::local_node() != crate::atom!("nonode@nohost"))
}

/// Whether a monitor's resolved target is on another node: a pid of another node, or the
/// `{Name, Node}` of another node (a local one resolves to a pid or a name).
fn is_remote_monitor_target(target: Eterm) -> bool {
    (target.is_pid() && !target.is_local_pid()) || target.is_tuple()
}

/// Ends monitor `ref_id` of `watcher` on a target of another node (`DEMONITOR_P`).
fn demonitor_remote(watcher: Eterm, ref_id: u64, target: Eterm) {
    if scope::current().reaches_nodes() {
        crate::dist::control::demonitor(watcher, ref_id, target);
    }
}

/// `monitor(process, Target)`; returns the monitor reference.
pub fn monitor(p: &mut Process, target: Eterm) -> Eterm {
    monitor_tagged(p, target, None, false)
}

/// `monitor(process, Target)`, with optional custom `'DOWN'` tag (`{tag, Tag}`)
/// and EEP-76 `priority` delivery.
pub fn monitor_tagged(
    p: &mut Process,
    target: Eterm,
    tag: Option<Eterm>,
    priority: bool,
) -> Eterm {
    let rid = new_ref_id();
    let mref = heap::make_ref(p, rid, p.id);
    monitor_as(p, rid, target, tag, priority);
    mref
}

/// Has `p` monitor `target` as monitor `rid`.
#[inline(always)]
pub(crate) fn monitor_as(p: &mut Process, rid: u64, target: Eterm, tag: Option<Eterm>, priority: bool) {
    let registered_name = monitored_local_name(target);
    let resolved = registered_name.map_or(target, |name| {
        whereis_in(p.scope, name).filter(|id| id.is_local_pid()).unwrap_or(name)
    });
    // OTP's next monitor of a local process brings the `'DOWN'`s waiting for the switch forward.
    if resolved.is_local_pid() && resolved != p.pid() {
        send_late_downs(p);
    }
    p.monitors.push(MonEntry::Out {
        ref_id: rid,
        target: resolved,
        registered_name: registered_name.map(Eterm::atom_id),
        tag: tag.unwrap_or(crate::atom!("DOWN")),
        priority,
    });
    let failure = if is_remote_monitor_target(resolved) {
        if scope::current().reaches_nodes() {
            crate::dist::control::monitor(p.pid(), rid, resolved).err()
        } else {
            Some(crate::atom!("noconnection"))
        }
    } else if resolved.is_local_port() {
        (!crate::port::monitor(resolved, p.pid(), rid)).then_some(crate::atom!("noproc"))
    } else {
        let alive = resolved.is_local_pid()
            && match p.scope.find(resolved.pid_id()) {
                Some(c) => {
                    let signal = Signal::Monitor {
                        from: p.pid(),
                        ref_id: rid,
                        priority,
                    };
                    push_signal(&c, signal, false);
                    true
                }
                None => scope::watch(p.pid(), resolved.pid_id(), rid, priority),
            };
        (!alive).then_some(crate::atom!("noproc"))
    };
    // The `'DOWN'` is a signal as any other: until the process takes it, the monitor is there for
    // `demonitor/2` to remove, and so is its alias.
    if let Some(reason) = failure {
        if resolved.is_local_pid() && registered_name.is_none() {
            p.late_downs.push((rid, priority));
        } else {
            send_monitor_down(p.pid(), rid, reason, priority);
        }
    }
}

/// Sends `p` the `noproc` `'DOWN'`s of its monitors on pids that were already gone. As in OTP
/// 29.1.2 they come once it is scheduled out, yields or monitors another local process: what the
/// process sent itself before that is ahead of them, and `receive ... after 0` does not see them.
pub(crate) fn send_late_downs(p: &mut Process) {
    for (ref_id, priority) in std::mem::take(&mut p.late_downs) {
        send_monitor_down(p.pid(), ref_id, crate::atom!("noproc"), priority);
    }
}

/// `monitor(time_offset, clock_service)`: this runtime never changes its time offset, so the
/// monitor only waits to be removed.
pub(crate) fn monitor_time_offset(p: &mut Process, tag: Option<Eterm>, priority: bool) -> Eterm {
    let rid = new_ref_id();
    p.monitors.push(MonEntry::Out {
        ref_id: rid,
        target: crate::atom!("clock_service"),
        registered_name: None,
        tag: tag.unwrap_or(crate::atom!("DOWN")),
        priority,
    });
    heap::make_ref(p, rid, p.id)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DemonitorOutcome {
    /// Monitor was active on a live local port and synchronously removed under the port
    /// lock before any `'DOWN'` signal could be emitted; `[flush]` needs no mailbox scan.
    RemovedLivePort,
    /// Monitor was removed (process or already-closed port); a `'DOWN'` may be in flight.
    Removed,
    /// No active monitor with this ref was found.
    NotFound,
}

/// `demonitor(Ref)`.
pub fn demonitor(p: &mut Process, mref: Eterm) -> bool {
    demonitor_checked(p, mref) != DemonitorOutcome::NotFound
}

pub(crate) fn demonitor_checked(p: &mut Process, mref: Eterm) -> DemonitorOutcome {
    if !mref.is_local_ref() {
        return DemonitorOutcome::NotFound;
    }
    demonitor_id(p, mref.word(0))
}

/// Is monitor `rid` (created by this process) still active?
#[cfg(test)]
fn has_monitor(p: &Process, rid: u64) -> bool {
    p.monitors
        .iter()
        .any(|m| matches!(m, MonEntry::Out { ref_id, .. } if *ref_id == rid))
}

/// The monitor a spawn request of `p` asked for that no spawn will bring (it failed, or
/// the request was abandoned): its `'DOWN'` tag and its alias go.
pub(crate) fn forget_spawn_monitor(p: &mut Process, ref_id: u64) {
    if let Some(MonEntry::Out { tag: LONG_TAG, .. }) = remove_monitor(p, ref_id) {
        discard_tag(p, ref_id);
    }
}

/// Gives back the long tag of a monitor that was removed.
#[cold]
fn discard_tag(p: &mut Process, ref_id: u64) {
    let tag = p.monitors.take_tag(ref_id);
    p.discard_copy(tag.frag);
}

/// Removes monitor `rid`. If its entry has [`LONG_TAG`], the caller takes the tag.
fn remove_monitor(p: &mut Process, rid: u64) -> Option<MonEntry> {
    // A `monitor/3` alias in `demonitor` / `reply_demonitor` mode goes with the monitor.
    if let Some(i) = p.monitor_aliases.iter().position(|m| m.0 == rid) {
        if !matches!(p.monitor_aliases[i].1, AliasMode::ExplicitUnalias | AliasMode::Reply) {
            p.monitor_aliases.swap_remove(i);
            p.aliases.retain(|a| a.0 != rid);
        }
    }
    p.monitors.remove_out(rid)
}

pub(crate) fn demonitor_id(p: &mut Process, rid: u64) -> DemonitorOutcome {
    if let Some(MonEntry::Out { target, tag, .. }) = remove_monitor(p, rid) {
        if tag == LONG_TAG {
            discard_tag(p, rid);
        }
        if target.is_local_port() {
            return if crate::port::demonitor(target, rid) {
                DemonitorOutcome::RemovedLivePort
            } else {
                DemonitorOutcome::Removed
            };
        } else if target.is_local_pid() {
            if let Some(c) = p.scope.find(target.pid_id()) {
                push_signal(
                    &c,
                    Signal::Demonitor {
                        from: p.pid(),
                        ref_id: rid,
                    },
                    false,
                );
            } else {
                scope::unwatch(p.pid(), target.pid_id(), rid);
            }
        } else if is_remote_monitor_target(target) {
            demonitor_remote(p.pid(), rid, target);
        }
        return DemonitorOutcome::Removed;
    }
    DemonitorOutcome::NotFound
}

/// `alias/0,1`: `reply` for one that ends with the first message through it.
pub fn alias(p: &mut Process, priority: bool, reply: bool) -> Eterm {
    let rid = new_ref_id();
    p.aliases.push((rid, priority));
    if reply {
        p.monitor_aliases.push((rid, AliasMode::Reply));
    }
    heap::make_ref(p, rid, p.id)
}

pub fn unalias(p: &mut Process, r: Eterm) -> bool {
    if !r.is_local_ref() {
        return false;
    }
    remove_alias(p, r.word(0))
}

fn remove_alias(p: &mut Process, id: u64) -> bool {
    let before = p.aliases.len();
    p.aliases.retain(|a| a.0 != id);
    p.monitor_aliases.retain(|a| a.0 != id);
    before != p.aliases.len()
}

// ------------------------------------------------------------------------------------------
// Receive
// ------------------------------------------------------------------------------------------

/// `receive ... after` timers found dead in the wheel: fired for a wait that had already ended,
/// or (on Wasm) skipped as the next deadline. Waits remove their timers when they end, so on
/// Wasm (one thread) this stays 0. On native with several schedulers it can be above 0, and
/// harmlessly so: `run_timers` takes due timers out under the wheel lock and fires them after
/// releasing it, and in between another scheduler may end the wait; `wait_gen` makes such a
/// fire a no-op. The soft real-time gate asserts 0 on one scheduler.
pub(crate) static STALE_RECV_TIMERS: AtomicU64 = AtomicU64::new(0);

/// `receive ... after`, `send_after` and `start_timer` timers in every scheduler's wheel (not
/// the native schedulers' own heap maintenance timers). Walks the wheels: for tests.
pub(crate) fn timer_wheel_len() -> usize {
    runtime()
        .schedulers
        .iter()
        .map(|s| {
            let wheel = s.timers.lock().unwrap_or_else(|e| e.into_inner());
            wheel
                .pending_timers()
                .filter(|timer| {
                    matches!(timer.kind, TimerKind::Recv { .. } | TimerKind::Send { .. })
                })
                .count()
        })
        .sum()
}

/// Ends the process's `receive ... after` wait, if one is armed: a new wait generation makes
/// a timer that already fired harmless, and the timer itself leaves the wheel. Returns whether
/// a wait was armed.
pub(crate) fn disarm_recv_timer(p: &mut Process) -> bool {
    let Some(gen) = p.recv_timer.take() else {
        return false;
    };
    p.shared().wait_gen.fetch_add(1, Ordering::SeqCst);
    let (sched, node) = std::mem::replace(&mut p.recv_timer_at, (0, NO_TIMER));
    if let Some(sched) = runtime().schedulers.get(sched) {
        sched.remove_recv_timer(node, p.id, gen);
    }
    true
}

/// Removes the peeked message (receive matched), disarms the receive timer and attaches the
/// message fragment to the heap. Returns the message term.
pub fn recv_remove(p: &mut Process) -> Eterm {
    p.paused_recv_ms = None;
    disarm_recv_timer(p);
    match p.mbox.remove() {
        Some(m) => {
            let t = m.term;
            #[cfg(all(test, not(target_arch = "wasm32")))]
            crate::rt_calls::happened(p.id, || crate::rt_calls::Event::Received(crate::rt_calls::show(t)));
            p.attach_frag(m.frag);
            crate::trace::system::message_queue_changed(p);
            t
        }
        None => Eterm::THE_NON_VALUE,
    }
}

pub(crate) fn pause_recv_timer(process: &mut Process) {
    if disarm_recv_timer(process) {
        process.paused_recv_ms = Some(
            process
                .recv_timer_deadline
                // (Rounded down: the time that has not been waited is still to be waited.)
                .saturating_sub(runtime().now_ms()),
        );
    }
}

/// Body of `receive` waiting: 1 = a message came, 0 = timed out, [`BLOCK`] = suspend.
/// `timeout_ms < 0` means `infinity`; 0 times out at once, without looking for new messages. What
/// counts as come is [`crate::mailbox::MsgQueue::wait_is_over`]'s. The poll a wait begins with, where no
/// scan came to its end before, always suspends: also when the timer, that of the wait a message has just
/// ended, is over ([`park_process`] then has the process run again at once). At any other poll a timer
/// that is over ends the wait, also when a message has come (OTP 29.1.2): otherwise one that comes each
/// time while the process is suspended would keep it from ever ending.
pub fn recv_wait_body(p: &mut Process, timeout_ms: i64) -> u64 {
    fetch_signals(p);
    if p.pending_exit.is_some() {
        return exit_helper(p);
    }
    // A zero timeout ends the wait whatever `fetch_signals` just brought: the scan already found
    // the mailbox empty, and OTP's `wait_timeout` with 0 goes straight to the `after` branch
    // (`msg_instrs.tab` `wait.src`). A message that came since is there for the next receive.
    if timeout_ms == 0 {
        p.mbox.reset();
        return 0;
    }
    let sh = p.shared();
    if !p.mbox.wait_begins() {
        match p.recv_timer {
            Some(g) if sh.timed_out.load(Ordering::SeqCst) == g => {
                // The timer fired: the wheel no longer holds it.
                p.recv_timer = None;
                p.recv_timer_at = (0, NO_TIMER);
                sh.wait_gen.fetch_add(1, Ordering::SeqCst);
                p.mbox.reset();
                return 0;
            }
            // No time was left when the process was suspended (`pause_recv_timer`).
            None if p.paused_recv_ms == Some(0) => {
                p.paused_recv_ms = None;
                p.mbox.reset();
                return 0;
            }
            _ => {}
        }
        if p.mbox.wait_is_over() {
            return 1;
        }
    }
    if p.recv_timer.is_none() {
        let timeout = p
            .paused_recv_ms
            .take()
            .or_else(|| u64::try_from(timeout_ms).ok());
        if let Some(timeout) = timeout {
            let g = sh.wait_gen.fetch_add(1, Ordering::SeqCst) + 1;
            p.recv_timer = Some(g);
            let deadline = runtime().now_ms_up().saturating_add(timeout);
            #[cfg(target_arch = "wasm32")]
            let deadline = deadline.min(NO_TIMER_DEADLINE - 1);
            p.recv_timer_deadline = deadline;
            let sched = current_scheduler(p);
            p.recv_timer_at = (sched.id, sched.add_recv_timer(deadline, p.id, g));
        }
    }
    p.yield_reason = Y_WAIT;
    BLOCK
}

// ------------------------------------------------------------------------------------------
// Timers (`send_after`, `start_timer`, `cancel_timer`)
// ------------------------------------------------------------------------------------------

/// Schedules `msg` to `dest` after `ms`; returns the timer reference id.
pub fn send_after(ms: u64, dest: Eterm, msg: OwnedTerm) -> u64 {
    send_after_with_id(new_ref_id(), ms, dest, msg)
}

/// Schedules `msg` to `dest` after `ms` under a caller-allocated reference id `tref`
/// (used by `erlang:start_timer/3,4` so `{timeout, TRef, Msg}` embeds `TRef` directly
/// without a secondary alias map).
pub(crate) fn send_after_with_id(tref: u64, ms: u64, dest: Eterm, msg: OwnedTerm) -> u64 {
    let rt = runtime();
    let scope = scope::current();
    debug_assert!(
        !scope
            .timer_refs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains_key(&tref),
        "send_after_with_id called with duplicate tref {tref}"
    );
    // 0 is over at once, not at the next millisecond (`get_timeout_pos` of OTP's `erl_hl_timer.c`).
    let now = if ms == 0 { rt.now_ms() } else { rt.now_ms_up() };
    #[cfg(target_arch = "wasm32")]
    let deadline = now.saturating_add(ms).min(NO_TIMER_DEADLINE - 1);
    #[cfg(not(target_arch = "wasm32"))]
    let deadline = now + ms;
    let cur = SCHED_ID.with(|s| s.get());
    let idx = if cur < rt.schedulers.len() {
        cur
    } else {
        rt.rr.fetch_add(1, Ordering::Relaxed) % rt.schedulers.len()
    };
    rt.schedulers[idx].add_send_timer(scope, deadline, tref, dest, msg);
    tref
}

/// Cancels a timer; returns the remaining milliseconds if it was still pending.
pub fn cancel_timer(tref: u64) -> Option<u64> {
    let rt = runtime();
    let timer = scope::current()
        .timer_refs
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&tref)?;
    rt.schedulers[timer.scheduler].remove_send_timer(timer.node, tref);
    timer.remaining(rt.now_ms_up())
}

pub fn read_timer(tref: u64) -> Option<u64> {
    let rt = runtime();
    let timer = *scope::current()
        .timer_refs
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&tref)?;
    timer.remaining(rt.now_ms_up())
}

// ------------------------------------------------------------------------------------------
// Exit
// ------------------------------------------------------------------------------------------

/// Records a terminal slice outcome. The reason is already owned by the
/// process, so the scheduler can finalize it after the execution stack returns.
pub(crate) fn mark_exit(p: &mut Process) {
    if let Some(reason) = p.pending_exit.take() {
        p.exit_reason = Some(reason);
    }
    p.yield_reason = Y_EXIT;
}

/// Terminal result of a helper. Native targets leave their process stack at
/// this boundary. A stackless caller receives BLOCK and returns to its driver.
pub(crate) fn exit_helper(p: &mut Process) -> u64 {
    mark_exit(p);
    #[cfg(not(target_arch = "wasm32"))]
    leave_process_stack(p);
    #[cfg(target_arch = "wasm32")]
    return BLOCK;
}

/// Terminates a stackful Rust `Proc` body. In an unwinding build this unwinds it to
/// `rust_entry`, running its destructors. An aborting build (the `runtime` archive programs
/// link, on every target) cannot leave a Rust body's frames, so there a Rust body that is
/// killed must return by itself when its `Proc` calls report the pending exit (as the
/// distribution port receiver does with [`Proc::receive_any_or_exit`]); reaching this from one
/// is a broken invariant of the runtime and ends the instance ([`leave_process_stack`]).
#[cfg(not(target_arch = "wasm32"))]
pub fn die_now(p: &mut Process) -> ! {
    mark_exit(p);
    leave_process_stack(p)
}

#[cfg(not(target_arch = "wasm32"))]
fn leave_process_stack(p: &mut Process) -> ! {
    let sp = asm_ctx::current_sp();
    if matches!(p.entry, Entry::Rust(_)) && sp >= p.stack_lo() && sp < p.stack_hi() {
        #[cfg(panic = "unwind")]
        std::panic::resume_unwind(Box::new(KillToken));
        // Invariant: a Rust `Proc` body in an aborting build returns by itself when it is
        // killed ([`die_now`]); switching out would leave its frames and their resources.
        #[cfg(not(panic = "unwind"))]
        panic!("a Rust process body was killed mid-body in an aborting build");
    }
    unsafe { beamrt_ctx_switch_out(p.ctx_ptr()) };
    unreachable!("exited process resumed");
}

const EXIT_WORK_PER_SLICE: usize = 256;
const EXIT_REDS_PER_WORK: u64 = 16;
/// What is given of the reason of a process that is gone in the turn in which it goes, at least.
const REST_WORK: usize = 16;
/// Memory given back to the system for one work, 4 us of a turn: 1 MiB, which takes Linux up to
/// 0.2 ms, is what an island's process may do in a turn.
pub(crate) const EXIT_BYTES_PER_WORK: usize = 16 * 1024;

/// Releases everything a process owns and notifies links/monitors. Runs on a scheduler
/// thread after the process switched out for the last time (or was killed while queued).
pub(crate) struct ExitState {
    /// Its term may be in the heap of the process, for as long as `long` is still to copy it.
    pub(crate) reason: OwnedTerm,
    long: Option<Box<LongReason>>,
    table: Option<crate::ets::TableDrain>,
    insertion: Option<Box<crate::ets::Batch>>,
    update: Option<Box<crate::bif_ext::ElementUpdate>>,
    unfinished: Option<Box<Unfinished>>,
    ets_done: bool,
    #[cfg(not(target_os = "wasi"))]
    cancel_monitor: usize,
    link: usize,
    monitor: usize,
    foreign_down: Option<Box<dyn scope::AcrossDown>>,
    port: usize,
    fragment: Option<heap::FragmentCleanup>,
    /// A large block of the heap that is given back in steps.
    block: Option<heap::Block>,
    signals: Option<crate::mailbox::SignalCleanup>,
    cleanup: bool,
    /// What is left of the reason of a process that is gone.
    rest: Option<heap::FragmentCleanup>,
}

/// The reason a process that switched out with `Y_EXIT` exits with: an explicit exit reason, else
/// a pending exit signal, else, for a compiled entry that returned `THE_NON_VALUE` with a recorded
/// class, the uncaught exception; else `normal`. In particular a compiled entry that returned
/// `THE_NON_VALUE` with class `EXC_NONE` exits `normal` (`MachEv.Ends.nonValueNormal`).
fn exit_reason_at_exit(p: &mut Process) -> (OwnedTerm, Option<Box<LongReason>>) {
    // A compiled entry that returned THE_NON_VALUE propagated an uncaught exception.
    let compiled = matches!(p.entry, Entry::Compiled(_));
    #[cfg(target_arch = "wasm32")]
    let compiled = compiled || matches!(p.entry, Entry::Boot(_));
    let uncaught =
        compiled && p.ret_val == abi::TERM_THE_NON_VALUE && p.ctx.exc_class != abi::EXC_NONE;
    if let Some(reason) = p.exit_reason.take().or_else(|| p.pending_exit.take()) {
        let long = LongReason::of(&reason);
        return (reason, long);
    }
    if !uncaught {
        return (OwnedTerm::immediate(Eterm::NORMAL), None);
    }
    let (reason, copied) = crate::exports::uncaught_exit_reason(p, SHORT_COPY);
    let report = p.ctx.exc_class != abi::EXC_EXIT;
    if !copied {
        return (reason, Some(LongReason::uncaught(report)));
    }
    if report {
        crate::system_logger::process_error(p, reason.term);
    }
    (reason, None)
}

fn finalize(pr: ProcRef, reason: OwnedTerm, work: usize) {
    let long = LongReason::of(&reason);
    let ending = begin_exit(&pr, reason, long);
    finalize_with(pr, ending, work);
}

/// What of an exit a scheduler does in the turn that ended the process: all of it for a process with
/// little. (On a dirty thread none is.)
#[cfg(not(target_arch = "wasm32"))]
const EXIT_WORK_AT_ONCE: usize = 32;

/// Does so much of the exit, and leaves the rest to turns of its own.
fn finalize_with(pr: ProcRef, mut ending: ExitState, mut work: usize) {
    if work == 0 || !ending.run(&pr, &mut work) {
        let p = unsafe { pr.proc_mut() };
        p.exit_state = Some(Box::new(ending));
        // Keep the registry entry pinned for literal-slab reclamation until the
        // last notification, while live process lookups already exclude it.
        enqueue(pr);
    }
}

/// `long` if the reason is, or is still in the heap of the process.
fn begin_exit(pr: &ProcRef, reason: OwnedTerm, mut long: Option<Box<LongReason>>) -> ExitState {
    let p = unsafe { pr.proc_mut() };
    #[cfg(all(test, not(target_arch = "wasm32")))]
    crate::rt_calls::happened(p.id, || crate::rt_calls::Event::Ended);
    let me = p.pid();
    // A process that exits (or is killed) while waiting in `receive ... after` takes its timer
    // with it, and a fault injected for it and not taken.
    disarm_recv_timer(p);
    #[cfg(not(target_os = "wasi"))]
    p.clear_inet_cache();
    pr.sh.state.store(ST_EXITED, Ordering::SeqCst);
    pr.sh.alive.store(false, Ordering::SeqCst);
    crate::system_logger::process_exited(me);
    crate::trace::system::process_exited(me);
    match &mut long {
        None => crate::trace::procs::procs(&pr.sh, me, "exit", reason.term),
        Some(long) => long.trace(),
    }
    // A registration in flight sets `named` before its last look at `alive` (`register_name`):
    // after the store of `alive` above, a process that may have a name reads it under the name
    // lock, so a registration that saw it alive has already inserted (and is removed here).
    // Unnamed (`named` false): no registration has written `p.name`, so it is not read at all;
    // every access to `p.name` is under the name lock.
    let name = if pr.sh.named.load(Ordering::SeqCst) {
        let _names = p.scope.names.lock().unwrap_or_else(|e| e.into_inner());
        p.name.take()
    } else {
        None
    };
    if let Some(n) = name {
        unregister_name_of(n, me);
    }
    if matches!(p.entry, Entry::UserIo(_)) {
        crate::stdio::service_exited(me, reason.term);
    }
    crate::ets::forget_super_user(me.0);
    let trapped = p.trap.is_some();
    let unfinished = trapped.then(|| Unfinished::of(p));
    let (table, insertion, update) = if trapped { unfinished_tables(p) } else { (None, None, None) };
    ExitState {
        reason,
        long,
        table,
        insertion,
        update,
        unfinished,
        ets_done: false,
        #[cfg(not(target_os = "wasi"))]
        cancel_monitor: 0,
        link: 0,
        monitor: 0,
        foreign_down: None,
        port: 0,
        fragment: None,
        block: None,
        signals: None,
        cleanup: false,
        rest: None,
    }
}

fn finalize_slice(pr: ProcRef, mut budget: usize) -> usize {
    let initial = budget;
    let p = unsafe { pr.proc_mut() };
    let mut state = p
        .exit_state
        .take()
        .expect("exiting process has a continuation");
    if !state.run(&pr, &mut budget) {
        p.exit_state = Some(state);
        enqueue(pr);
    }
    initial.saturating_sub(budget)
}

/// Charges memory given back to the system, except for the one work each step costs anyway.
fn charge_returned(budget: &mut usize, bytes: usize) {
    *budget -= (bytes / EXIT_BYTES_PER_WORK).min(*budget - 1);
}

/// What an ending process had in the making, which nobody will see.
struct Unfinished {
    asked: Option<crate::process_request::Left>,
    send: Option<Box<copy::SendCopy>>,
    exit: Option<Box<ExitCopy>>,
    timer: Option<Box<copy::TimerCopy>>,
    tag: Option<Box<TagCopy>>,
    spawn: Option<Box<crate::exports::spawn_copy::SpawnCopy>>,
}

impl Unfinished {
    #[cold]
    fn of(p: &mut Process) -> Box<Self> {
        Box::new(Self {
            asked: crate::process_request::leave_question(p),
            send: p.take_exit_trap(crate::bif::BIF_SEND_COPY),
            exit: p.take_exit_trap(crate::bif::BIF_EXIT_COPY),
            timer: p.take_exit_trap(crate::bif::BIF_TIMER_COPY),
            tag: p.take_exit_trap(crate::bif::BIF_TAG_COPY),
            spawn: p.take_exit_trap(crate::bif::BIF_SPAWN_COPY),
        })
    }

    /// Gives back some of it; whether that is all.
    #[cold]
    fn give_back(&mut self, budget: &mut usize) -> bool {
        fn given_back<S>(part: &mut Option<S>, step: impl FnOnce(&mut S) -> bool) -> bool {
            let all = part.as_mut().is_none_or(step);
            if all {
                *part = None;
            }
            all
        }
        given_back(&mut self.asked, |left| left.abort_step(budget, EXIT_BYTES_PER_WORK))
            && given_back(&mut self.send, |copy| copy.abort_step(budget, EXIT_BYTES_PER_WORK))
            && given_back(&mut self.exit, |copy| copy.abort_step(budget, EXIT_BYTES_PER_WORK))
            && given_back(&mut self.timer, |copy| copy.abort_step(budget, EXIT_BYTES_PER_WORK))
            && given_back(&mut self.tag, |copy| copy.abort_step(budget, EXIT_BYTES_PER_WORK))
            && given_back(&mut self.spawn, |copy| copy.abort_step(budget, EXIT_BYTES_PER_WORK))
    }
}

/// A deletion, insertion or update of `ets` that an ending process was at.
#[cold]
fn unfinished_tables(
    p: &mut Process,
) -> (Option<crate::ets::TableDrain>, Option<Box<crate::ets::Batch>>, Option<Box<crate::bif_ext::ElementUpdate>>) {
    let drain: Option<Box<crate::bif_ext::EtsDrain>> = p.take_exit_trap(crate::bif::BIF_ETS_DRAIN);
    (drain.map(|drain| drain.store), p.take_exit_trap(crate::bif::BIF_ETS_INSERT), p.take_exit_trap(crate::bif::BIF_ETS_UPDATE))
}

impl ExitState {
    /// Goes on with the exit; whether it is over.
    fn run(&mut self, pr: &ProcRef, budget: &mut usize) -> bool {
        if self.rest.is_none() {
            if !self.step(&pr.sh, unsafe { pr.proc_mut() }, budget) {
                return false;
            }
            let reason = core::mem::replace(&mut self.reason, OwnedTerm::immediate(Eterm::NORMAL));
            self.rest = finish_exit(pr, reason).map(heap::FragmentCleanup::new);
            // What is small goes with the process, whatever is left of the turn.
            *budget = (*budget).max(REST_WORK);
        }
        self.rest.as_mut().is_none_or(|rest| rest.run(budget, EXIT_BYTES_PER_WORK))
    }

    fn step(&mut self, shared: &Shared, p: &mut Process, budget: &mut usize) -> bool {
        if let Some(unfinished) = &mut self.unfinished {
            if !unfinished.give_back(budget) {
                return false;
            }
            self.unfinished = None;
        }
        if !p.copy_cleanup.is_empty() && !p.drain_copy_cleanup(budget) {
            return false;
        }
        // A report in progress still borrows the exit reason.
        if self.foreign_down.is_none() && self.long.is_some() && !self.prepare_reason(p, budget) {
            return false;
        }
        let me = p.pid();
        let reason = self.reason.term;
        // Cancel pending driver operations before watchers can receive DOWN.
        #[cfg(not(target_os = "wasi"))]
        while *budget != 0 && self.cancel_monitor < p.monitors.len() {
            if let MonEntry::In {
                ref_id, watcher, ..
            } = p.monitors[self.cancel_monitor]
            {
                if watcher.is_local_port() {
                    if let Some(driver) = crate::port::inet_driver(watcher) {
                        driver.accept_caller_exited(ref_id);
                    }
                }
            }
            self.cancel_monitor += 1;
            *budget -= 1;
        }
        // Publish ETS deletion or ownership transfer before links and monitors.
        while *budget != 0 && !self.ets_done {
            // The initiator owns any private rows. A published insertion must
            // finish even if nobody else ever tries to use the table again.
            if let Some(insert) = &mut self.insertion {
                if !insert.exit(budget) {
                    return false;
                }
                self.insertion = None;
                continue;
            }
            if let Some(update) = &mut self.update {
                if !update.drain(budget) {
                    return false;
                }
                self.update = None;
                continue;
            }
            if let Some(table) = &mut self.table {
                if !table.step(budget, EXIT_BYTES_PER_WORK) {
                    return false;
                }
                self.table = None;
                continue;
            }
            *budget -= 1;
            match crate::ets::exit_table(me.0) {
                Some(crate::ets::ExitTable::Pending(table)) => table.help_with(budget, EXIT_BYTES_PER_WORK),
                Some(crate::ets::ExitTable::Delete(table)) => self.table = Some(table),
                Some(crate::ets::ExitTable::Transfer(heir, msg)) => {
                    if let Some(msg) = msg {
                        send_external(Eterm(heir), |f| crate::nif_bridge::from_nif(msg.term(), f));
                    }
                }
                None => self.ets_done = true,
            }
        }
        while *budget != 0 && self.link < p.links.len() {
            let peer = p.links[self.link].peer;
            if let Some(long) = self.long.as_mut().filter(|_| peer.is_local_pid()) {
                let told = long.tell(peer.pid_id(), reason, budget, |to, reason| {
                    push_exit(to, me, reason, ExitKind::Link);
                });
                if matches!(told, Told::Later) {
                    return false;
                }
            } else {
                send_exit(me, peer, reason, true);
            }
            self.link += 1;
            *budget = budget.saturating_sub(1);
        }
        while *budget != 0 && self.monitor < p.monitors.len() {
            match p.monitors[self.monitor] {
                MonEntry::In {
                    ref_id,
                    watcher,
                    priority,
                } => {
                    if watcher.is_local_pid() && p.scope.is_foreign(watcher.pid_id()) {
                        if !self.tell_foreign(watcher, ref_id, reason, priority, budget) {
                            return false;
                        }
                    } else if let Some(long) = self.long.as_mut().filter(|_| watcher.is_local_pid()) {
                        let told = long.tell(watcher.pid_id(), reason, budget, |to, reason| {
                            push_signal(to, Signal::MonitorDown { ref_id, reason }, priority);
                        });
                        if matches!(told, Told::Later) {
                            return false;
                        }
                    } else if watcher.is_local_pid() {
                        send_monitor_down(watcher, ref_id, reason, priority);
                    }
                }
                MonEntry::Out { ref_id, target, tag, .. } => {
                    if tag == LONG_TAG {
                        discard_tag(p, ref_id);
                    }
                    if target.is_local_port() {
                        crate::port::demonitor(target, ref_id);
                    } else if target.is_local_pid() {
                        if let Some(c) = lookup(target.pid_id()) {
                            push_signal(&c, Signal::Demonitor { from: me, ref_id }, false);
                        } else {
                            scope::unwatch(me, target.pid_id(), ref_id);
                        }
                    } else if is_remote_monitor_target(target) {
                        demonitor_remote(me, ref_id, target);
                    }
                }
            }
            self.monitor += 1;
            *budget = budget.saturating_sub(1);
        }
        while *budget != 0 {
            if let Some((target, _)) = p.suspensions.pop() {
                crate::process_request::release_suspension(me, target);
            } else if let Some(task) = p.system_tasks.pop() {
                task.run(None);
            } else if !p.tellings.is_empty() {
                if !crate::process_request::tell_no_more(p, budget, EXIT_BYTES_PER_WORK) {
                    return false;
                }
                continue;
            } else if !p.copy_cleanup.is_empty() {
                if !p.drain_copy_cleanup(budget) {
                    return false;
                }
                continue;
            } else if let Some(signals) = &mut self.signals {
                if signals.step(|signal| match signal {
                    Signal::Msg(msg) | Signal::AliasMsg { msg, .. } | Signal::PrioMsg { msg, .. }
                    | Signal::Foreign { msg, .. } => p.discard_copy(msg.frag),
                    Signal::MsgBatch { frag, .. } => p.discard_copy(frag),
                    Signal::Exit { reason, .. } | Signal::MonitorDown { reason, .. } => p.drop_copy(reason.frag),
                    signal => answer_dead_signal(p.id, signal, Some(reason)),
                }) {
                    self.signals = None;
                }
            } else if !shared.inbound.is_empty() {
                self.signals = Some(shared.inbound.detach_for_exit());
            } else if let Some(&port) = p.ports.get(self.port) {
                crate::port::owner_exited(Eterm::from_port(port), me, reason);
                self.port += 1;
            } else if self.cleanup_step(p, budget) {
                return true;
            }
            *budget = budget.saturating_sub(1);
        }
        false
    }

    #[cold]
    #[inline(never)]
    fn tell_foreign(&mut self, watcher: Eterm, ref_id: u64, reason: Eterm, priority: bool, budget: &mut usize) -> bool {
        if self.foreign_down.is_none() {
            // SAFETY: the exit state keeps the reason alive at a fixed address.
            self.foreign_down = unsafe { scope::begin_across_down(watcher, ref_id, reason, priority) };
        }
        if let Some(down) = &mut self.foreign_down {
            if !down.step(budget, EXIT_BYTES_PER_WORK) {
                return false;
            }
            self.foreign_down = None;
        }
        true
    }

    /// One step of releasing what the process owned; whether nothing is left. The caller charges
    /// one work for it, and this what the memory it gave back comes to besides.
    fn cleanup_step(&mut self, p: &mut Process, budget: &mut usize) -> bool {
        if !self.cleanup {
            // Drop opaque continuations before releasing their inputs and
            // fragments. They are never resumed once the process is dead.
            p.trap = None;
            p.dirty = None;
            p.nif_call = None;
            self.cleanup = true;
            return false;
        }
        if let Some(obj) = p.heap.mso.pop().or_else(|| p.heap.old_mso.pop()) {
            unsafe { heap::release_offheap_obj(obj) };
            return false;
        }
        if let Some(frag) = &mut self.fragment {
            let returned = frag.step(*budget * EXIT_BYTES_PER_WORK);
            if returned.done {
                self.fragment = None;
            }
            charge_returned(budget, returned.bytes);
            return false;
        }
        let frag = if !p.heap.frags.is_empty() {
            Some(core::mem::take(&mut p.heap.frags))
        } else if let Some(survivor) = p.heap.survivors.pop() {
            Some(survivor)
        } else if !p.heap.overflow.is_empty() {
            Some(core::mem::take(&mut p.heap.overflow))
        } else if let Some(aside) = p.heap.aside.pop() {
            self.fragment = Some(heap::FragmentCleanup::block(aside.block));
            return false;
        } else {
            p.mbox.take_exit_fragment()
        };
        if let Some(frag) = frag {
            self.fragment = Some(heap::FragmentCleanup::new(frag));
            return false;
        }
        if let Some(block) = &mut self.block {
            let returned = block.release_step(*budget * EXIT_BYTES_PER_WORK);
            if returned.done {
                self.block = None;
            }
            charge_returned(budget, returned.bytes);
            return false;
        }
        if let Some(returned) = p.dict.release_step(*budget * EXIT_BYTES_PER_WORK) {
            charge_returned(budget, returned.bytes);
            return false;
        }
        // Nothing reads the heap any more: what was in it has been released above.
        let large = if p.heap.young.is_mapping() {
            Some(core::mem::replace(&mut p.heap.young, heap::Block::released()))
        } else {
            p.heap.old.take_if(|old| old.is_mapping())
        };
        if let Some(mut block) = large {
            if !block.give_to_pool() {
                self.block = Some(block);
            }
            return false;
        }
        #[cfg(target_arch = "wasm32")]
        if p.stack.as_mut().is_some_and(|stack| stack.release_chunk()) {
            return false;
        }
        true
    }
}

/// Takes the process out of its scope. What is returned of the reason is more than is given back at once.
fn finish_exit(pr: &ProcRef, reason: OwnedTerm) -> Option<HeapFrag> {
    let p = unsafe { pr.proc_mut() };
    let (me, r) = (p.pid(), reason.term);
    p.scope
        .shard(p.id)
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&p.id);
    if p.literal_borrower {
        p.scope.terms.request_reap();
    }
    #[cfg(not(target_arch = "wasm32"))]
    crate::net::prim_socket::owner_exited(me);
    crate::dist::control::owner_exited(me, r);
    // Memory: heap blocks, fragments, MSO references, queued messages, stack.
    p.dict.clear();
    p.heap = ProcHeap::released();
    p.mbox.clear();
    p.roots = Vec::new();
    p.aliases = Vec::new();
    p.monitor_aliases = Vec::new();
    p.exit_reason = None;
    p.pending_exit = crate::process::PendingExit::None;
    p.entry = Entry::Compiled(0);
    account::process_ended(p.stack_window());
    if let Some(s) = p.stack.take() {
        asm_ctx::free_stack(s);
    }
    p.set_stack_lo(0);
    p.set_stack_hi(0);
    #[cfg(target_arch = "wasm32")]
    p.release_wasm_x_extra();
    #[cfg(not(target_arch = "wasm32"))]
    USER_EXIT.ring();
    #[cfg(target_arch = "wasm32")]
    {
        if !pr.sh.system.load(Ordering::Relaxed) {
            p.scope.user_processes.fetch_sub(1, Ordering::Relaxed);
        }
        crate::wasm::process_exited(p.id, reason.term);
    }
    if let Some(tx) = EXIT_WAITERS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&p.id)
    {
        let _ = tx.send(reason);
        return None;
    }
    (!reason.frag.small_drop()).then_some(reason.frag)
}

type ExitWaiters = Mutex<crate::pad::FastIdMap<u64, std::sync::mpsc::Sender<OwnedTerm>>>;
static EXIT_WAITERS: std::sync::LazyLock<ExitWaiters> =
    std::sync::LazyLock::new(|| Mutex::new(crate::pad::FastIdMap::default()));

/// Spawns a Rust-native process and blocks the calling OS thread until it exits;
/// returns its exit reason.
#[cfg(not(target_arch = "wasm32"))]
pub fn spawn_and_wait(f: impl FnOnce(&mut Proc) + Send + 'static, opts: SpawnOpts) -> OwnedTerm {
    let (tx, rx) = std::sync::mpsc::channel();
    let (cell, _) = make_process(Entry::Rust(Some(Box::new(f))), &opts, None);
    EXIT_WAITERS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(cell.sh.id, tx);
    enqueue(cell);
    rx.recv().expect("process exit notification")
}

/// Registers an exit waiter for an existing process (used by `beamrt_entry_main`).
pub fn wait_exit_channel(pid: Eterm) -> Option<std::sync::mpsc::Receiver<OwnedTerm>> {
    let (tx, rx) = std::sync::mpsc::channel();
    let pid_id = pid.pid_id();
    EXIT_WAITERS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(pid_id, tx);
    if lookup(pid_id).is_none() {
        EXIT_WAITERS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&pid_id);
        return None;
    }
    Some(rx)
}

/// Spawns compiled code and waits for it (entry point / tests).
#[cfg(not(target_arch = "wasm32"))]
pub fn spawn_compiled_and_wait(entry: usize, args: &[Eterm], opts: SpawnOpts) -> OwnedTerm {
    let (tx, rx) = std::sync::mpsc::channel();
    let (cell, _) = make_process(Entry::Compiled(entry), &opts, None);
    copy_args(unsafe { cell.proc_mut() }, args);
    EXIT_WAITERS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(cell.sh.id, tx);
    enqueue(cell);
    rx.recv().expect("process exit notification")
}

/// Marks `pid` as a runtime-internal system process (see [`Shared::system`]).
pub fn set_system_process(pid: Eterm) {
    if let Some(c) = lookup(pid.pid_id()) {
        #[cfg(not(target_arch = "wasm32"))]
        c.sh.system.store(true, Ordering::SeqCst);
        #[cfg(target_arch = "wasm32")]
        if !c.sh.system.swap(true, Ordering::SeqCst) {
            c.scope().user_processes.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

/// What the processes are doing (see [`wait_user_processes`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(not(target_arch = "wasm32"))]
enum UserState {
    /// No non-system process is alive, and no system process has work left.
    Done,
    /// Every process is blocked in `receive` and nothing can ever wake a non-system one: no
    /// armed timer, no message in flight, no port able to deliver input.
    Stuck,
    /// Only system processes are at work: `user` writing what a process printed, say. One can
    /// still answer a process that waits for it, and what it was asked to do is not done.
    Settling,
    Busy,
}

/// A timer that can still fire into a live receive or deliver a message.
#[cfg(not(target_arch = "wasm32"))]
fn live_timer_pending(rt: &Runtime) -> bool {
    let mut recv: Vec<(u64, u64)> = Vec::new();
    let mut send: Vec<(Option<scope::Stay>, u64)> = Vec::new();
    for s in &rt.schedulers {
        if s.next_timer().is_none() {
            continue;
        }
        let w = s.timers.lock().unwrap_or_else(|e| e.into_inner());
        for t in w.pending_timers() {
            match &t.kind {
                TimerKind::Recv { pid, gen } => recv.push((*pid, *gen)),
                TimerKind::Send { scope, tref, .. } => send.push((scope.as_ref().map(|owner| owner.0.clone()), *tref)),
                TimerKind::IdleHeap { .. } => {}
            }
        }
    }
    if send.iter().any(|(scope, tref)| {
        let scope = scope.as_deref().copied().unwrap_or(rt.root());
        let refs = scope.timer_refs.lock().unwrap_or_else(|e| e.into_inner());
        refs.contains_key(tref)
    }) {
        return true;
    }
    let armed = recv.into_iter().any(|(pid, gen)| {
        scope::with_process(pid, |c| c.sh.wait_gen.load(Ordering::SeqCst) == gen).unwrap_or(false)
    });
    // Last: a timer that left its wheel, or `timer_refs`, during the look above is seen here.
    armed || rt.schedulers.iter().any(|s| s.firing.load(Ordering::SeqCst))
}

#[cfg(not(target_arch = "wasm32"))]
fn user_state(rt: &Runtime) -> UserState {
    let mut any = false;
    let mut all_blocked = true;
    let mut system_blocked = true;
    for shard in rt.root.shards() {
        for c in shard.read().unwrap_or_else(|e| e.into_inner()).values() {
            // The generation moves on when the receive takes its timeout, or ends without it.
            let wait = c.sh.wait_gen.load(Ordering::SeqCst);
            let blocked = c.sh.state.load(Ordering::SeqCst) == ST_WAITING
                && c.sh.inbound.is_empty()
                && (wait == 0 || c.sh.timed_out.load(Ordering::SeqCst) != wait);
            if c.sh.system.load(Ordering::SeqCst) {
                system_blocked &= blocked;
            } else {
                any = true;
                all_blocked &= blocked;
            }
        }
    }
    if !all_blocked {
        UserState::Busy
    } else if !system_blocked {
        UserState::Settling
    } else if !any {
        UserState::Done
    } else if !live_timer_pending(rt)
        && !crate::port::may_deliver()
        && !crate::io_poller::may_deliver()
    {
        UserState::Stuck
    } else {
        UserState::Busy
    }
}

/// Activity fingerprint: changes whenever any process runs, is spawned or exits.
#[cfg(not(target_arch = "wasm32"))]
fn activity(rt: &Runtime) -> (u64, u64, usize) {
    let (spawned, live) = account::processes(rt.root.account_lines());
    (total_context_switches(), spawned, live)
}

/// Standalone executables (`beamrt_entry_main`): after the init process returned, the OS
/// process stays alive like `erl -noshell -run M F` while other processes still work
/// (CLBG mandelbrot's `main/1` returns right after spawning the process chain whose last
/// process calls `halt(0)`). Returns when no non-system process is left, or when all of
/// them are blocked in `receive` with nothing left that could ever wake them (where `erl`
/// would hang forever, a beamc executable exits), and no system process has work left, so
/// everything sent to `user` is written; `erlang:halt/0,1` exits directly.
///
/// One look at the processes is not a snapshot: a process seen blocked can be sent a message by
/// one looked at later, which is then seen blocked or gone. So it takes two looks that find
/// nothing to do, with no process switched in from before the first to after the second: whoever
/// was woken during the first is still runnable in the second.
#[cfg(not(target_arch = "wasm32"))]
pub fn wait_user_processes() {
    const SETTLE_MIN: Duration = Duration::from_micros(50);
    const LOOK: Duration = Duration::from_millis(20);
    let rt = runtime();
    let mut quiet_since: Option<(u64, u64, usize)> = None;
    let mut settle = SETTLE_MIN;
    loop {
        let before = activity(rt);
        let state = user_state(rt);
        if matches!(state, UserState::Done | UserState::Stuck) {
            if quiet_since == Some(before) && activity(rt) == before {
                return;
            }
            quiet_since = Some(before);
        } else {
            quiet_since = None;
        }
        USER_EXIT.wait(match state {
            UserState::Done => continue,
            UserState::Stuck => Duration::from_millis(2),
            UserState::Busy => {
                settle = SETTLE_MIN;
                LOOK
            }
            // Nothing rings when a system process has finished: usually it is about to, as after
            // the last print of a program, but its reader may be slow.
            UserState::Settling => {
                let wait = settle;
                settle = (settle * 2).min(LOOK);
                wait
            }
        });
    }
}

/// Wakes [`wait_user_processes`] when a process exits.
#[cfg(not(target_arch = "wasm32"))]
struct ExitBell {
    /// Someone waits (process exits only take the lock then).
    armed: AtomicBool,
    m: Mutex<u64>,
    cv: Condvar,
}

#[cfg(not(target_arch = "wasm32"))]
impl ExitBell {
    #[inline]
    fn ring(&self) {
        if self.armed.load(Ordering::Relaxed) {
            *self.m.lock().unwrap_or_else(|e| e.into_inner()) += 1;
            self.cv.notify_all();
        }
    }
    fn wait(&self, d: Duration) {
        self.armed.store(true, Ordering::SeqCst);
        let g = self.m.lock().unwrap_or_else(|e| e.into_inner());
        let start = *g;
        let _ = self
            .cv
            .wait_timeout_while(g, d, |n| *n == start)
            .unwrap_or_else(|e| e.into_inner());
    }
}

#[cfg(not(target_arch = "wasm32"))]
static USER_EXIT: ExitBell = ExitBell {
    armed: AtomicBool::new(false),
    m: Mutex::new(0),
    cv: Condvar::new(),
};

/// Total reductions/context switches across schedulers (observability).
pub fn total_context_switches() -> u64 {
    runtime()
        .schedulers
        .iter()
        .map(|s| s.context_switches.load(Ordering::Relaxed))
        .sum()
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;

    const ALONE_DONE: i32 = 42;

    /// Runs `child` in a process of its own, as [`wait_user_processes`] looks at every process of
    /// the instance, and returns what it wrote, read from `read_after` on. It ended with
    /// `ALONE_DONE` if `child` returned; a test harness that found no such test ends with 0.
    fn alone(test: &str, read_after: Duration, child: fn()) -> (Option<i32>, Vec<u8>) {
        if std::env::var_os("BEAMRT_ALONE_CHILD").is_some() {
            child();
            std::process::exit(ALONE_DONE);
        }
        let mut run = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env("BEAMRT_ALONE_CHILD", "1")
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        std::thread::sleep(read_after);
        let mut out = Vec::new();
        std::io::Read::read_to_end(&mut run.stdout.take().unwrap(), &mut out).unwrap();
        (run.wait().unwrap().code(), out)
    }

    /// Prints `bytes` as `io:put_chars/1` does; without `reply`, does not wait for `user`.
    fn print(h: &mut Proc, bytes: &[u8], reply: bool) {
        let tag = h.make_ref();
        let chars = heap::make_binary(h.process(), bytes);
        let request = h.tuple(&[crate::atom!("put_chars"), crate::atom!("latin1"), chars]);
        let msg = h.tuple(&[crate::atom!("io_request"), h.pid(), tag, request]);
        h.send(crate::stdio::user_pid(), msg);
        if reply {
            h.receive_any(None).expect("io_reply");
        }
    }

    /// A program whose reader is slow: `user` is inside its write, and the process that prints
    /// waits for its answer. The program goes on, so nothing printed later is lost.
    #[test]
    fn a_program_waits_for_a_print_its_reader_is_slow_to_take() {
        const LEN: usize = 1 << 20;
        let test = "scheduler::tests::a_program_waits_for_a_print_its_reader_is_slow_to_take";
        let (code, out) = alone(test, Duration::from_millis(400), || {
            spawn_rust(
                |h| {
                    print(h, &vec![b'~'; LEN], true);
                    print(h, &vec![b'~'; LEN], true);
                },
                SpawnOpts::default(),
                None,
            );
            wait_user_processes();
        });
        assert_eq!(code, Some(ALONE_DONE));
        assert_eq!(out.iter().filter(|&&b| b == b'~').count(), 2 * LEN);
    }

    /// The last process ends right after it sent `user` its output, without waiting for the answer.
    #[test]
    fn a_program_waits_for_output_sent_by_a_process_that_ended() {
        const LEN: usize = 1 << 20;
        let test = "scheduler::tests::a_program_waits_for_output_sent_by_a_process_that_ended";
        let (code, out) = alone(test, Duration::from_millis(400), || {
            spawn_rust(
                |h| {
                    print(h, &vec![b'~'; LEN], false);
                    print(h, &vec![b'~'; LEN], false);
                },
                SpawnOpts::default(),
                None,
            );
            wait_user_processes();
        });
        assert_eq!(code, Some(ALONE_DONE));
        assert_eq!(out.iter().filter(|&&b| b == b'~').count(), 2 * LEN);
    }

    /// A `receive ... after` whose timer fired while its process was still switching out: the
    /// process is `ST_WAITING` for a moment, with no timer left, before it makes itself runnable.
    #[test]
    fn a_timeout_not_taken_yet_keeps_the_program_alive() {
        let test = "scheduler::tests::a_timeout_not_taken_yet_keeps_the_program_alive";
        let (code, _) = alone(test, Duration::ZERO, || {
            let waiter = spawn_rust(|h| assert!(h.receive_any(None).is_some()), SpawnOpts::default(), None);
            while user_state(runtime()) != UserState::Stuck {
                std::thread::yield_now();
            }
            let cell = lookup(waiter.pid_id()).unwrap();
            let wait = cell.sh.wait_gen.fetch_add(1, Ordering::SeqCst) + 1;
            assert_eq!(user_state(runtime()), UserState::Stuck);
            cell.sh.timed_out.store(wait, Ordering::SeqCst);
            assert_eq!(user_state(runtime()), UserState::Busy);
        });
        assert_eq!(code, Some(ALONE_DONE));
    }

    /// A timer that left the wheel and has not delivered its message yet can still wake its receiver.
    #[test]
    fn a_timer_being_delivered_keeps_the_program_alive() {
        let test = "scheduler::tests::a_timer_being_delivered_keeps_the_program_alive";
        let (code, _) = alone(test, Duration::ZERO, || {
            let rt = runtime();
            let waiter = spawn_rust(|h| assert!(h.receive_any(None).is_some()), SpawnOpts::default(), None);
            while !waits(waiter) {
                std::thread::yield_now();
            }
            send_after(500, waiter, OwnedTerm::immediate(Eterm::OK));
            // The delivery needs this lock, so the scheduler that took the timer stops there.
            let refs = rt.root.timer_refs.lock().unwrap();
            while rt.schedulers.iter().any(|s| s.next_timer().is_some()) {
                std::thread::yield_now();
            }
            assert_eq!(user_state(rt), UserState::Busy);
            drop(refs);
            wait_user_processes();
            assert!(!is_alive(waiter));
        });
        assert_eq!(code, Some(ALONE_DONE));
    }

    #[test]
    fn reduction_debt_consumes_turns_without_double_charging() {
        let mut p = Process::new(
            1,
            Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            asm_ctx::alloc_stack(64 * 1024),
        );
        let quantum = abi::CONTEXT_REDS;
        assert_eq!(refill_reductions(&mut p, quantum), quantum);
        p.ctx.reds_left = -2 * quantum - 1;
        account_reductions(&mut p, quantum);
        let spent = 3 * quantum as u64 + 1;
        assert_eq!(p.reductions, spent);
        assert_eq!(refill_reductions(&mut p, quantum), -quantum - 1);
        assert_eq!(refill_reductions(&mut p, quantum), -1);
        assert_eq!(p.reductions, spent);
        assert_eq!(refill_reductions(&mut p, quantum), quantum - 1);
        p.ctx.reds_left = i64::MIN;
        p.reductions = u64::MAX - 1;
        account_reductions(&mut p, quantum - 1);
        assert_eq!(p.reductions, u64::MAX);
        asm_ctx::free_stack(p.stack.take().expect("test stack"));
    }

    /// Runtime counterpart of `MachEv.Ends.nonValueNormal` (2026-12-11): a compiled entry that
    /// returned `THE_NON_VALUE` with class `EXC_NONE` and no pending exit exits `normal`.
    #[test]
    fn compiled_non_value_with_no_class_exits_normal() {
        let mut p = Process::new(
            1,
            Entry::Compiled(0),
            crate::process::MIN_HEAP_SIZE,
            asm_ctx::alloc_stack(64 * 1024),
        );
        p.ret_val = abi::TERM_THE_NON_VALUE;
        p.ctx.exc_class = abi::EXC_NONE;
        assert!(p.exit_reason.is_none() && p.pending_exit.is_none());
        let (reason, _) = exit_reason_at_exit(&mut p);
        assert_eq!(reason.term, Eterm::NORMAL);
        // The same state with a recorded class exits with the exception, not `normal`.
        p.ctx.exc_class = abi::EXC_EXIT;
        p.ctx.exc_reason = Eterm::KILL.0;
        let (reason, _) = exit_reason_at_exit(&mut p);
        assert_ne!(reason.term, Eterm::NORMAL);
        assert_eq!(reason.term, Eterm::KILL);
        asm_ctx::free_stack(p.stack.take().expect("test stack"));
    }

    /// The other ends of a compiled entry (`ReturnLanding`): a value is a return whatever an exception caught
    /// before left in the ctx; `THE_NON_VALUE` with a class is that exception, its reason as OTP puts it into an exit reason;
    /// a pending exit goes before both, and an exit reason already set before that.
    #[test]
    fn a_compiled_entry_ends_as_it_returned() {
        let mut p = Process::new(
            1,
            Entry::Compiled(0),
            crate::process::MIN_HEAP_SIZE,
            asm_ctx::alloc_stack(64 * 1024),
        );
        let why = Eterm::small(77);
        let mut end = |value: u64, class: u64, pending: Option<Eterm>, set: Option<Eterm>| {
            p.ret_val = value;
            p.ctx.exc_class = class;
            p.ctx.exc_reason = why.0;
            p.ctx.exc_trace = Eterm::NIL.0;
            p.pending_exit = match pending {
                Some(reason) => crate::process::PendingExit::Some(OwnedTerm::immediate(reason)),
                None => crate::process::PendingExit::None,
            };
            p.exit_reason = set.map(OwnedTerm::immediate);
            exit_reason_at_exit(&mut p).0
        };
        let (value, none) = (Eterm::small(5).0, abi::TERM_THE_NON_VALUE);
        for class in [abi::EXC_NONE, abi::EXC_ERROR, abi::EXC_EXIT, abi::EXC_THROW] {
            assert_eq!(end(value, class, None, None).term, Eterm::NORMAL);
        }
        assert_eq!(end(none, abi::EXC_EXIT, None, None).term, why);
        let error = end(none, abi::EXC_ERROR, None, None);
        assert_eq!(error.term.tuple_elems()[0], why);
        let throw = end(none, abi::EXC_THROW, None, None);
        assert_eq!(throw.term.tuple_elems()[0].tuple_elems(), [crate::atom!("nocatch"), why]);
        for ret in [value, none] {
            assert_eq!(end(ret, abi::EXC_ERROR, Some(Eterm::KILL), None).term, Eterm::KILL);
            assert_eq!(end(ret, abi::EXC_ERROR, Some(Eterm::KILL), Some(why)).term, why);
        }
        asm_ctx::free_stack(p.stack.take().expect("test stack"));
    }

    #[test]
    fn pid_hashes_spread_within_a_registry_shard() {
        use std::hash::{BuildHasher, BuildHasherDefault};
        let hasher =
            BuildHasherDefault::<crate::pad::FastIdHasher<{ scope::REG_SHARDS.trailing_zeros() }>>::default();
        for k in [0u64, 1, 7, 63] {
            // The ids one shard holds: `k + 64 j`.
            let ids: Vec<u64> = (0..64).map(|j| k + scope::REG_SHARDS as u64 * j).collect();
            let low: std::collections::HashSet<u64> =
                ids.iter().map(|&id| hasher.hash_one(id) & 63).collect();
            let tags: std::collections::HashSet<u64> =
                ids.iter().map(|&id| hasher.hash_one(id) >> 57).collect();
            assert!(
                low.len() >= 32,
                "shard {k}: {} distinct bucket indices",
                low.len()
            );
            assert!(tags.len() >= 32, "shard {k}: {} distinct tags", tags.len());
        }
    }

    fn receive_timer(deadline: u64, pid: u64) -> Timer {
        Timer {
            deadline,
            kind: TimerKind::Recv { pid, gen: 1 },
        }
    }

    fn send_timer(deadline: u64, tref: u64) -> Timer {
        Timer {
            deadline,
            kind: TimerKind::Send {
                scope: None,
                tref,
                dest: Eterm::NIL,
                msg: OwnedTerm::immediate(Eterm::NIL),
            },
        }
    }

    /// A message that arrives between the scan and a wait of 0 ms does not send the receive back
    /// to the scan (OTP 29.1.2): the wait times out and the message is there for the next one. A
    /// longer wait does examine it.
    #[test]
    fn a_zero_timeout_does_not_rescan() {
        for (timeout, waited) in [(0, 0), (5000, 1)] {
            let (pr, _) = make_process(Entry::Compiled(0), &SpawnOpts::default(), None);
            // This process is never enqueued; it counts as running, so the message does not wake it.
            pr.sh.state.store(ST_RUNNING, Ordering::SeqCst);
            let p = unsafe { pr.proc_mut() };
            assert_eq!(p.mbox.peek(), None);
            let _ = send(None, p.pid(), Eterm::small(7), false);
            assert_eq!(recv_wait_body(p, timeout), waited);
            assert!(p.recv_timer.is_none());
            assert_eq!(p.mbox.peek(), Some(Eterm::small(7)));
            finalize(pr, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
        }
    }

    #[test]
    fn idle_heap_timer_compacts_once_and_keeps_live_stack_roots() {
        use crate::gc::{self, CodeModule};
        use beamc_core::abi::{GcLocKind, GcRootKind, StackMapEntry, StackMapRoot};

        let code = Box::leak(Box::new([0u8; 16]));
        let base = code.as_ptr() as usize;
        gc::register_code_module(CodeModule {
            name: Eterm::NIL,
            base,
            len: code.len(),
            stack_maps: vec![StackMapEntry {
                pc_offset: 8,
                frame_size: 16,
                roots: vec![StackMapRoot {
                    loc_kind: GcLocKind::StackSlot,
                    root_kind: GcRootKind::TaggedTerm,
                    reg_or_slot: 0,
                }],
            }],
            pcln: Vec::new(),
        });
        for live_elements in [1, 25_000] {
            let (pr, _) = make_process(Entry::Compiled(base), &SpawnOpts::default(), None);
            // This process has never been enqueued. The test owns its stack and heap.
            let p = unsafe { pr.proc_mut() };
            p.started = true;
            p.yield_reason = Y_WAIT;
            p.set_resume_fn(crate::exports::beamrt_recv_wait as *const () as usize);
            p.resume_args[0] = Eterm::small(-1).0;
            p.ctx.set_saved_pc(base + 8);
            p.ctx.set_saved_sp(p.stack_hi() - 32);
            p.heap.young = heap::Block::new(next_heap_size(700_000));
            p.ctx.set_heap_top(p.heap.young.start());
            p.ctx.set_heap_limit(p.heap.young.end());
            p.heap.high_water = p.ctx.heap_top() as usize;

            let dead = heap::make_list(p, &vec![Eterm::small(9); 35_000]);
            let live = heap::make_list(p, &vec![Eterm::small(7); live_elements]);
            p.ctx.x_regs[0] = dead.0;
            p.heap.last_live = 2 * live_elements;
            // The receiver's live term is in the stack map. The return slots are
            // zero for both x86-64 and AArch64 to end the frame walk.
            let sp = p.ctx.saved_sp() as *mut u64;
            unsafe {
                sp.write(live.0);
                sp.add(1).write(0);
                sp.add(2).write(0);
            }

            assert!(gc::idle_heap_gc_candidate(p));
            let scheduler = Scheduler::new(0);
            pr.sh.idle_heap_deadline.store(100, Ordering::Release);
            pr.sh.state.store(ST_WAITING, Ordering::SeqCst);
            scheduler.collect_waiting_heap(pr.clone(), 99);
            assert_eq!(scheduler.next_timer(), Some(100));
            assert_eq!(pr.sh.state.load(Ordering::SeqCst), ST_WAITING);
            scheduler.collect_waiting_heap(pr.clone(), 100);
            let p = unsafe { pr.proc_mut() };
            assert_eq!(p.heap.gc_count, 1);
            assert_eq!(p.heap.last_live, 2 * live_elements);
            assert!(p.heap.young.words() <= next_heap_size((4 * live_elements).max(16 * 1024)));
            assert_eq!(p.ctx.heap_limit(), p.heap.young.end());
            assert_eq!(p.ctx.x_regs[0], Eterm::NIL.0);
            let survivor = Eterm(unsafe { sp.read() });
            assert_eq!(survivor.proper_list_len(), Some(live_elements));
            assert!(survivor.list_iter().all(|term| term == Eterm::small(7)));

            assert_eq!(pr.sh.idle_heap_deadline.load(Ordering::Acquire), 0);
            assert_eq!(pr.sh.state.load(Ordering::SeqCst), ST_WAITING);
            assert_eq!(p.context_switches, 0);
            assert!(!gc::idle_heap_gc_candidate(p));
            scheduler.collect_waiting_heap(pr.clone(), 1000);
            assert_eq!(unsafe { pr.proc_mut() }.heap.gc_count, 1);
            finalize(pr, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
        }
    }

    /// A system task that `receive` takes, or that is left over from a suspended call that has returned, is done before the
    /// process waits (or hibernates): no signal is left that would wake it for the task.
    #[test]
    fn a_process_that_waits_does_the_system_tasks_it_has_taken() {
        let (asker, _) = make_process(Entry::Compiled(0), &SpawnOpts::default(), None);
        let answered = || {
            let p = unsafe { asker.proc_mut() };
            let before = p.mbox.len();
            fetch_signals(p);
            p.mbox.len() - before
        };
        for reason in [Y_WAIT, Y_HIBERNATE] {
            let (pr, _) = make_process(Entry::Compiled(0), &SpawnOpts::default(), None);
            let p = unsafe { asker.proc_mut() };
            let option = heap::make_tuple(p, &[crate::atom::atom("async"), Eterm::small(1)]);
            let options = heap::make_list(p, &[option]);
            assert!(crate::process_request::garbage_collect(p, &[Eterm::from_pid(pr.sh.id), options]).is_ok());

            let p = unsafe { pr.proc_mut() };
            p.started = true;
            p.ctx.x_regs[0] = Eterm::NIL.0;
            assert_eq!(recv_wait_body(p, -1), BLOCK);
            assert!(p.system_tasks.len() == 1 && pr.sh.inbound.is_empty());

            // Inside a suspended call the task stays: nothing may be collected there.
            p.trap = Some(crate::process::Trap { bif: 0, state: Box::new(Eterm::NIL), within: None });
            after_switch_out(pr.clone(), false, 0, 0);
            assert_eq!((p.system_tasks.len(), answered()), (1, 0));
            p.trap = None;

            p.yield_reason = reason;
            after_switch_out(pr.clone(), false, 0, 0);
            assert_eq!(pr.sh.state.load(Ordering::SeqCst), ST_WAITING);
            assert_eq!((p.system_tasks.len(), answered()), (0, 1), "yield reason {reason}");
            finalize(pr, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
        }
        finalize(asker, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
    }

    /// Two processes that each wait in `garbage_collect(Other)`: each does the other's task while it waits.
    #[test]
    fn two_processes_that_collect_each_other_both_get_an_answer() {
        let pair = [(); 2].map(|()| make_process(Entry::Compiled(0), &SpawnOpts::default(), None).0);
        let collect = |i: usize| crate::process_request::garbage_collect(unsafe { pair[i].proc_mut() }, &[Eterm::from_pid(pair[1 - i].sh.id), Eterm::NIL]);
        for i in [0, 1] {
            assert!(matches!(collect(i), Err(e) if e.class == crate::bif::EXC_WAIT));
        }
        for pr in &pair {
            let p = unsafe { pr.proc_mut() };
            fetch_signals(p);
            assert!(p.trap.is_some() && p.system_tasks.len() == 1);
            // Answered at once; the collection is still owed, once however often it is put off.
            for _ in 0..3 {
                assert!(run_system_tasks(p));
                assert_eq!((p.system_tasks.len(), p.heap.gc_count), (1, 0));
            }
        }
        for i in [0, 1] {
            assert!(matches!(collect(i), Ok(answer) if answer == Eterm::TRUE));
        }
        for pr in &pair {
            // The call has returned: the collection is done before the process sleeps.
            let p = unsafe { pr.proc_mut() };
            // As `receive` does before it waits: the signal of the other's answer is still there, and would wake the
            // process, for a scheduler to run while the test ends it.
            fetch_signals(p);
            p.started = true;
            p.ctx.x_regs[0] = Eterm::NIL.0;
            p.yield_reason = Y_HIBERNATE;
            after_switch_out(pr.clone(), false, 0, 0);
            assert!(p.system_tasks.is_empty() && p.heap.gc_count > 0);
        }
        for pr in pair {
            assert_eq!(pr.sh.state.load(Ordering::SeqCst), ST_WAITING, "it is in no run queue");
            finalize(pr, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
        }
    }

    /// `receive` takes the signals itself, a `LiteralSweep` among them, before it waits: the process gives back what it
    /// borrowed from `persistent_term` as it goes to sleep, not when a message next wakes it.
    #[test]
    fn a_process_that_waits_gives_back_a_replaced_persistent_term() {
        use crate::gc::{self, CodeModule};
        use beamc_core::abi::{GcLocKind, GcRootKind, StackMapEntry, StackMapRoot};

        let code = Box::leak(Box::new([0u8; 16]));
        let base = code.as_ptr() as usize;
        gc::register_code_module(CodeModule {
            name: Eterm::NIL,
            base,
            len: code.len(),
            stack_maps: vec![StackMapEntry {
                pc_offset: 8,
                frame_size: 16,
                roots: vec![StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: GcRootKind::TaggedTerm, reg_or_slot: 0 }],
            }],
            pcln: Vec::new(),
        });
        // Who replaces it: another process (the signal has come), or the process itself.
        for own in [false, true] {
            let (pr, _) = make_process(Entry::Compiled(base), &SpawnOpts::default(), None);
            let p = unsafe { pr.proc_mut() };
            p.started = true;
            let key = crate::atom::atom("waiting_borrower_test");
            let value = heap::make_tuple(p, &[Eterm::small(7), Eterm::small(8)]);
            pterm::put_term(None, key, value, false);
            let borrowed = pterm::get_for_process(p, key).unwrap();
            assert!(p.literal_borrower && borrowed != value);
            let before = pr.sh.literal_generation.load(Ordering::Acquire);
            pterm::put_term(own.then_some(&mut *p), key, Eterm::small(1), false);

            p.set_resume_fn(crate::exports::beamrt_recv_wait as *const () as usize);
            p.resume_args[0] = Eterm::small(-1).0;
            p.ctx.set_saved_pc(base + 8);
            p.ctx.set_saved_sp(p.stack_hi() - 32);
            let sp = p.ctx.saved_sp() as *mut u64;
            // The borrowed term is live in the frame; zeros end the walk.
            unsafe {
                sp.write(borrowed.0);
                sp.add(1).write(0);
                sp.add(2).write(0);
            }
            assert_eq!(recv_wait_body(p, -1), BLOCK);
            assert!(p.pending_work & WORK_LITERAL_SWEEP != 0 && pr.sh.inbound.is_empty());
            after_switch_out(pr.clone(), false, 0, 0);

            assert_eq!(pr.sh.state.load(Ordering::SeqCst), ST_WAITING);
            let p = unsafe { pr.proc_mut() };
            assert!(p.pending_work & WORK_LITERAL_SWEEP == 0, "own {own}: what it borrowed stays while it waits");
            assert!(pr.sh.literal_generation.load(Ordering::Acquire) > before);
            let kept = Eterm(unsafe { sp.read() });
            assert!(kept != borrowed && kept.tuple_elems() == [Eterm::small(7), Eterm::small(8)]);
            pterm::erase_term(None, key);
            finalize(pr, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
        }
    }

    #[test]
    fn timer_wheel_handles_empty_sparse_wrapped_and_far_deadlines() {
        let mut wheel = TimerWheel::new();
        let mut fired = Vec::new();
        assert_eq!(wheel.next_deadline(), None);
        wheel.advance(1021, usize::MAX, &mut fired);
        assert!(fired.is_empty());
        for (deadline, pid) in [(1024, 1), (1023, 2), (2047, 3), (4096, 4), (1020, 5)] {
            wheel.insert(receive_timer(deadline, pid));
        }
        assert_eq!(wheel.next_deadline(), Some(1022));
        wheel.advance(1021, usize::MAX, &mut fired);
        assert!(fired.is_empty());
        wheel.advance(1024, usize::MAX, &mut fired);
        assert_eq!(
            fired.iter().map(|t| t.deadline).collect::<Vec<_>>(),
            [1022, 1023, 1024]
        );
        assert_eq!(wheel.next_deadline(), Some(2047));
        wheel.advance(2046, usize::MAX, &mut fired);
        assert_eq!(fired.len(), 3);
        wheel.advance(4096, usize::MAX, &mut fired);
        assert_eq!(
            fired.iter().map(|t| t.deadline).collect::<Vec<_>>(),
            [1022, 1023, 1024, 2047, 4096]
        );
        assert_eq!(wheel.next_deadline(), None);
    }

    #[test]
    fn timer_wheel_cancel_updates_the_minimum_across_slots_and_revolutions() {
        let mut wheel = TimerWheel::new();
        let first = wheel.insert(send_timer(5, 1));
        let tie = wheel.insert(send_timer(5, 2));
        let far = wheel.insert(send_timer(1029, 3));
        let middle = wheel.insert(send_timer(70, 4));
        let later = wheel.insert(send_timer(129, 5));
        assert_ne!(first, far);
        assert!(wheel.cancel(later, 5).is_some());
        assert_eq!(wheel.next_deadline(), Some(5));
        assert!(wheel.cancel(first, 1).is_some());
        assert!(wheel.cancel(first, 1).is_none());
        assert_eq!(wheel.next_deadline(), Some(5));
        assert!(wheel.cancel(tie, 2).is_some());
        assert_eq!(wheel.next_deadline(), Some(70));
        assert!(wheel.cancel(middle, 4).is_some());
        assert_eq!(wheel.next_deadline(), Some(1029));
        assert!(wheel.cancel(far, 3).is_some());
        assert_eq!(wheel.next_deadline(), None);

        let last = wheel.insert(send_timer(u64::MAX, 6));
        assert_eq!(wheel.next_deadline(), Some(u64::MAX));
        assert!(wheel.cancel(last, 6).is_some());
        assert_eq!(wheel.next_deadline(), None);
    }

    #[test]
    fn timer_wheel_preserves_slot_and_insertion_order_for_large_batches() {
        // Against a model: due timers leave in deadline order, then insertion order, in batches
        // of `limit`. Between batches, timers are armed (some at deadlines the stopped cursor
        // clamps, some far) and pending ones cancelled. The clock jumps over more than a
        // revolution between some calls.
        struct Model {
            wheel: TimerWheel,
            /// `(deadline, insertion, pid, node)` of the timers armed and not fired.
            pending: Vec<(u64, u64, u64, usize)>,
            inserted: u64,
            rng: u64,
        }
        impl Model {
            fn random(&mut self, n: u64) -> u64 {
                self.rng ^= self.rng << 13;
                self.rng ^= self.rng >> 7;
                self.rng ^= self.rng << 17;
                self.rng % n
            }
            fn arm(&mut self, deadline: u64) {
                let pid = self.inserted;
                let effective = deadline.max(self.wheel.cursor + 1);
                let node = self.wheel.insert(receive_timer(deadline, pid));
                self.pending.push((effective, self.inserted, pid, node));
                self.inserted += 1;
            }
            fn cancel_one(&mut self) {
                if self.pending.is_empty() {
                    return;
                }
                let index = self.random(self.pending.len() as u64) as usize;
                let (_, _, pid, node) = self.pending.swap_remove(index);
                assert!(self.wheel.cancel_recv(node, pid, 1).is_some());
            }
        }
        for limit in [1, 7, 100, usize::MAX] {
            let mut model = Model {
                wheel: TimerWheel::new(),
                pending: Vec::new(),
                inserted: 0,
                rng: 0x2545_f491_4f6c_dd1d,
            };
            for pid in 0..1024 {
                model.arm(1 + (pid * 139) % 5000);
            }
            let mut fired = Vec::new();
            for now in [1, 64, 1024, 1030, 1500, 4000, 5001, 7000] {
                loop {
                    let done = model.wheel.advance(now, limit, &mut fired);
                    model.pending.sort_by_key(|&(deadline, inserted, ..)| (deadline, inserted));
                    let due = model.pending.iter().take_while(|entry| entry.0 <= now).count();
                    let expected: Vec<_> = model
                        .pending
                        .drain(..due.min(limit))
                        .map(|(deadline, _, pid, _)| (deadline, pid))
                        .collect();
                    let observed: Vec<_> = fired
                        .drain(..)
                        .map(|timer| match timer.kind {
                            TimerKind::Recv { pid, .. } => (timer.deadline, pid),
                            _ => unreachable!(),
                        })
                        .collect();
                    assert_eq!(observed, expected, "limit {limit}, now {now}");
                    assert_eq!(done, due <= limit, "limit {limit}, now {now}");
                    assert_eq!(
                        model.wheel.next_deadline(),
                        model.pending.iter().map(|entry| entry.0).min()
                    );
                    if done {
                        break;
                    }
                    // Stopped: arm one at or before now (clamped behind the cursor) and one
                    // far, and cancel one pending.
                    let cursor = model.wheel.cursor;
                    let back = model.random(now - cursor + 8);
                    model.arm((now + 1).saturating_sub(back));
                    let ahead = model.random(3 * WHEEL_SLOTS as u64);
                    model.arm(now + 1 + ahead);
                    model.cancel_one();
                }
            }
            // What is left lies past the last `now`: one more call takes all of it in order.
            let rest = model.pending.len();
            assert!(model.wheel.advance(u64::MAX - 1, usize::MAX, &mut fired));
            assert_eq!(fired.len(), rest);
            assert!(fired.windows(2).all(|pair| pair[0].deadline <= pair[1].deadline));
        }
    }

    #[test]
    fn timer_wheel_cancels_same_deadline_and_many_revolutions_by_handle() {
        let mut wheel = TimerWheel::new();
        let deadline = 10_001;
        let cohort: Vec<_> = (0..4096)
            .map(|id| (id, wheel.insert(send_timer(deadline, id))))
            .collect();
        for &(id, index) in cohort.iter().skip(1).step_by(2).rev() {
            assert!(wheel.cancel(index, id).is_some());
            assert_eq!(wheel.next_deadline(), Some(deadline));
        }
        let mut fired = Vec::new();
        wheel.advance(deadline, usize::MAX, &mut fired);
        let observed: Vec<_> = fired
            .drain(..)
            .filter_map(|timer| match timer.kind {
                TimerKind::Send { tref, .. } => Some(tref),
                _ => None,
            })
            .collect();
        assert_eq!(observed, (0..4096).step_by(2).collect::<Vec<_>>());
        assert_eq!(wheel.next_deadline(), None);

        let base = deadline + 1;
        let mut handles = Vec::new();
        for round in (0..4096).rev() {
            handles.push((round, wheel.insert(send_timer(base + round * 1024, round))));
        }
        for (round, handle) in handles.into_iter().rev() {
            assert_eq!(wheel.next_deadline(), Some(base + round * 1024));
            assert!(wheel.cancel(handle, round).is_some());
        }
        assert_eq!(wheel.next_deadline(), None);
    }

    #[test]
    fn timer_wheel_removes_ended_receive_waits_by_node() {
        // A wait that ends by a message takes its timer out: after any number of waits the
        // wheel holds only the armed ones, and its nodes are released when it empties.
        let mut wheel = TimerWheel::new();
        let armed = wheel.insert(Timer {
            deadline: 5_000,
            kind: TimerKind::Recv { pid: 1, gen: 1 },
        });
        for gen in 1..=100_000u64 {
            let node = wheel.insert(Timer {
                deadline: 5_000 + gen % 7,
                kind: TimerKind::Recv { pid: 2, gen },
            });
            assert!(wheel.cancel_recv(node, 2, gen).is_some());
            assert_eq!(wheel.held, 1);
        }
        assert!(wheel.nodes.len() <= 2, "{} nodes", wheel.nodes.len());
        assert_eq!(wheel.next_deadline(), Some(5_000));
        // Another wait's generation, or another process, leaves the timer in place.
        assert!(wheel.cancel_recv(armed, 1, 2).is_none());
        assert!(wheel.cancel_recv(armed, 2, 1).is_none());
        assert!(wheel.cancel(armed, 1).is_none());
        assert!(wheel.cancel_recv(armed, 1, 1).is_some());
        assert_eq!((wheel.held, wheel.next_deadline()), (0, None));

        // Removal keeps the room for nodes (no reallocation per wait); it goes back only when
        // an expiry empties the wheel, as the last timer firing here does.
        let burst: Vec<usize> = (1..=100_000u64)
            .map(|gen| {
                wheel.insert(Timer {
                    deadline: 9_000 + gen,
                    kind: TimerKind::Recv { pid: 3, gen },
                })
            })
            .collect();
        for (node, gen) in burst.into_iter().zip(1..) {
            assert!(wheel.cancel_recv(node, 3, gen).is_some());
        }
        assert_eq!(wheel.held, 0);
        assert!(wheel.nodes.capacity() >= 100_000);
        wheel.insert(receive_timer(200_000, 4));
        let mut fired = Vec::new();
        wheel.advance(200_000, usize::MAX, &mut fired);
        assert_eq!(fired.len(), 1);
        assert!(wheel.nodes.capacity() <= 1, "{}", wheel.nodes.capacity());
    }

    #[test]
    fn timer_wheel_recv_removal_spares_a_reused_node() {
        // The timer fired and its node now holds another wait: removing the old wait is a no-op.
        let mut wheel = TimerWheel::new();
        let old = wheel.insert(receive_timer(1, 7));
        let mut fired = Vec::new();
        wheel.advance(1, usize::MAX, &mut fired);
        let new = wheel.insert(Timer {
            deadline: 50,
            kind: TimerKind::Recv { pid: 7, gen: 2 },
        });
        assert_eq!(old, new);
        assert!(wheel.cancel_recv(old, 7, 1).is_none());
        assert_eq!((wheel.held, wheel.next_deadline()), (1, Some(50)));
    }

    #[test]
    fn timer_wheel_next_live_deadline_drops_dead_fronts_once() {
        let mut wheel = TimerWheel::new();
        for pid in 0..1_000 {
            wheel.insert(receive_timer(10 + pid % 3, pid));
        }
        wheel.insert(receive_timer(12, 5_000));
        wheel.insert(receive_timer(40, 5_001));
        let mut looked = 0;
        let live = |looked: &mut usize, kind: &TimerKind| {
            *looked += 1;
            matches!(kind, TimerKind::Recv { pid, .. } if *pid >= 5_000)
        };
        assert_eq!(wheel.next_live_deadline(|kind| live(&mut looked, kind)), Some(12));
        // The dead timers at 10 and 11 and ahead of the live one at 12 are gone; the rest stay.
        let first = looked;
        assert!(first <= 1_001, "{first}");
        looked = 0;
        assert_eq!(wheel.next_live_deadline(|kind| live(&mut looked, kind)), Some(12));
        assert_eq!(looked, 1, "a second query looks at the live front only");
        assert_eq!(wheel.held, 1_002 - (first - 1));
        // With every timer dead the wheel empties and there is no deadline.
        assert_eq!(wheel.next_live_deadline(|_| false), None);
        assert_eq!(wheel.held, 0);
    }

    /// What the `live_timers` soft real-time mode measured on the wall clock, checked by
    /// structure: with every pending timer live, the next deadline costs one look at the
    /// front timer, with 10^3 timers as with 10^5 (a full scan before #937).
    #[test]
    fn timer_wheel_next_live_deadline_looks_at_one_live_timer_whatever_the_count() {
        for count in [1_000u64, 100_000] {
            let mut wheel = TimerWheel::new();
            // Far deadlines spread over 20 minutes, as `soft_rt.erl` arms them.
            for i in 0..count {
                wheel.insert(receive_timer(600_000 + (i * 7_919) % 1_200_000, i));
            }
            let earliest = (0..count).map(|i| 600_000 + (i * 7_919) % 1_200_000).min();
            let mut looked = 0;
            let deadline = wheel.next_live_deadline(|_| {
                looked += 1;
                true
            });
            assert_eq!(deadline, earliest);
            assert_eq!(looked, 1, "{count} live timers");
            assert_eq!(wheel.next_deadline(), earliest);
            assert_eq!(wheel.held, count as usize);
        }
    }

    /// A batch of timers due at once leaves the wheel at most `limit` at a time, in insertion
    /// order, and the rest stay due: what lets a step bound its timer work (OTP's
    /// `erts_bump_timers` yields the same way). A timer inserted while the batch is left is
    /// clamped behind it.
    #[test]
    fn timer_wheel_advance_fires_a_bounded_batch_in_order_and_resumes() {
        let mut wheel = TimerWheel::new();
        for pid in 0..1_000 {
            wheel.insert(receive_timer(50, pid));
        }
        wheel.insert(receive_timer(60, 5_000));
        let pid = |timer: &Timer| match timer.kind {
            TimerKind::Recv { pid, .. } => pid,
            _ => unreachable!(),
        };
        let mut order = Vec::new();
        for round in 0..10 {
            let mut fired = Vec::new();
            assert!(!wheel.advance(100, 100, &mut fired), "round {round}");
            assert_eq!(fired.len(), 100);
            assert!(fired.iter().all(|timer| timer.deadline == 50));
            order.extend(fired.iter().map(pid));
            // Every timer up to the cursor has fired; the earliest left is still due.
            assert_eq!(wheel.cursor, 49);
            assert_eq!(wheel.next_deadline(), Some(50));
            if round == 4 {
                let node = wheel.insert(receive_timer(10, 6_000));
                assert_eq!(wheel.nodes[node].timer.as_ref().map(|timer| timer.deadline), Some(50));
            }
        }
        assert_eq!(order, (0..1_000).collect::<Vec<_>>());
        let mut fired = Vec::new();
        assert!(wheel.advance(100, 100, &mut fired));
        assert_eq!(fired.iter().map(pid).collect::<Vec<_>>(), [6_000, 5_000]);
        assert_eq!(wheel.cursor, 100);
        assert_eq!(wheel.next_deadline(), None);
    }

    /// `run_timers` fires at most its limit and leaves the rest due, so the scheduler fires
    /// them on its next turn; a Wasm step's limit is what its budget pays for, and at least
    /// one timer per step.
    #[test]
    fn run_timers_fires_at_most_its_limit_and_the_step_pays_for_them() {
        let rt = runtime();
        let sched = Scheduler::new(95);
        // A fresh wheel clamps deadlines to at least 1 ms: be past it so they are due.
        while rt.now_ms() < 1 {
            std::thread::yield_now();
        }
        let now = rt.now_ms();
        {
            let mut wheel = sched.lock_timers();
            for tref in 0..1_000 {
                wheel.insert(send_timer(now, 8_000_000 + tref));
            }
        }
        let mut runs = Vec::new();
        loop {
            match sched.run_timers(rt, TIMERS_PER_RUN) {
                0 => break,
                fired => runs.push(fired),
            }
            if runs.len() < 10 {
                assert!(sched.next_timer().is_some_and(|deadline| deadline <= rt.now_ms()));
            }
        }
        assert_eq!(runs, [TIMERS_PER_RUN; 10]);
        assert_eq!(sched.next_timer(), None);

        let reds = abi::CONTEXT_REDS as u64;
        assert_eq!(timer_limit(reds, false), TIMERS_PER_RUN);
        assert_eq!(timer_limit(10 * TIMER_FIRE_REDS, true), 10);
        assert_eq!(timer_limit(TIMER_FIRE_REDS - 1, true), 0);
        assert_eq!(timer_limit(0, false), 1, "a step fires at least one timer");
        // Runnable processes keep half: a full slice pays for 50 timers, and a budget of 1
        // still fires the step's one timer and leaves the process its reduction.
        assert_eq!(timer_limit(timer_share(reds, true), false), TIMERS_PER_RUN / 2);
        assert_eq!(timer_share(1, true), 0);
        assert_eq!(timer_limit(timer_share(1, true), false), 1);
    }

    #[test]
    fn timer_wheel_reused_node_rejects_a_reference_from_expiry() {
        let mut wheel = TimerWheel::new();
        let old_node = wheel.insert(send_timer(1, 9));
        let mut fired = Vec::new();
        wheel.advance(1, usize::MAX, &mut fired);
        assert_eq!(fired.len(), 1);
        let new_node = wheel.insert(send_timer(99, 10));
        assert_eq!(old_node, new_node);
        assert!(wheel.cancel(old_node, 9).is_none());
        assert_eq!(wheel.next_deadline(), Some(99));
        assert!(wheel.cancel(new_node, 10).is_some());
    }

    #[test]
    fn cancel_timer_unlinks_the_published_send_timer() {
        let rt = runtime();
        let tref = send_after(60_000, Eterm::NIL, OwnedTerm::immediate(Eterm::NIL));
        let (scheduler, node) = {
            let refs = rt.root.timer_refs.lock().unwrap_or_else(|e| e.into_inner());
            let entry = refs.get(&tref).expect("queued timer ref");
            (entry.scheduler, entry.node)
        };
        assert!(read_timer(tref).is_some());
        assert!(cancel_timer(tref).is_some());
        assert_eq!(read_timer(tref), None);
        assert_eq!(cancel_timer(tref), None);
        let wheel = rt.schedulers[scheduler]
            .timers
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let remaining = wheel.nodes.get(node).and_then(|node| node.timer.as_ref());
        assert!(!remaining.is_some_and(
            |timer| matches!(timer.kind, TimerKind::Send { tref: id, .. } if id == tref)
        ));
    }

    /// A spawn reply that reaches a requester while it exits ends the link the new process
    /// holds with the requester's own exit reason (OTP `handle_dist_spawn_reply_exiting`), so
    /// that a `normal` exit leaves a child that does not trap exits alive; only a requester
    /// already gone answers `noproc`.
    /// When its stack cannot be reserved (the process limit), a spawn from Erlang code raises
    /// `system_limit`, a `spawn_request` answers `{Tag, Ref, error, system_limit}`, and the
    /// caller runs on, as at OTP 29.1.2's process limit
    /// (`erl +P 1024`: `spawn/1,3`, `spawn_link`, `spawn_monitor`, `spawn_opt` raise
    /// `error:system_limit`; `spawn_request` returns a reference and replies
    /// `{spawn_reply, Ref, error, system_limit}`, also with `{reply, error_only}`, and nothing
    /// with `{reply, no}`).
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn a_spawn_at_the_process_limit_raises_system_limit() {
        let result = spawn_and_wait(
            |proc| {
                let p = proc.process();
                asm_ctx::REFUSE_STACKS.with(|refuse| refuse.set(true));
                let spawn = crate::bif::lookup(crate::atom!("erlang"), crate::atom!("spawn"), 3)
                    .expect("erlang:spawn/3");
                let args = [crate::atom!("erlang"), crate::atom!("self"), Eterm::NIL];
                let refused = crate::bif::call(p, spawn, &args);
                assert_eq!(refused, Err(crate::bif::Exc::system_limit()));
                let tag = crate::atom!("spawn_reply");
                let reference = crate::exports::erlang_spawn_request(p, &[args[0], args[1], args[2], Eterm::NIL]).unwrap();
                assert!(reference.is_ref());
                // Cleared before `receive`, which may switch this process out.
                asm_ctx::REFUSE_STACKS.with(|refuse| refuse.set(false));
                let reply = proc
                    .receive(
                        |t| t.is_tuple() && t.tuple_elems().first() == Some(&tag),
                        Some(std::time::Duration::from_secs(1)),
                    )
                    .expect("the spawn reply");
                let reply = reply.tuple_elems();
                assert_eq!(reply.len(), 4);
                assert!(crate::term::eq_exact(reply[1], reference));
                assert_eq!(reply[2], Eterm::ERROR);
                assert_eq!(reply[3], crate::atom!("system_limit"));
                assert!(crate::bif::call(proc.process(), spawn, &args).unwrap().is_local_pid());
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    #[test]
    fn spawn_reply_to_an_exiting_requester_ends_the_link_with_its_exit_reason() {
        let result = spawn_and_wait(
            move |proc| {
                let child = proc.pid();
                // No process has this id: the requester is gone, or exiting.
                let requester = Eterm::from_pid(0x0f0f_0f0f);
                assert!(lookup(requester.pid_id()).is_none());
                let reply = |p: &mut Process| {
                    assert!(p.add_link(requester, None));
                    Signal::Remote(Box::new(RemoteSignal::SpawnReply {
                        ref_id: new_ref_id(),
                        result: OwnedTerm::copy_of(child),
                        link: true,
                        monitor: false,
                        monitor_requested: false,
                        monitor_tag: None,
                        priority: false,
                        tag: None,
                    }))
                };
                let exit_from_requester = |proc: &mut Proc| {
                    let exit = proc
                        .receive(
                            |t| t.is_tuple() && t.tuple_elems().get(1) == Some(&requester),
                            Some(std::time::Duration::from_secs(1)),
                        )
                        .expect("the link exit");
                    exit.tuple_elems()[2]
                };
                let signal = reply(proc.process());
                answer_dead_signal(requester.pid_id(), signal, Some(Eterm::NORMAL));
                assert_eq!(exit_from_requester(proc), Eterm::NORMAL);
                let signal = reply(proc.process());
                answer_dead_signal(requester.pid_id(), signal, None);
                assert_eq!(exit_from_requester(proc), crate::atom!("noproc"));
            },
            SpawnOpts {
                trap_exit: true,
                ..SpawnOpts::default()
            },
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    #[test]
    fn drains_priority_hint_published_after_its_signal_was_taken() {
        let port = Eterm::from_port(1);
        let result = spawn_and_wait(
            move |proc| {
                let p = proc.process();
                p.trap_exit = true;
                p.mbox
                    .push(OwnedTerm::immediate(Eterm::small(42)), false);
                assert!(p.add_link(port, Some(false)));

                // Interleave the consumer between the producer's signal and hint.
                p.shared().inbound.push(Signal::Exit {
                    from: port,
                    reason: OwnedTerm::immediate(Eterm::NORMAL),
                    kind: ExitKind::Link,
                });
                fetch_signals(p);
                assert!(p.shared().inbound.is_empty());
                p.shared().prio_hint.store(1, Ordering::SeqCst);
                assert_eq!(p.mbox.peek(), Some(Eterm::small(42)));

                fetch_signals(p);
                assert_eq!(p.shared().prio_hint.load(Ordering::SeqCst), 0);
                p.mbox.reset_to_priority();
                let exit = proc
                    .receive(
                        |t| t.is_tuple() && t.tuple_elems().get(1) == Some(&port),
                        Some(std::time::Duration::ZERO),
                    )
                    .expect("the linked port exit is reachable after the ordinary message");
                assert_eq!(exit.tuple_elems()[2], Eterm::NORMAL);
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    /// The `'DOWN'` of a pid already gone is not there for `receive ... after 0` (`fetch_signals`)
    /// until the process has been scheduled out; that of a name nobody has is there at once.
    #[test]
    fn down_of_a_pid_already_gone_waits_for_the_switch_out() {
        let result = spawn_and_wait(
            |proc| {
                let gone = Eterm::from_pid(u64::MAX >> 10);
                let mref = monitor(proc.process(), gone).word(0);
                fetch_signals(proc.process());
                assert!(has_monitor(proc.process(), mref) && proc.process().mbox.is_empty());
                proc.yield_now();
                fetch_signals(proc.process());
                assert!(!has_monitor(proc.process(), mref));
                assert_eq!(proc.process().mbox.len(), 1);
                let mref = monitor(proc.process(), crate::atom!("a_name_nobody_has")).word(0);
                fetch_signals(proc.process());
                assert!(!has_monitor(proc.process(), mref));
                assert_eq!(proc.process().mbox.len(), 2);

                // What brings a waiting `'DOWN'` forward, and what does not (OTP 29.1.2).
                let other = proc.spawn(|c| {
                    let _ = c.receive(|_| true, Some(std::time::Duration::from_secs(30)));
                });
                let me = proc.pid();
                let released_by = |proc: &mut Proc, call: &dyn Fn(&mut Process)| {
                    let mref = monitor(proc.process(), gone).word(0);
                    call(proc.process());
                    fetch_signals(proc.process());
                    let released = !has_monitor(proc.process(), mref);
                    demonitor_id(proc.process(), mref);
                    released
                };
                let bif = |p: &mut Process, name: &str, args: &[Eterm]| {
                    let idx = crate::bif::lookup(crate::atom!("erlang"), crate::atom::atom(name), args.len());
                    crate::bif::call(p, idx.expect("a builtin"), args).expect("the call succeeds");
                };
                let process = crate::atom!("process");
                assert!(released_by(proc, &|p| bif(p, "yield", &[])));
                assert!(released_by(proc, &|p| bif(p, "monitor", &[process, other])));
                assert!(released_by(proc, &|p| bif(p, "monitor", &[process, gone])));
                assert!(!released_by(proc, &|_| {}));
                assert!(!released_by(proc, &|p| bif(p, "monitor", &[process, me])));
                assert!(!released_by(proc, &|p| bif(p, "monitor", &[process, crate::atom!("a_name_nobody_has")])));
                assert!(!released_by(proc, &|p| {
                    bif(p, "monitor", &[crate::atom!("time_offset"), crate::atom!("clock_service")]);
                }));
                // The link before the message: `other` ends with its first message, and a link to a process
                // that has ended is a `noproc` exit, which ends this one.
                assert!(!released_by(proc, &|p| bif(p, "link", &[other])));
                assert!(!released_by(proc, &|p| bif(p, "send", &[other, Eterm::OK])));
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    #[test]
    fn priority_monitor_down_and_reply_demonitor_preempt_normal_messages() {
        let result = spawn_and_wait(
            move |proc| {
                // 1. Priority 'DOWN' from a live target preempts an ordinary queued message.
                let spawned = spawn_rust_ex(
                    Box::new(|_child| {}),
                    SpawnOpts {
                        monitor: true,
                        monitor_priority: true,
                        ..Default::default()
                    },
                    Some(proc.process()),
                );
                let mref = spawned.monitor.expect("spawn monitor ref");
                let mref_id = mref.word(0);
                proc.process()
                    .mbox
                    .push(OwnedTerm::immediate(Eterm::small(1)), false);
                while has_monitor(proc.process(), mref_id) {
                    proc.yield_now();
                    fetch_signals(proc.process());
                }
                let first = proc
                    .receive(|_| true, Some(std::time::Duration::ZERO))
                    .expect("priority DOWN preempts ordinary message");
                assert!(first.is_tuple() && first.tuple_elems()[0] == crate::atom!("DOWN"));
                assert_eq!(first.tuple_elems()[1].word(0), mref_id);
                let second = proc
                    .receive(|_| true, Some(std::time::Duration::ZERO))
                    .expect("ordinary message after priority DOWN");
                assert_eq!(second, Eterm::small(1));

                // 2. Priority noproc 'DOWN' also preempts ordinary messages.
                let p = proc.process();
                p.mbox.push(OwnedTerm::immediate(Eterm::small(2)), false);
                let dead_ref =
                    monitor_tagged(p, crate::atom!("nonexistent_prio_mon_target"), None, true);
                let dead_ref_id = dead_ref.word(0);
                let first = proc
                    .receive(|_| true, Some(std::time::Duration::ZERO))
                    .expect("priority noproc DOWN");
                assert!(first.is_tuple() && first.tuple_elems()[0] == crate::atom!("DOWN"));
                assert_eq!(first.tuple_elems()[1].word(0), dead_ref_id);
                assert_eq!(first.tuple_elems()[4], crate::atom!("noproc"));
                let second = proc
                    .receive(|_| true, Some(std::time::Duration::ZERO))
                    .expect("ordinary message after priority noproc DOWN");
                assert_eq!(second, Eterm::small(2));

                // 3. [{alias, reply_demonitor}, priority]: priority reply preempts normal message
                // and automatically demonitors so child exit produces no 'DOWN'.
                let parent_pid = proc.pid();
                let sent_both = Arc::new(AtomicBool::new(false));
                let sent_both_child = sent_both.clone();
                let spawned2 = spawn_rust_ex(
                    Box::new(move |child| {
                        let alias = child
                            .receive(|_| true, Some(std::time::Duration::from_secs(2)))
                            .expect("alias ref from parent");
                        child.send(parent_pid, Eterm::small(10));
                        child.send_priority(alias, Eterm::small(99));
                        sent_both_child.store(true, Ordering::Release);
                    }),
                    SpawnOpts {
                        monitor: true,
                        monitor_alias: Some(AliasMode::ReplyDemonitor),
                        monitor_priority: true,
                        ..Default::default()
                    },
                    Some(proc.process()),
                );
                let alias_ref = spawned2.monitor.expect("alias monitor ref");
                let alias_id = alias_ref.word(0);
                proc.send(spawned2.pid, alias_ref);
                while !sent_both.load(Ordering::Acquire) {
                    proc.yield_now();
                }
                fetch_signals(proc.process());
                let first = proc
                    .receive(|_| true, Some(std::time::Duration::ZERO))
                    .expect("priority reply preempts ordinary message");
                assert_eq!(first, Eterm::small(99));
                let second = proc
                    .receive(|_| true, Some(std::time::Duration::ZERO))
                    .expect("ordinary message after priority reply");
                assert_eq!(second, Eterm::small(10));
                assert!(!has_monitor(proc.process(), alias_id));
                let down = proc.receive(
                    |t| t.is_tuple() && t.tuple_elems()[0] == crate::atom!("DOWN"),
                    Some(std::time::Duration::from_millis(50)),
                );
                assert_eq!(down, None);
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    #[test]
    fn idle_park_wait_is_event_driven_and_respects_all_deadlines() {
        // Fully idle (no timer, no grace, no cached large blocks) -> indefinite park().
        assert_eq!(compute_idle_park_wait(1_000, None, None, None), None);
        // Due timer -> immediate wake (Duration::ZERO).
        assert_eq!(
            compute_idle_park_wait(1_000, Some(995), None, None),
            Some(Duration::ZERO)
        );
        assert_eq!(
            compute_idle_park_wait(1_000, Some(1_000), None, None),
            Some(Duration::ZERO)
        );
        // Distant timer (> 50ms) is NOT clamped to 50ms.
        assert_eq!(
            compute_idle_park_wait(1_000, Some(31_000), None, None),
            Some(Duration::from_secs(30))
        );
        // Peer locality grace caps a distant timer.
        assert_eq!(
            compute_idle_park_wait(1_000, Some(31_000), Some(8_000), None),
            Some(Duration::from_nanos(9_000))
        );
        // Pending large-block release caps a distant timer or indefinite park.
        assert_eq!(
            compute_idle_park_wait(1_000, None, None, Some(1_250)),
            Some(Duration::from_millis(250))
        );
        assert_eq!(
            compute_idle_park_wait(1_000, Some(31_000), None, Some(1_250)),
            Some(Duration::from_millis(250))
        );
        // Earlier timer wins over large-block release.
        assert_eq!(
            compute_idle_park_wait(1_000, Some(1_040), None, Some(1_250)),
            Some(Duration::from_millis(40))
        );
    }

    #[test]
    fn dirty_pool_handoff_spinner_cap_tracks_in_flight_and_age() {
        let pool = DirtyPool::new(false, 2);
        // No in-flight job -> no handoff spinner slot.
        assert!(pool.try_acquire_handoff_spinner(100_000).is_none());
        // One recent in-flight job -> exactly one scheduler may extend its spin.
        pool.last_push_ns.store(100_000, Ordering::Relaxed);
        pool.in_flight.store(1, Ordering::Relaxed);
        let g1 = pool
            .try_acquire_handoff_spinner(100_000 + 500_000)
            .expect("first spinner allowed");
        assert_eq!(pool.handoff_spinners.load(Ordering::Relaxed), 1);
        assert!(
            pool.try_acquire_handoff_spinner(100_000 + 500_000)
                .is_none(),
            "second spinner must not exceed in_flight=1"
        );
        // Increasing in_flight to 2 allows a second spinner.
        pool.in_flight.store(2, Ordering::Relaxed);
        let g2 = pool
            .try_acquire_handoff_spinner(100_000 + 500_000)
            .expect("second spinner allowed when in_flight=2");
        assert_eq!(pool.handoff_spinners.load(Ordering::Relaxed), 2);
        drop(g1);
        drop(g2);
        assert_eq!(pool.handoff_spinners.load(Ordering::Relaxed), 0);
        // Stale push (> DIRTY_SHORT_JOB_LIMIT_NS) is rejected.
        assert!(
            pool.try_acquire_handoff_spinner(100_000 + DIRTY_SHORT_JOB_LIMIT_NS + 1)
                .is_none()
        );
    }

    #[test]
    fn event_driven_park_wakes_reliably_on_push_and_timers() {
        // Exercises idle indefinite park -> timer wakeup (`receive ... after` & `send_after`)
        // and cross-process message wakeup across repeated idle gaps (> 50ms) with 0 lost wakes.
        let result = spawn_and_wait(
            move |proc| {
                let me = proc.pid();
                for round in 0..8i64 {
                    let tref = send_after(15, me, OwnedTerm::immediate(Eterm::small(round)));
                    let got = proc
                        .receive(
                            |t| t == Eterm::small(round),
                            Some(std::time::Duration::from_secs(2)),
                        )
                        .expect("send_after must wake parked scheduler");
                    assert_eq!(got, Eterm::small(round));
                    let _ = cancel_timer(tref);
                }
                // Cross-process wakeup after an idle gap > 60ms (past old 50ms poll interval).
                let child = spawn_rust_ex(
                    Box::new(move |c| {
                        let _ = c.receive(|_| false, Some(std::time::Duration::from_millis(65)));
                        c.send(me, Eterm::small(777));
                    }),
                    SpawnOpts::default(),
                    Some(proc.process()),
                );
                let _ = child;
                let got = proc
                    .receive(
                        |t| t == Eterm::small(777),
                        Some(std::time::Duration::from_secs(2)),
                    )
                    .expect("cross-process send after >60ms idle must wake parked scheduler");
                assert_eq!(got, Eterm::small(777));
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    #[test]
    fn spin_preemption_cooldown_suppresses_spin_until_expiry() {
        let rt = runtime();
        let sched = &rt.schedulers[0];
        let mut spinning = false;
        let now = rt.now_ns();
        sched
            .spin_backoff_until_ns
            .store(now + 60_000_000_000, Ordering::Relaxed);
        let t0 = Instant::now();
        let mut spin_deadline_ns = 0u64;
        let _ = sched.spin_for_work(rt, &mut spinning, &mut spin_deadline_ns);
        let elapsed = t0.elapsed();
        sched.spin_backoff_until_ns.store(0, Ordering::Relaxed);
        assert!(!spinning, "cooldown must not acquire spinner slot");
        assert!(
            elapsed < Duration::from_millis(5),
            "cooldown must skip spinning immediately, took {:?}",
            elapsed
        );
    }

    /// Serializes tests that mutate the global `runtime().oversub` / `dirty_cpu` state so
    /// parallel `cargo test` threads cannot stomp each other's save/restore windows.
    static OVERSUB_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

    /// RAII guard that restores global `rt.oversub` and `rt.dirty_cpu` fields even if a test
    /// panics mid-assertion.
    struct OversubTestGuard<'a> {
        _lock: std::sync::MutexGuard<'static, ()>,
        rt: &'a Runtime,
        prev_oversub: u64,
        prev_spin_skip: u64,
        prev_last_push: u64,
        in_flight_delta: usize,
    }

    impl<'a> OversubTestGuard<'a> {
        fn new(rt: &'a Runtime, oversub_ns: u64, last_push_ns: u64, in_flight_delta: usize) -> Self {
            let lock = OVERSUB_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
            let prev_oversub = rt
                .oversub
                .spin_backoff_until_ns
                .swap(oversub_ns, Ordering::Relaxed);
            let prev_spin_skip = rt
                .oversub
                .spin_skip_until_ns
                .swap(oversub_ns, Ordering::Relaxed);
            let prev_last_push = rt
                .dirty_cpu
                .last_push_ns
                .swap(last_push_ns, Ordering::Relaxed);
            if in_flight_delta > 0 {
                rt.dirty_cpu
                    .in_flight
                    .fetch_add(in_flight_delta, Ordering::Relaxed);
            }
            Self {
                _lock: lock,
                rt,
                prev_oversub,
                prev_spin_skip,
                prev_last_push,
                in_flight_delta,
            }
        }
    }

    impl Drop for OversubTestGuard<'_> {
        fn drop(&mut self) {
            if self.in_flight_delta > 0 {
                self.rt
                    .dirty_cpu
                    .in_flight
                    .fetch_sub(self.in_flight_delta, Ordering::Relaxed);
            }
            self.rt
                .dirty_cpu
                .last_push_ns
                .store(self.prev_last_push, Ordering::Relaxed);
            self.rt
                .oversub
                .spin_skip_until_ns
                .store(self.prev_spin_skip, Ordering::Relaxed);
            self.rt
                .oversub
                .spin_backoff_until_ns
                .store(self.prev_oversub, Ordering::Relaxed);
        }
    }

    #[test]
    fn runtime_oversub_backoff_skips_dirty_handoff_spin() {
        // Pure predicate truth table (deterministic regardless of host speed):
        assert!(should_skip_idle_spin(0, 100, 0, false, 50_000, 1));
        assert!(should_skip_idle_spin(50_000, 100, 200, false, 50_000, 1));
        assert!(should_skip_idle_spin(50_000, 100, 0, true, 50_000, 1));
        assert!(should_skip_idle_spin(50_000, 100, 0, true, 0, 1));
        assert!(should_skip_idle_spin(50_000, 100, 0, false, 0, 0));
        // On a quiet host, consecutive spin-miss decay (budget_ns == 0) still permits
        // bounded dirty-CPU handoff spin when a dirty job is in flight.
        assert!(!should_skip_idle_spin(50_000, 100, 0, false, 0, 1));
        assert!(!should_skip_idle_spin(50_000, 100, 100, false, 50_000, 0));

        // Live spin_for_work_budget must never enter the spin loop while rt.oversub is active,
        // even with a dirty-CPU job actively in flight.
        let rt = runtime();
        let sched = &rt.schedulers[0];
        let now = rt.now_ns();
        let guard = OversubTestGuard::new(rt, now + 60_000_000_000, now, 1);
        let entries_before = sched.spin_loop_entries.load(Ordering::Relaxed);
        let mut spinning = false;
        let mut spin_deadline_ns = 0u64;
        let outcome = sched.spin_for_work_budget(rt, &mut spinning, &mut spin_deadline_ns, 50_000);
        let entries_after = sched.spin_loop_entries.load(Ordering::Relaxed);
        drop(guard);
        assert!(!spinning, "oversub backoff must not acquire spinner slot");
        assert!(
            matches!(outcome, SpinOutcome::Skipped | SpinOutcome::FoundWork),
            "oversub backoff must never time out a dirty handoff spin"
        );
        assert_eq!(
            entries_after, entries_before,
            "oversub backoff must skip the spin loop deterministically"
        );
    }

    #[test]
    fn effective_spin_budget_decays_exponentially_and_cuts_off_at_three_misses() {
        assert_eq!(effective_spin_budget_ns(0, 0), 0);
        assert_eq!(effective_spin_budget_ns(50_000, 0), 50_000);
        assert_eq!(effective_spin_budget_ns(50_000, 1), 25_000);
        assert_eq!(effective_spin_budget_ns(50_000, 2), 12_500);
        assert_eq!(effective_spin_budget_ns(50_000, 3), 0);
        assert_eq!(effective_spin_budget_ns(50_000, 10), 0);
    }

    #[test]
    fn runtime_oversubscription_backoff_triggers_on_repeated_or_severe_slow_wakes() {
        let oversub = OversubscriptionBackoff::new();
        let base = 1_000_000_000u64;

        // 1. Fast wake (< 100 us) must NOT arm backoff.
        assert_eq!(oversub.observe_wake_latency(base + 5_000, base), 5_000);
        assert!(!oversub.is_active(base + 5_000));

        // 2. Single moderate slow wake (120 us, e.g. isolated C-state exit) must NOT arm backoff.
        assert_eq!(oversub.observe_wake_latency(base + 120_000, base), 120_000);
        assert!(!oversub.is_active(base + 120_000));

        // 3. Second moderate slow wake within WAKE_OVERSUB_WINDOW_NS MUST arm backoff.
        let t2 = base + 500_000;
        assert_eq!(oversub.observe_wake_latency(t2 + 120_000, t2), 120_000);
        assert!(oversub.is_active(t2 + 120_000 + SPIN_BACKOFF_COOLDOWN_NS - 1));
        assert!(!oversub.is_active(t2 + 120_000 + SPIN_BACKOFF_COOLDOWN_NS));

        // 4. Single severe slow wake (> 250 us) MUST arm backoff immediately.
        let oversub2 = OversubscriptionBackoff::new();
        let t3 = base + 50_000_000;
        assert_eq!(oversub2.observe_wake_latency(t3 + 300_000, t3), 300_000);
        assert!(oversub2.is_active(t3 + 300_000 + SPIN_BACKOFF_COOLDOWN_NS - 1));

        // 5. Stale `wake_sent_ns` (skipped park or timestamp predating this sleep cycle) must
        //    never arm oversubscription backoff even when `wake_now - sent` is arbitrarily huge.
        let oversub3 = OversubscriptionBackoff::new();
        assert!(!observe_park_wakeup(
            &oversub3,
            false,
            base,
            base,
            base + 10_000_000,
            50_000
        ));
        assert!(!observe_park_wakeup(
            &oversub3,
            true,
            base - 1,
            base,
            base + 10_000_000,
            50_000
        ));
        assert!(!oversub3.is_active(base + 10_000_000));

        // 6. `should_reset_spin_misses`: resets on fast wake OR when work arrived within
        //    `max(spin_ns, MIN_SPIN_RESET_WINDOW_NS)` of parking (preventing permanent
        //    spin=0 lockout on VMs/macOS even when `spin_ns` is lowered to 10 us).
        assert!(should_reset_spin_misses(10_000, 1_000_000, 500_000, 50_000));
        assert!(should_reset_spin_misses(60_000, 520_000, 500_000, 50_000));
        assert!(!should_reset_spin_misses(60_000, 700_000, 500_000, 50_000));
        assert!(should_reset_spin_misses(60_000, 520_000, 500_000, 10_000));
        assert!(!should_reset_spin_misses(60_000, 700_000, 500_000, 10_000));

        // 7. Netpoller `on_wake` timestamp prevents post-epoll TCP delivery work (e.g. 500 us)
        //    from falsely triggering `OversubscriptionBackoff` on an uncontended host, and
        //    skips invoking the fallback clock closure when `wake_at_ns != 0`.
        let oversub4 = OversubscriptionBackoff::new();
        let sent_ns = base + 10_000;
        let on_wake_ns = sent_ns + 12_000; // fast 12 us epoll wake
        let post_delivery_ns = on_wake_ns + 500_000; // 500 us of socket delivery work
        let mut fallback_called = false;
        let resolved = resolve_park_wake_ns(on_wake_ns, || {
            fallback_called = true;
            post_delivery_ns
        });
        assert_eq!(resolved, on_wake_ns);
        assert!(!fallback_called);
        assert!(observe_park_wakeup(
            &oversub4,
            true,
            sent_ns,
            base,
            resolved,
            50_000
        ));
        assert!(!oversub4.is_active(post_delivery_ns));
        // Non-netpoller parks pass `wake_at_ns == 0` and fall back to `rt.now_ns()`.
        assert_eq!(
            resolve_park_wake_ns(0, || {
                fallback_called = true;
                post_delivery_ns
            }),
            post_delivery_ns
        );
        assert!(fallback_called);

        // 8. Late concurrent `wake()` racing `on_wake` (`sent_ns > wake_now_ns`) must be
        //    rejected rather than saturating to 0 ns and falsely resetting `spin_misses`.
        let oversub5 = OversubscriptionBackoff::new();
        let late_sent_ns = on_wake_ns + 5_000;
        assert!(!observe_park_wakeup(
            &oversub5,
            true,
            late_sent_ns,
            base,
            on_wake_ns,
            50_000
        ));
        assert!(!oversub5.is_active(late_sent_ns));

        // 9. Out-of-order delayed moderate slow wakes (`112ms -> delayed 100ms -> 114ms`) must
        //    never rewind `last_slow_wake_ns` or falsely match a >10ms gap, while still arming
        //    on the subsequent `114ms` sample within 10ms of `112ms`.
        let oversub6 = OversubscriptionBackoff::new();
        let t_100 = base + 100_000_000;
        let t_112 = base + 112_000_000;
        let t_114 = base + 114_000_000;
        // B commits 112ms first (single moderate wake -> not active).
        assert_eq!(
            oversub6.observe_wake_latency(t_112, t_112 - 120_000),
            120_000
        );
        assert!(!oversub6.is_active(t_112));
        // A commits delayed 100ms sample (12ms earlier -> outside 10ms window, must NOT arm
        // and must NOT rewind `last_slow_wake_ns` from 112ms to 100ms).
        assert_eq!(
            oversub6.observe_wake_latency(t_100, t_100 - 120_000),
            120_000
        );
        assert!(!oversub6.is_active(t_112));
        // C commits 114ms sample (2ms after 112ms -> inside 10ms window, MUST arm from 114ms).
        assert_eq!(
            oversub6.observe_wake_latency(t_114, t_114 - 120_000),
            120_000
        );
        assert!(oversub6.is_active(t_114 + SPIN_BACKOFF_COOLDOWN_NS - 1));
        assert!(!oversub6.is_active(t_114 + SPIN_BACKOFF_COOLDOWN_NS));

        // Delayed sample *within* 10ms of a newer sample must set cooldown from the newer time.
        let oversub7 = OversubscriptionBackoff::new();
        let t_108 = base + 108_000_000;
        assert_eq!(
            oversub7.observe_wake_latency(t_108, t_108 - 120_000),
            120_000
        );
        assert_eq!(
            oversub7.observe_wake_latency(t_100, t_100 - 120_000),
            120_000
        );
        assert!(oversub7.is_active(t_108 + SPIN_BACKOFF_COOLDOWN_NS - 1));
        assert!(!oversub7.is_active(t_108 + SPIN_BACKOFF_COOLDOWN_NS));

        // 10. Commutativity between severe and moderate slow wakes within 10ms:
        //     `100ms severe -> 108ms moderate` and `108ms moderate -> 100ms severe` must both
        //     produce the exact same `108ms + SPIN_BACKOFF_COOLDOWN_NS` deadline.
        let oversub8 = OversubscriptionBackoff::new();
        assert_eq!(
            oversub8.observe_wake_latency(t_100, t_100 - 300_000),
            300_000
        );
        assert_eq!(
            oversub8.observe_wake_latency(t_108, t_108 - 120_000),
            120_000
        );
        assert!(oversub8.is_active(t_108 + SPIN_BACKOFF_COOLDOWN_NS - 1));
        assert!(!oversub8.is_active(t_108 + SPIN_BACKOFF_COOLDOWN_NS));

        let oversub9 = OversubscriptionBackoff::new();
        assert_eq!(
            oversub9.observe_wake_latency(t_108, t_108 - 120_000),
            120_000
        );
        assert_eq!(
            oversub9.observe_wake_latency(t_100, t_100 - 300_000),
            300_000
        );
        assert!(oversub9.is_active(t_108 + SPIN_BACKOFF_COOLDOWN_NS - 1));
        assert!(!oversub9.is_active(t_108 + SPIN_BACKOFF_COOLDOWN_NS));
    }

    #[test]
    fn spin_for_work_returns_skipped_under_cooldown_without_counting_miss() {
        let rt = runtime();
        let sched = Scheduler::new(96);
        let now = rt.now_ns();
        sched
            .spin_backoff_until_ns
            .store(now + 60_000_000_000, Ordering::Relaxed);
        let mut spinning = false;
        let mut spin_deadline_ns = 0u64;
        let outcome = sched.spin_for_work_budget(rt, &mut spinning, &mut spin_deadline_ns, 50_000);
        assert_ne!(
            outcome,
            SpinOutcome::TimedOut,
            "cooldown skip must never be miscounted as a spin timeout miss"
        );
        assert!(!spinning);
        // Zero budget with no dirty work also returns Skipped (or FoundWork if another test queued work).
        sched.spin_backoff_until_ns.store(0, Ordering::Relaxed);
        let outcome_zero = sched.spin_for_work_budget(rt, &mut spinning, &mut spin_deadline_ns, 0);
        assert_ne!(outcome_zero, SpinOutcome::TimedOut);
        if spinning {
            rt.spinners.fetch_sub(1, Ordering::SeqCst);
        }
    }

    #[test]
    fn scheduler_yield_phase_contention_threshold_and_hit_exit() {
        let rt = runtime();
        // Anchor synthetic clock 60 s ahead of real wall time so concurrent host preemption on
        // live background scheduler threads cannot latch `rt.oversub` above `base`. Injecting
        // local `has_work` and `forced_dirty_handoff = Some(true)` fully isolates this test from
        // global `rt.dirty_cpu` and parallel tests' stealable queues.
        let base = rt.now_ns().saturating_add(60_000_000_000);
        let _guard = OversubTestGuard::new(rt, 0, base, 0);

        // Subcase A: ~900 us and exact == 1_000 us jumps in yield_phase (strict `>`) must NOT
        // set the private `sched.spin_backoff_until_ns`.
        for jump_ns in [900_000u64, YIELD_CONTENTION_THRESHOLD_NS] {
            let sched = Scheduler::new(97);
            rt.oversub.spin_backoff_until_ns.store(0, Ordering::Relaxed);
            rt.oversub.spin_skip_until_ns.store(0, Ordering::Relaxed);
            rt.spinners.fetch_add(1, Ordering::SeqCst);
            let mut spinning = true;
            let mut deadline_ns = base + 50_000;
            let mut step = 0usize;
            let outcome = sched.spin_for_work_budget_clock_with(
                rt,
                &mut spinning,
                &mut deadline_ns,
                50_000,
                || {
                    step += 1;
                    match step {
                        1 => base,
                        2 => base + DIRTY_HANDOFF_HOT_SPIN_NS + 5_000,
                        _ => base + DIRTY_HANDOFF_HOT_SPIN_NS + 5_000 + jump_ns,
                    }
                },
                |_, _, _| false,
                Some(true),
            );
            if spinning {
                rt.spinners.fetch_sub(1, Ordering::SeqCst);
            }
            assert!(
                step >= 3,
                "Subcase A ({jump_ns} ns) must enter yield_phase and run step 3 (got step={step}, outcome={outcome:?})"
            );
            assert_eq!(outcome, SpinOutcome::TimedOut);
            assert_eq!(
                sched.spin_backoff_until_ns.load(Ordering::Relaxed),
                0,
                "yield_phase jump {jump_ns} ns (<= 1 ms) must not set spin_backoff_until_ns"
            );
        }

        // Subcase B: >1 ms jump in yield_phase miss must latch backoff + rt.oversub and return Skipped.
        {
            let sched = Scheduler::new(98);
            rt.oversub.spin_backoff_until_ns.store(0, Ordering::Relaxed);
            rt.oversub.spin_skip_until_ns.store(0, Ordering::Relaxed);
            rt.spinners.fetch_add(1, Ordering::SeqCst);
            let mut spinning = true;
            let mut deadline_ns = base + 50_000;
            let mut step = 0usize;
            let outcome = sched.spin_for_work_budget_clock_with(
                rt,
                &mut spinning,
                &mut deadline_ns,
                50_000,
                || {
                    step += 1;
                    match step {
                        1 => base,
                        2 => base + DIRTY_HANDOFF_HOT_SPIN_NS + 5_000,
                        _ => {
                            base + DIRTY_HANDOFF_HOT_SPIN_NS
                                + 5_000
                                + YIELD_CONTENTION_THRESHOLD_NS
                                + 50_000
                        }
                    }
                },
                |_, _, _| false,
                Some(true),
            );
            if spinning {
                rt.spinners.fetch_sub(1, Ordering::SeqCst);
            }
            assert!(step >= 3, "Subcase B must enter yield_phase");
            assert_eq!(outcome, SpinOutcome::Skipped);
            assert!(
                sched.spin_backoff_until_ns.load(Ordering::Relaxed) > base,
                ">1 ms yield_phase jump must set spin_backoff_until_ns"
            );
            assert!(
                rt.oversub.is_active(base + 2_000_000),
                ">1 ms yield_phase jump must activate rt.oversub"
            );
        }

        // Subcase C: >1 ms jump in yield_phase followed by work arrival (hit exit) must still
        // latch backoff + rt.oversub while returning FoundWork.
        {
            let sched = Scheduler::new(99);
            rt.oversub.spin_backoff_until_ns.store(0, Ordering::Relaxed);
            rt.oversub.spin_skip_until_ns.store(0, Ordering::Relaxed);
            rt.spinners.fetch_add(1, Ordering::SeqCst);
            let mut spinning = true;
            let mut deadline_ns = base + 50_000;
            let mut step = 0usize;
            let outcome = sched.spin_for_work_budget_clock_with(
                rt,
                &mut spinning,
                &mut deadline_ns,
                50_000,
                || {
                    step += 1;
                    match step {
                        1 => base,
                        2 => {
                            sched.controls_pending.store(true, Ordering::Release);
                            base + DIRTY_HANDOFF_HOT_SPIN_NS + 5_000
                        }
                        _ => {
                            base + DIRTY_HANDOFF_HOT_SPIN_NS
                                + 5_000
                                + YIELD_CONTENTION_THRESHOLD_NS
                                + 50_000
                        }
                    }
                },
                |sched, _, _| sched.controls_pending.load(Ordering::Acquire),
                Some(true),
            );
            if spinning {
                rt.spinners.fetch_sub(1, Ordering::SeqCst);
            }
            assert!(!spinning, "yield_phase must not hold a spinner slot");
            assert!(step >= 3, "Subcase C must enter yield_phase and hit-exit");
            assert_eq!(outcome, SpinOutcome::FoundWork);
            assert!(
                sched.spin_backoff_until_ns.load(Ordering::Relaxed) > base,
                ">1 ms yield_phase hit exit must set spin_backoff_until_ns"
            );
            assert!(
                rt.oversub.is_active(base + 2_000_000),
                ">1 ms yield_phase hit exit must activate rt.oversub"
            );
        }

        // Subcase D: >1 ms jump in yield_phase followed by expired timer early-return must
        // symmetrically latch backoff + rt.oversub while returning FoundWork.
        {
            let sched = Scheduler::new(100);
            rt.oversub.spin_backoff_until_ns.store(0, Ordering::Relaxed);
            rt.oversub.spin_skip_until_ns.store(0, Ordering::Relaxed);
            rt.spinners.fetch_add(1, Ordering::SeqCst);
            let mut spinning = true;
            let mut deadline_ns = base + 50_000;
            let mut step = 0usize;
            let outcome = sched.spin_for_work_budget_clock_with(
                rt,
                &mut spinning,
                &mut deadline_ns,
                50_000,
                || {
                    step += 1;
                    match step {
                        1 => base,
                        2 => {
                            // Publish an already-expired timer deadline right as we enter
                            // yield_phase so the next iteration takes the timer-expiry exit.
                            sched.next_timer_deadline.store(0, Ordering::Relaxed);
                            base + DIRTY_HANDOFF_HOT_SPIN_NS + 5_000
                        }
                        _ => {
                            base + DIRTY_HANDOFF_HOT_SPIN_NS
                                + 5_000
                                + YIELD_CONTENTION_THRESHOLD_NS
                                + 50_000
                        }
                    }
                },
                |_, _, _| false,
                Some(true),
            );
            if spinning {
                rt.spinners.fetch_sub(1, Ordering::SeqCst);
            }
            assert!(step >= 3, "Subcase D must enter yield_phase and timer-exit");
            assert_eq!(outcome, SpinOutcome::FoundWork);
            assert!(
                sched.spin_backoff_until_ns.load(Ordering::Relaxed) > base,
                ">1 ms yield_phase timer exit must set spin_backoff_until_ns"
            );
            assert!(
                rt.oversub.is_active(base + 2_000_000),
                ">1 ms yield_phase timer exit must activate rt.oversub"
            );
        }
    }

    #[test]
    fn oversub_wake_compaction_gates_short_local_bursts_only() {
        let push_ns = 10_000_000;
        // len <= 1 never wakes a peer.
        assert!(!should_wake_peer_for_local_backlog(1, false, push_ns, push_ns));
        assert!(!should_wake_peer_for_local_backlog(
            1,
            true,
            push_ns + OVERSUB_WAKE_AGE_NS,
            push_ns
        ));
        // Quiet host wakes immediately on len > 1.
        assert!(should_wake_peer_for_local_backlog(2, false, push_ns, push_ns));
        // Under oversubscription, small young bursts (< OVERSUB_WAKE_LEN_THRESHOLD) stay compact
        // on the active scheduler, while deeper bursts wake peers immediately.
        assert!(!should_wake_peer_for_local_backlog(
            OVERSUB_WAKE_LEN_THRESHOLD - 1,
            true,
            push_ns + OVERSUB_WAKE_AGE_NS - 1,
            push_ns
        ));
        assert!(should_wake_peer_for_local_backlog(
            OVERSUB_WAKE_LEN_THRESHOLD,
            true,
            push_ns + 1,
            push_ns
        ));
        // Aged backlog (>= OVERSUB_WAKE_AGE_NS) wakes a peer so compute scales out.
        assert!(should_wake_peer_for_local_backlog(
            2,
            true,
            push_ns + OVERSUB_WAKE_AGE_NS,
            push_ns
        ));
        // Unrecorded push timestamp (0) fails open.
        assert!(should_wake_peer_for_local_backlog(2, true, push_ns, 0));

        // Expired OversubscriptionBackoff deadline resets to 0 via CAS so `may_be_active()`
        // returns to false on long-lived runtimes once oversubscription subsides.
        let oversub = OversubscriptionBackoff::new();
        assert!(!oversub.may_be_active());
        oversub.note_oversubscription(push_ns);
        assert!(oversub.may_be_active());
        assert!(oversub.is_active(push_ns + SPIN_BACKOFF_COOLDOWN_NS - 1));
        assert!(oversub.may_be_active());
        assert!(!oversub.is_active(push_ns + SPIN_BACKOFF_COOLDOWN_NS));
        assert!(
            !oversub.may_be_active(),
            "expired cooldown deadline must reset to 0 so quiet fast path resumes"
        );
        // Idle spin skipping stays active across `SPIN_SKIP_COOLDOWN_NS` (decoupled from the
        // shorter wake-compaction window) and resets cleanly once expired.
        assert!(oversub.is_spin_skipped(push_ns + SPIN_BACKOFF_COOLDOWN_NS));
        assert!(oversub.is_spin_skipped(push_ns + SPIN_SKIP_COOLDOWN_NS - 1));
        assert!(!oversub.is_spin_skipped(push_ns + SPIN_SKIP_COOLDOWN_NS));
    }

    #[test]
    fn steal_from_handles_stack_cap_16_and_vec_fallback_17() {
        let rt = runtime();
        let make_proc = |id: u64| -> ProcRef {
            let proc = Process::new(
                id,
                crate::process::Entry::Rust(None),
                crate::process::MIN_HEAP_SIZE,
                crate::asm_ctx::alloc_stack(64 * 1024),
            );
            Arc::new(ProcCell {
                p: UnsafeCell::new(proc),
                sh: Shared {
                    id,
                    state: AtomicU32::new(ST_RUNNABLE),
                    inbound: Default::default(),
                    prio_hint: AtomicUsize::new(0),
                    killed: AtomicBool::new(false),
                    timed_out: AtomicU64::new(0),
                    wait_gen: AtomicU64::new(0),
                    idle_heap_deadline: AtomicU64::new(0),
                    priority: AtomicU8::new(2),
                    home: AtomicUsize::new(0),
                    alive: AtomicBool::new(true),
                    system: AtomicBool::new(false),
                    named: AtomicBool::new(false),
                    literal_generation: AtomicU64::new(pterm::NO_BORROW),
                    group_leader: Mutex::new(None),
                    trace: Default::default(),
                },
            })
        };

        // Case 1: 32 queued -> take = 16 (exact STACK_STEAL_CAP fast path).
        // Case 2: 34 queued -> take = 17 (Vec fallback path).
        for (total, expected_take) in [(32usize, 16usize), (34usize, 17usize)] {
            let victim = Scheduler::new(97);
            let stealer = Scheduler::new(98);
            for i in 0..total {
                victim.push(make_proc(980_000 + (total as u64) * 100 + i as u64));
            }
            let first = stealer
                .steal_from(&victim, rt, false)
                .expect("should steal half of victim queue");
            assert_eq!(victim.len.load(Ordering::SeqCst), total - expected_take);
            assert_eq!(stealer.len.load(Ordering::SeqCst), expected_take - 1);
            let mut seen = std::collections::HashSet::new();
            assert!(seen.insert(first.sh.id));
            while let Some(p) = stealer.pop() {
                assert!(seen.insert(p.sh.id), "duplicate stolen pid");
            }
            while let Some(p) = victim.pop() {
                assert!(seen.insert(p.sh.id), "duplicate victim pid");
            }
            assert_eq!(seen.len(), total, "all processes accounted for without loss");
        }
    }

    #[test]
    fn classify_peer_never_returns_idle_when_len_nonzero() {
        let push_ns = 1_000_000;
        assert_eq!(
            classify_peer(0, 0, true, push_ns, push_ns),
            IdlePeerState::Idle
        );
        // len == 1, running, normal priority, inside grace window -> Grace(remaining), never Idle.
        assert_eq!(
            classify_peer(1, 0, true, push_ns, push_ns + STEAL_GRACE_NS - 400),
            IdlePeerState::Grace(400)
        );
        // len == 1 across exact grace boundary and beyond -> WorkAvailable, never Idle.
        assert_eq!(
            classify_peer(1, 0, true, push_ns, push_ns + STEAL_GRACE_NS),
            IdlePeerState::WorkAvailable
        );
        assert_eq!(
            classify_peer(1, 0, true, push_ns, push_ns + STEAL_GRACE_NS + 1),
            IdlePeerState::WorkAvailable
        );
        // len == 1 when peer is not running or has urgent work -> WorkAvailable immediately.
        assert_eq!(
            classify_peer(1, 0, false, push_ns, push_ns),
            IdlePeerState::WorkAvailable
        );
        assert_eq!(
            classify_peer(1, 1, true, push_ns, push_ns),
            IdlePeerState::WorkAvailable
        );
        // len >= 2 -> WorkAvailable immediately.
        assert_eq!(
            classify_peer(2, 0, true, push_ns, push_ns),
            IdlePeerState::WorkAvailable
        );
    }

    #[test]
    fn spin_cooldown_preserves_spinner_slot_when_work_is_available() {
        let rt = runtime();
        let sched = Scheduler::new(99);
        sched
            .spin_backoff_until_ns
            .store(rt.now_ns() + 60_000_000_000, Ordering::Relaxed);
        // Mark local work pending so `work_available(rt)` returns true immediately.
        sched.controls_pending.store(true, Ordering::SeqCst);
        let mut spinning = true;
        let mut spin_deadline_ns = 0u64;
        let found = sched.spin_for_work(rt, &mut spinning, &mut spin_deadline_ns);
        assert!(found, "cooldown early exit must still report available work");
        assert!(
            spinning,
            "spinner slot must stay owned for stop_spinning -> wake_spinner cascade"
        );
    }

    #[test]
    fn spin_for_work_preserves_deadline_across_steal_race_retries() {
        let rt = runtime();
        let sched = Scheduler::new(97);
        // Simulate a scheduler that already acquired a spinner slot and whose spin deadline
        // expired while racing to steal from a peer. Re-entering `spin_for_work` must NOT
        // grant a fresh `spin_ns` window.
        rt.spinners.fetch_add(1, Ordering::SeqCst);
        let mut spinning = true;
        let mut spin_deadline_ns = rt.now_ns().saturating_sub(1);
        let t0 = Instant::now();
        let found = sched.spin_for_work(rt, &mut spinning, &mut spin_deadline_ns);
        let elapsed = t0.elapsed();
        if found {
            // If another test concurrently had work on a peer, release our synthetic slot.
            rt.spinners.fetch_sub(1, Ordering::SeqCst);
        } else {
            assert!(!spinning, "expired deadline must release spinner slot");
            assert_eq!(spin_deadline_ns, 0, "expired deadline must reset to 0");
            assert!(
                elapsed < Duration::from_millis(5),
                "expired deadline must exit immediately without a fresh spin window (took {elapsed:?})"
            );
        }
    }

    /// A timer has a term of the scope it was set in until the thread that took it off its wheel is
    /// done with it. No process of the scope, and nothing in `timer_refs`, tells of it by then.
    #[test]
    fn a_scope_is_not_dissolved_while_a_timer_has_its_message() {
        use crate::scope::testing::{body, outcome, owner, started, MB};
        owner(|h| {
            let sched: &'static Scheduler = Box::leak(Box::new(Scheduler::new(97)));
            let entry = body(move |h| {
                let own = Eterm::from_atom(crate::atom::try_intern("an atom only a timer has").unwrap());
                let msg = OwnedTerm::build(|f| heap::make_tuple(f, &[own]));
                let (scope, tref) = (scope::current(), new_ref_id());
                sched.add_send_timer(scope, runtime().now_ms(), tref, h.pid(), msg);
                // What `run_timers` and a cancellation do first.
                assert!(scope.timer_refs.lock().unwrap().remove(&tref).is_some());
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            while scope.process_count() != 0 {
                h.yield_now();
            }
            assert!(h.receive_any(Some(Duration::from_millis(100))).is_none(), "the scope is gone, and the timer is not");
            while sched.run_timers(runtime(), 1) == 0 {
                h.yield_now();
            }
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            assert_eq!(scope.account().used(), 0);
        });
    }

    #[test]
    fn next_timer_deadline_tracks_insert_cancel_and_expiry_without_locking() {
        let rt = runtime();
        let sched = Scheduler::new(98);
        assert_eq!(sched.next_timer(), None);

        // The timer armed at `now` below must be due: a fresh wheel clamps deadlines to 1 ms.
        while rt.now_ms() < 1 {
            std::thread::yield_now();
        }
        let now = rt.now_ms();
        let d_far = now + 60_000;
        let d_mid = now + 30_000;
        let d_near = now + 10_000;

        // Out-of-order inserts track the earliest deadline without locking `timers`.
        sched.add_send_timer(rt.root(), d_far, 9_000_001, Eterm::NIL, OwnedTerm::immediate(Eterm::NIL));
        assert_eq!(sched.next_timer(), Some(d_far));
        sched.add_recv_timer(d_mid, 0, 1);
        assert_eq!(sched.next_timer(), Some(d_mid));
        let near_node = {
            let mut wheel = sched.lock_timers();
            wheel.insert(Timer {
                deadline: d_near,
                kind: TimerKind::Send {
                    scope: None,
                    tref: 9_000_002,
                    dest: Eterm::NIL,
                    msg: OwnedTerm::immediate(Eterm::NIL),
                },
            })
        };
        assert_eq!(sched.next_timer(), Some(d_near));

        // Cancelling the earliest timer advances `next_timer_deadline` to the next minimum.
        sched.remove_send_timer(near_node, 9_000_002);
        assert_eq!(sched.next_timer(), Some(d_mid));

        // An already-due timer fires via `run_timers` and restores `next_timer` to `d_mid`.
        sched.add_recv_timer(now, 0, 2);
        assert_eq!(sched.next_timer(), Some(now));
        sched.run_timers(rt, TIMERS_PER_RUN);
        assert_eq!(sched.next_timer(), Some(d_mid));

        // Clamping `u64::MAX` never collides with `NO_TIMER_DEADLINE`.
        let max_sched = Scheduler::new(97);
        max_sched.add_recv_timer(u64::MAX, 0, 3);
        assert_eq!(max_sched.next_timer(), Some(NO_TIMER_DEADLINE - 1));

        // Clean up the global timer_refs entry inserted above.
        rt.root.timer_refs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&9_000_001);
    }

    #[test]
    fn timer_wheel_full_scan_orders_wrapped_deadlines_before_later_slots() {
        let mut wheel = TimerWheel::new();
        let mut fired = Vec::new();
        let c = 100u64;
        wheel.advance(c, usize::MAX, &mut fired);
        assert!(fired.is_empty());

        let d1 = c + WHEEL_SLOTS as u64;
        let d2 = d1 + 1;
        // Insert d2 first so slot `(c + 1) % 1024` is populated before slot `c % 1024`.
        wheel.insert(Timer {
            deadline: d2,
            kind: TimerKind::Recv { pid: 2, gen: 2 },
        });
        wheel.insert(Timer {
            deadline: d1,
            kind: TimerKind::Recv { pid: 1, gen: 1 },
        });
        wheel.advance(d2, usize::MAX, &mut fired);
        let deadlines: Vec<u64> = fired.iter().map(|t| t.deadline).collect();
        assert_eq!(deadlines, vec![d1, d2]);
    }

    fn local_message_test_cell() -> ProcCell {
        let proc = Process::new(
            990_001,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        ProcCell {
            p: UnsafeCell::new(proc),
            sh: Shared {
                id: 990_001,
                state: AtomicU32::new(ST_RUNNING),
                inbound: Default::default(),
                prio_hint: AtomicUsize::new(0),
                killed: AtomicBool::new(false),
                timed_out: AtomicU64::new(0),
                wait_gen: AtomicU64::new(0),
                idle_heap_deadline: AtomicU64::new(0),
                priority: AtomicU8::new(2),
                home: AtomicUsize::new(0),
                alive: AtomicBool::new(true),
                system: AtomicBool::new(false),
                named: AtomicBool::new(false),
                literal_generation: AtomicU64::new(pterm::NO_BORROW),
                group_leader: Mutex::new(None),
                trace: Default::default(),
            },
        }
    }

    #[test]
    fn inline_local_message_uses_the_young_heap_or_falls_back_to_a_fragment() {
        let mut source = HeapFrag::new();
        let bytes = [42; 128];
        let binary = heap::make_binary(&mut source, &bytes);
        let message = heap::make_tuple(&mut source, &[Eterm::OK, binary]);

        for (mode, has_space, has_max_heap) in [
            (MessageQueueData::OnHeap, true, false),
            (MessageQueueData::OnHeap, false, false),
            (MessageQueueData::OffHeap, true, false),
            (MessageQueueData::OnHeap, true, true),
        ] {
            let cell = local_message_test_cell();
            let p = unsafe { cell.proc_mut() };
            p.mbox.set_data(mode);
            p.heap.set_binary_heap_floor(1);
            if has_max_heap {
                crate::max_heap::process_flag(p, Eterm::small(1000)).unwrap();
            }
            if !has_space {
                p.ctx.set_heap_limit(p.ctx.heap_top());
            }
            let direct = mode == MessageQueueData::OnHeap && has_space && !has_max_heap;
            let before = p.ctx.heap_top();
            handle_signal(
                p,
                Signal::InlineMsg(InlineMessage::from_term(message).unwrap()),
            );
            let received = p.mbox.peek().expect("queued message");
            let [tag, binary] = received.tuple_elems() else {
                panic!("expected a two-element tuple");
            };
            assert_eq!(*tag, Eterm::OK);
            assert_eq!(crate::binary::as_bytes(*binary), Some(bytes.as_slice()));
            let owned = p.mbox.remove().unwrap();
            assert_eq!(owned.frag.is_empty(), direct);
            assert!(p.heap.overflow.is_empty());
            if direct {
                assert_eq!(p.ctx.heap_top(), unsafe { before.add(6) });
                assert_eq!(p.heap.mso.len(), 1);
                assert!(p.heap.binary_gc_due());
            } else {
                assert_eq!(p.ctx.heap_top(), before);
                assert!(p.heap.mso.is_empty());
            }
        }
    }

    /// Which `Signal` variant `s` is: the match has no wildcard, so a new variant fails to compile
    /// here until `fetch_local_signals` queues one of it. Give `nth_signal` in `rt_calls/tests.rs` one as well (and
    /// raise its `KINDS`): nothing else checks that it has every kind.
    fn signal_variant(s: &Signal) -> &'static str {
        match s {
            Signal::Msg(_) => "Msg",
            Signal::InlineMsg(_) => "InlineMsg",
            Signal::MsgBatch { .. } => "MsgBatch",
            Signal::ProcessRequest(_) => "ProcessRequest",
            Signal::SystemTask(_) => "SystemTask",
            Signal::LiteralSweep => "LiteralSweep",
            Signal::RequestComplete => "RequestComplete",
            Signal::AliasMsg { .. } => "AliasMsg",
            Signal::PrioMsg { .. } => "PrioMsg",
            Signal::Foreign { .. } => "Foreign",
            Signal::Exit { .. } => "Exit",
            Signal::Link { .. } => "Link",
            Signal::Unlink { .. } => "Unlink",
            Signal::Monitor { .. } => "Monitor",
            Signal::MonitorDown { .. } => "MonitorDown",
            Signal::Demonitor { .. } => "Demonitor",
            Signal::Remote(r) => match **r {
                RemoteSignal::Link { .. } => "Remote.Link",
                RemoteSignal::Unlink { .. } => "Remote.Unlink",
                RemoteSignal::Exit { .. } => "Remote.Exit",
                RemoteSignal::SpawnReply { .. } => "Remote.SpawnReply",
            },
        }
    }

    /// Every variant `signal_variant` names.
    const SIGNAL_VARIANTS: [&str; 20] = [
        "Msg", "InlineMsg", "MsgBatch", "ProcessRequest", "SystemTask", "LiteralSweep",
        "RequestComplete", "AliasMsg", "PrioMsg", "Foreign", "Exit", "Link", "Unlink", "Monitor",
        "MonitorDown", "Demonitor", "Remote.Link", "Remote.Unlink", "Remote.Exit",
        "Remote.SpawnReply",
    ];

    const FETCH_LOCAL_LEADER: u64 = 990_101;
    const FETCH_LOCAL_NEW_LEADER: u64 = 990_102;

    /// Prepares `p` and returns the signals of every `Signal` variant, each one that changes
    /// `p` when handled (the state `FetchLocalState` reads): messages of every kind, the
    /// requests of `group_leader/3`, `process_flag/3`, `suspend_process/2` and
    /// `resume_process/1`, a system task (`garbage_collect/2`'s kind: the drain only queues it), a literal sweep, links
    /// (local, port-less, remote) and unlinks, monitors and demonitors, a `'DOWN'`, a spawn
    /// reply, and exit signals (link, remote, direct: under `trap_exit` they become messages;
    /// without it the first one kills `p`, after the process requests ran).
    fn fetch_local_signals(p: &mut Process, trap_exit: bool) -> Vec<Signal> {
        let pid = |n: u64| Eterm::from_pid(990_200 + n);
        p.trap_exit = trap_exit;
        crate::stdio::install_group_leader(p.shared(), OwnedTerm::immediate(Eterm::from_pid(FETCH_LOCAL_LEADER)));
        p.aliases.extend([(17, false), (42, true)]);
        p.add_link(pid(9), None);
        p.add_link(pid(10), None);
        p.monitors.push(MonEntry::Out { ref_id: 70, target: pid(11), registered_name: None, tag: crate::atom!("DOWN"), priority: false });
        p.monitors.push(MonEntry::In { ref_id: 71, watcher: pid(12), priority: false });
        let mut frag = HeapFrag::new();
        let tuple = heap::make_tuple(&mut frag, &[Eterm::OK, Eterm::small(5)]);
        let inline = InlineMessage::from_term(tuple).unwrap();
        drop(frag);
        let mut signals = Vec::new();
        for i in 0..3 {
            signals.push(Signal::Msg(OwnedTerm::immediate(Eterm::small(i))));
        }
        signals.extend([
            Signal::InlineMsg(inline),
            Signal::MsgBatch { frag: HeapFrag::new(), terms: vec![Eterm::small(3), Eterm::small(4)] },
            Signal::ProcessRequest(crate::process_request::Request::group_leader(Eterm::from_pid(FETCH_LOCAL_NEW_LEADER))),
            Signal::ProcessRequest(crate::process_request::Request::process_flag(crate::atom!("save_calls"), Eterm::small(4))),
            Signal::ProcessRequest(crate::process_request::Request::suspend(pid(7))),
            Signal::ProcessRequest(crate::process_request::Request::suspend(pid(8))),
            Signal::ProcessRequest(crate::process_request::Request::release(pid(8))),
            Signal::SystemTask(crate::process_request::Request::noop()),
            Signal::LiteralSweep,
            Signal::RequestComplete,
            Signal::AliasMsg { alias: 17, msg: OwnedTerm::immediate(Eterm::small(6)) },
            Signal::PrioMsg { alias: 42, msg: OwnedTerm::immediate(Eterm::small(7)) },
            Signal::Foreign { alias: None, priority: false, msg: OwnedTerm::immediate(Eterm::small(8)) },
            Signal::Link { from: pid(1) },
            Signal::Unlink { from: pid(9) },
            Signal::Monitor { from: pid(2), ref_id: 72, priority: false },
            Signal::Demonitor { from: pid(12), ref_id: 71 },
            Signal::MonitorDown { ref_id: 70, reason: OwnedTerm::immediate(Eterm::NORMAL) },
            Signal::Exit { from: pid(10), reason: OwnedTerm::immediate(crate::atom!("boom")), kind: ExitKind::Link },
            Signal::Remote(Box::new(RemoteSignal::Link { from: OwnedTerm::immediate(pid(3)) })),
            Signal::Remote(Box::new(RemoteSignal::Unlink { from: OwnedTerm::immediate(pid(1)) })),
            Signal::Remote(Box::new(RemoteSignal::Exit {
                from: OwnedTerm::immediate(pid(4)),
                reason: OwnedTerm::immediate(crate::atom!("boom")),
                link: false,
            })),
            Signal::Remote(Box::new(RemoteSignal::SpawnReply {
                ref_id: 73,
                // (Of another node, as every spawn that is answered by a signal.)
                result: OwnedTerm::build(|f| crate::term::make_ext_pid(f, crate::atom::atom("other@nohost"), 5, 0, 1)),
                link: true,
                monitor: true,
                monitor_requested: true,
                monitor_tag: None,
                priority: false,
                tag: Some(OwnedTerm::immediate(crate::atom!("spawn_reply"))),
            })),
            Signal::Exit {
                from: pid(6),
                reason: OwnedTerm::immediate(crate::atom!("boom")),
                kind: ExitKind::Direct { kill_self_on_normal: false },
            },
        ]);
        signals
    }

    /// What handling a signal can change in a process.
    #[derive(Debug, PartialEq)]
    struct FetchLocalState {
        inbound: usize,
        mailbox: usize,
        group_leader: Option<u64>,
        save_calls: Option<usize>,
        suspended_by: Vec<u64>,
        system_tasks: usize,
        literal_sweep: bool,
        links: Vec<u64>,
        monitors: Vec<(u64, bool)>,
        late_downs: usize,
        pending_exit: bool,
    }

    fn fetch_local_state(p: &Process) -> FetchLocalState {
        let sh = p.shared();
        let leader = sh.group_leader.lock().unwrap().as_ref().map(|l| l.term.pid_id());
        let mut links: Vec<u64> = p.links.iter().map(|l| l.peer.pid_id()).collect();
        links.sort_unstable();
        let mut monitors: Vec<(u64, bool)> = p
            .monitors
            .iter()
            .map(|m| match *m {
                MonEntry::Out { ref_id, .. } => (ref_id, true),
                MonEntry::In { ref_id, .. } => (ref_id, false),
            })
            .collect();
        monitors.sort_unstable();
        FetchLocalState {
            inbound: sh.inbound.approx_len(),
            mailbox: p.mbox.len(),
            group_leader: leader,
            save_calls: p.call_history.as_ref().map(|h| h.size),
            suspended_by: p.suspended_by.iter().map(|o| o.pid_id()).collect(),
            system_tasks: p.system_tasks.len(),
            literal_sweep: p.pending_work & WORK_LITERAL_SWEEP != 0,
            links,
            monitors,
            late_downs: p.late_downs.len(),
            pending_exit: p.pending_exit.is_some(),
        }
    }

    /// Two answers of a builtin are the same: the same exception, or equal terms.
    fn same_answer(a: &crate::bif::BifResult, b: &crate::bif::BifResult) -> bool {
        match (a, b) {
            (Ok(x), Ok(y)) => crate::term::eq(*x, *y),
            (Err(x), Err(y)) => x.class == y.class && crate::term::eq(x.reason, y.reason),
            _ => false,
        }
    }

    /// The fetch-local differential of one builtin, on a fresh process holding a signal of every
    /// variant on its inbound queue (`fetch_local_signals`): the call leaves the process as it
    /// was (nothing fetched: the queue, mailbox, group leader, flags, suspensions, system tasks,
    /// links, monitors and pending exit unchanged), `fetch_signals` then changes it, and a second
    /// call answers the same. Each signal takes effect, but for those after one that kills the
    /// process (no `trap_exit`): the remote link and the spawn reply wait for its exit, the other
    /// exit signals are dropped.
    fn fetch_local_differential(idx: usize, args: &[Eterm], trap_exit: bool) -> Result<(), String> {
        fetch_local_differential_by(idx, args, trap_exit, same_answer)
    }

    /// Two answers of a builtin that returns a fresh reference (`erlang:alias/1`): both are local
    /// references and differ, or the same exception.
    fn same_fresh_ref(a: &crate::bif::BifResult, b: &crate::bif::BifResult) -> bool {
        match (a, b) {
            (Ok(x), Ok(y)) => x.is_local_ref() && y.is_local_ref() && !crate::term::eq(*x, *y),
            _ => same_answer(a, b),
        }
    }

    fn same_clock_int(a: &crate::bif::BifResult, b: &crate::bif::BifResult) -> bool {
        match (a, b) {
            (Ok(x), Ok(y)) => x.is_integer() && y.is_integer(),
            _ => same_answer(a, b),
        }
    }
    fn same_clock_tuple(a: &crate::bif::BifResult, b: &crate::bif::BifResult) -> bool {
        match (a, b) {
            (Ok(x), Ok(y)) => x.is_tuple() && y.is_tuple(),
            _ => same_answer(a, b),
        }
    }

    /// `fetch_local_differential` with the comparison of the two answers given.
    fn fetch_local_differential_by(
        idx: usize,
        args: &[Eterm],
        trap_exit: bool,
        same: fn(&crate::bif::BifResult, &crate::bif::BifResult) -> bool,
    ) -> Result<(), String> {
        let cell = local_message_test_cell();
        let p = unsafe { cell.proc_mut() };
        let signals = fetch_local_signals(p, trap_exit);
        let mut variants: Vec<&str> = signals.iter().map(signal_variant).collect();
        variants.sort_unstable();
        variants.dedup();
        let mut all = SIGNAL_VARIANTS.to_vec();
        all.sort_unstable();
        assert_eq!(variants, all, "a signal variant is not queued");
        for s in signals {
            p.shared().inbound.push(s);
        }
        let queued = fetch_local_state(p);
        assert!(queued.inbound > 0 && queued.mailbox == 0);
        let undrained = crate::bif::call(p, idx, args);
        let after_call = fetch_local_state(p);
        if after_call != queued {
            return Err(format!("the call changed the process: {queued:?} -> {after_call:?}"));
        }
        fetch_signals(p);
        let drained_state = fetch_local_state(p);
        // The remote link and the spawn reply come after the exit signal: a process it kills leaves
        // them queued, for its exit to answer (`noproc`; the spawned process's link and monitor).
        assert_eq!(drained_state.inbound, 2 * usize::from(!trap_exit));
        assert!(drained_state.mailbox > 0);
        assert_eq!(drained_state.group_leader, Some(990_102));
        assert_eq!(drained_state.save_calls, Some(4));
        assert_eq!(drained_state.suspended_by, vec![990_207]);
        assert_eq!(drained_state.system_tasks, 1);
        assert!(drained_state.literal_sweep);
        assert_ne!(drained_state.links, queued.links);
        assert_ne!(drained_state.monitors, queued.monitors);
        assert_eq!(drained_state.pending_exit, !trap_exit);
        let drained = crate::bif::call(p, idx, args);
        if !same(&undrained, &drained) {
            return Err(format!("answers differ: {undrained:?} before the drain, {drained:?} after"));
        }
        Ok(())
    }

    /// R-RT-FETCH-LOCAL at the runtime level (U-RT-FETCH-LOCAL, with the e2e differential
    /// `e2e_admitted_builtins_answer_the_same_after_an_early_drain`): every `ADMITTED` builtin,
    /// called through the BIF table while a signal of every `Signal` variant waits on the inbound
    /// queue (messages, process requests such as `group_leader/3`'s and `process_flag/3`'s, links,
    /// monitors, exits, remote signals), leaves the queue and the process as they were (it
    /// fetches nothing), and answers the same after `fetch_signals` handled them; once with
    /// `trap_exit` (exits become messages) and once without (the exit signal kills the process
    /// on the drain). The arms a process without a loaded module reaches (badarg for
    /// get_module_info / load_nif / halt); the loaded-module returns are the e2e test's.
    #[test]
    fn admitted_builtins_answer_the_same_before_and_after_a_drain() {
        use beamc_core::mach_verify::linear::table::ADMITTED;
        // by name, as an embedder without a program descriptor (load_nif is a family)
        crate::bif::link_all_bif_families();
        for row in ADMITTED.iter() {
            assert!(row.fetch_local, "{}:{}/{}", row.module, row.function, row.arity);
            let args: Vec<Eterm> = match (row.function, row.arity) {
                ("get_module_info", 1) => vec![crate::atom::atom("not_a_loaded_module")],
                ("get_module_info", 2) => vec![crate::atom::atom("not_a_loaded_module"), crate::atom::atom("module")],
                ("display", 1) => vec![Eterm::small(1)],
                ("halt", 2) => vec![crate::atom::atom("not_a_status"), Eterm::NIL],
                ("load_nif", 2) => vec![crate::atom::atom("not_a_path"), Eterm::small(0)],
                ("nif_error", 1) => vec![Eterm::small(7)],
                ("exit", 1) => vec![Eterm::small(7)],
                ("monotonic_time", 1) => vec![crate::atom::atom("not_a_unit")],
                ("whereis", 1) if row.module == "erlang" => vec![crate::atom::atom("not_a_name")],
                ("whereis", 1) => vec![crate::atom::atom("not_a_table")],
                ("safe_fixtable", 2) => vec![crate::atom::atom("not_a_table"), Eterm::TRUE],
                ("alias", 1) => vec![Eterm::NIL],
                ("system_time", 1) => vec![crate::atom::atom("not_a_unit")],
                ("remove", 2) => vec![Eterm::small(1), crate::atom::atom("not_a_map")],
                ("insert", 2) => vec![crate::atom::atom("not_a_table"), Eterm::small(1)],
                ("member", 2) => vec![crate::atom::atom("not_a_table"), Eterm::small(1)],
                ("put", 2) => vec![crate::atom::atom("fetch_local_key"), Eterm::small(4)],
                ("lookup", 2) => vec![crate::atom::atom("not_a_table"), Eterm::small(1)],
                ("lookup_element", 3) => vec![crate::atom::atom("not_a_table"), Eterm::small(1), Eterm::small(1)],
                ("get", 1) if row.module == "erlang" => vec![crate::atom::atom("not_a_key")],
                ("get", 1) => vec![crate::atom::atom("fetch_local_key")],
                ("get", 2) => vec![crate::atom::atom("fetch_local_no_key"), Eterm::small(5)],
                ("node" | "nodes", 0) => vec![],
                ("node", 1) => vec![Eterm::from_pid(990_001)],
                ("band" | "bor" | "bxor", 2) => vec![Eterm::small(6), Eterm::small(3)],
                ("error" | "throw" | "atom_to_list", 1) => vec![Eterm::small(7)],
                ("error", 2) => vec![Eterm::small(7), Eterm::NIL],
                ("error", 3) => vec![Eterm::small(7), Eterm::NIL, Eterm::NIL],
                ("=:=" | "=/=", 2) => vec![Eterm::small(7), Eterm::small(8)],
                ("++" | "reverse", 2) => vec![Eterm::NIL, Eterm::small(8)],
                ("keyfind", 3) => vec![Eterm::small(7), Eterm::small(1), Eterm::NIL],
                ("length", 1) => vec![Eterm::NIL],
                ("integer_to_list", 1) => vec![crate::atom::atom("not_an_integer")],
                ("--", 2) => vec![Eterm::NIL, Eterm::NIL],
                ("bsl" | "bsr" | "div" | "rem", 2) => vec![Eterm::small(12), Eterm::small(2)],
                ("merge", 2) => vec![crate::atom::atom("not_a_map"), Eterm::NIL],
                ("keys" | "from_list", 1) => vec![crate::atom::atom("not_a_map")],
                ("integer_to_list", 2) => vec![Eterm::small(255), Eterm::small(16)],
                ("keymember" | "keysearch", 3) => vec![Eterm::small(7), Eterm::small(1), Eterm::NIL],
                ("binary_to_list" | "list_to_binary" | "iolist_to_binary", 1) => vec![crate::atom::atom("no_bytes")],
                ("list_to_atom" | "is_atom" | "byte_size" | "float_to_list" | "-", 1) => vec![Eterm::small(7)],
                ("-", 2) => vec![Eterm::small(7), Eterm::small(8)],
                ("binary_to_integer", 2) => vec![crate::atom::atom("no_bytes"), Eterm::small(10)],
                ("first", 1) => vec![crate::atom::atom("not_a_table")],
                ("next" | "delete" | "delete_object", 2) => vec![crate::atom::atom("not_a_table"), Eterm::small(1)],
                ("new", 2) => vec![crate::atom::atom("fetch_local_table"), Eterm::NIL],
                ("make_ref", 0) => vec![],
                ("element", 2) => vec![Eterm::small(1), Eterm::OK],
                ("map_get", 2) => vec![Eterm::OK, Eterm::NIL],
                (">=" | "max" | "min", 2) => vec![Eterm::small(2), Eterm::small(3)],
                ("find" | "is_map_key" | "take", 2) => vec![Eterm::OK, Eterm::NIL],
                ("map_size" | "tuple_size", 1) => vec![Eterm::OK],
                ("put", 3) => vec![Eterm::OK, Eterm::small(1), Eterm::NIL],
                ("+" | "*", 2) => vec![Eterm::small(2), Eterm::small(3)],
                ("not", 1) => vec![Eterm::TRUE],
                ("split_binary", 2) => vec![Eterm::OK, Eterm::small(0)],
                ("abs", 1) => vec![Eterm::small(-3)],
                ("monotonic_time", 0) => vec![],
                ("info", 2) => vec![crate::atom::atom("not_a_table"), crate::atom::atom("size")],
                ("tl", 1) => vec![Eterm::NIL],
                ("bit_size", 1) => vec![Eterm::OK],
                ("setelement", 3) => vec![Eterm::small(1), Eterm::OK, Eterm::OK],
                ("is_key", 2) => vec![Eterm::OK, Eterm::NIL],
                ("update", 3) => vec![Eterm::OK, Eterm::small(1), Eterm::NIL],
                ("bnot", 1) => vec![Eterm::small(5)],
                ("and" | "or" | "xor", 2) => vec![Eterm::TRUE, Eterm::FALSE],
                ("float", 1) => vec![Eterm::small(3)],
                ("trunc" | "round" | "ceil" | "floor", 1) => vec![Eterm::small(3)],
                ("size", 1) => vec![Eterm::OK],
                ("==" | "/=" | "<" | "=<" | ">", 2) => vec![Eterm::small(1), Eterm::small(2)],
                ("is_binary" | "is_bitstring" | "is_boolean" | "is_float" | "is_function" | "is_integer"
                    | "is_list" | "is_map" | "is_number" | "is_pid" | "is_port" | "is_reference" | "is_tuple", 1) => vec![Eterm::OK],
                ("is_function", 2) => vec![Eterm::OK, Eterm::small(1)],
                ("is_record", 2) => vec![Eterm::OK, Eterm::OK],
                ("is_record", 3) => vec![Eterm::OK, Eterm::OK, Eterm::small(2)],
                ("is_integer", 3) => vec![Eterm::small(5), Eterm::small(1), Eterm::small(10)],
                ("+", 1) => vec![Eterm::small(3)],
                ("/", 2) => vec![Eterm::small(6), Eterm::small(2)],
                ("binary_part", 3) => vec![Eterm::OK, Eterm::small(1), Eterm::small(2)],
                ("insert_element", 3) => vec![Eterm::small(1), Eterm::OK, Eterm::TRUE],
                ("delete_element", 2) => vec![Eterm::small(1), Eterm::OK],
                ("last", 1) => vec![Eterm::OK],
                ("at", 2) => vec![Eterm::OK, Eterm::small(0)],
                ("part", 2) => vec![Eterm::OK, Eterm::NIL],
                ("part", 3) => vec![Eterm::OK, Eterm::small(1), Eterm::small(2)],
                ("cmp_term", 2) => vec![Eterm::small(1), Eterm::small(2)],
                ("sqrt" | "log" | "log2" | "log10" | "exp", 1) => vec![Eterm::small(4)],
                ("pow", 2) => vec![Eterm::small(2), Eterm::small(3)],
                ("binary_part", 2) => vec![Eterm::OK, Eterm::NIL],
                ("float_to_binary" | "binary_to_float" | "list_to_float", 1) => vec![Eterm::OK],
                ("float_to_binary" | "float_to_list", 2) => vec![Eterm::OK, Eterm::NIL],
                ("time_unit" | "perf_counter_unit", 0) => vec![],
                ("integer_to_binary", 1) => vec![Eterm::small(42)],
                ("integer_to_binary", 2) => vec![Eterm::small(255), Eterm::small(16)],
                ("atom_to_binary", 2) => vec![Eterm::OK, crate::atom::atom("utf8")],
                ("encode_unsigned", 1) => vec![Eterm::small(258)],
                ("encode_unsigned", 2) => vec![Eterm::small(258), crate::atom::atom("little")],
                ("decode_unsigned", 1) => vec![Eterm::OK],
                ("decode_unsigned", 2) => vec![Eterm::OK, crate::atom::atom("little")],
                ("referenced_byte_size", 1) => vec![Eterm::OK],
                ("bin_is_7bit", 1) => vec![Eterm::OK],
                ("binary_to_atom" | "binary_to_existing_atom", 2) => vec![Eterm::OK, crate::atom::atom("utf8")],
                ("list_to_existing_atom", 1) => vec![Eterm::NIL],
                ("system_time", 0) => vec![],
                ("timestamp", 0) => vec![],
                ("hd", 1) => vec![Eterm::NIL],
                ("self", 0) => vec![],
                _ => panic!("{}:{}/{} has no case here", row.module, row.function, row.arity),
            };
            let idx = crate::bif::lookup(crate::atom::atom(row.module), crate::atom::atom(row.function), row.arity)
                .unwrap_or_else(|| panic!("{}:{}/{} not in the BIF table", row.module, row.function, row.arity));
            for trap_exit in [true, false] {
                let same = if ["alias", "make_ref", "new"].contains(&row.function) {
                    same_fresh_ref
                } else if matches!((row.function, row.arity), ("monotonic_time", 0) | ("system_time", 0) | ("system_time", 1)) {
                    same_clock_int
                } else if (row.function, row.arity) == ("timestamp", 0) {
                    same_clock_tuple
                } else {
                    same_answer
                };
                if let Err(e) = fetch_local_differential_by(idx, &args, trap_exit, same) {
                    panic!("{}:{}/{} (trap_exit {trap_exit}): {e}", row.module, row.function, row.arity);
                }
            }
        }
    }

    /// The same for the calls an argument row admits (`ARG_ADMITTED`; Lean `F0ArgFetchLocal`, and
    /// `F0ArgKeepsExit`: a process that holds a fetched exit still holds it, one that does not, does not): every
    /// row, on the arguments its patterns name. These calls set a flag and answer its old value, so
    /// the two answers come from two processes in the same state, one called with the signals still
    /// queued and one after `fetch_signals`.
    #[test]
    fn argument_admitted_calls_answer_the_same_before_and_after_a_drain() {
        use beamc_core::mach_verify::linear::table::{ArgPat, ARG_ADMITTED};
        crate::bif::link_all_bif_families();
        let mut frag = HeapFrag::new();
        for (i, row) in ARG_ADMITTED.iter().enumerate() {
            let args: Vec<Eterm> = row.pats[..row.arity]
                .iter()
                .map(|pat| match pat {
                    ArgPat::Nil => Eterm::NIL,
                    ArgPat::Atom(name) => crate::atom::atom(name),
                    ArgPat::Pair("monitor_nodes") => {
                        let options = crate::map::from_pairs(&mut frag, &[(crate::atom::atom("nodedown_reason"), Eterm::TRUE)]);
                        heap::make_tuple(&mut frag, &[crate::atom::atom("monitor_nodes"), options])
                    }
                    pat => panic!("row {i} {}:{}: no term here for {pat:?}", row.module, row.function),
                })
                .collect();
            let idx = crate::bif::lookup(crate::atom::atom(row.module), crate::atom::atom(row.function), row.arity)
                .unwrap_or_else(|| panic!("{}:{}/{} not in the BIF table", row.module, row.function, row.arity));
            for trap_exit in [true, false] {
                let answer = |drain: bool| {
                    let cell = local_message_test_cell();
                    let p = unsafe { cell.proc_mut() };
                    for s in fetch_local_signals(p, trap_exit) {
                        p.shared().inbound.push(s);
                    }
                    if drain {
                        fetch_signals(p);
                        assert!(!p.mbox.is_empty());
                    }
                    let before = fetch_local_state(p);
                    assert_eq!(before.pending_exit, drain && !trap_exit);
                    let exit = |p: &Process| match &p.pending_exit {
                        crate::process::PendingExit::Some(reason) => Some(reason.term),
                        crate::process::PendingExit::None => None,
                    };
                    let held = exit(p);
                    assert_eq!(held, before.pending_exit.then(|| crate::atom!("boom")));
                    let answer = crate::bif::call(p, idx, &args);
                    assert_eq!(fetch_local_state(p), before, "row {i} (drained {drain}): the call changed the process");
                    assert_eq!(exit(p), held, "row {i}: another exit");
                    if args[0].is_tuple() || args[0] == crate::atom::atom("monitor_nodes") {
                        // the subscriptions are the node's, by pid: leave none to the next process
                        assert!(crate::bif::call(p, idx, &[args[0], Eterm::FALSE]).is_ok());
                    }
                    // atoms and small integers: they outlive the process
                    answer.expect("an admitted call returns")
                };
                let (undrained, drained) = (answer(false), answer(true));
                assert!(undrained.is_atom() || undrained.is_small());
                assert_eq!(undrained, drained, "row {i} {}:{} (trap_exit {trap_exit})", row.module, row.function);
            }
        }
    }

    /// The differential catches builtins that are not fetch-local: `group_leader/0` answers the
    /// leader a queued `group_leader/3` request installs (the answers differ), `process_info(self(),
    /// message_queue_len)` handles the queued signals itself (the call changes the process).
    #[test]
    fn fetch_local_differential_catches_non_fetch_local_builtins() {
        crate::bif::link_all_bif_families();
        let erlang = crate::atom::atom("erlang");
        let cases = [
            ("group_leader", vec![], "answers differ"),
            ("process_info", vec![Eterm::from_pid(990_001), crate::atom::atom("message_queue_len")], "the call changed the process"),
        ];
        for (function, args, caught) in cases {
            let idx = crate::bif::lookup(erlang, crate::atom::atom(function), args.len())
                .unwrap_or_else(|| panic!("erlang:{function}/{} not in the BIF table", args.len()));
            for trap_exit in [true, false] {
                let e = fetch_local_differential(idx, &args, trap_exit)
                    .expect_err(function);
                assert!(e.starts_with(caught), "{function}: {e}");
            }
        }
    }

    #[test]
    fn inline_local_message_releases_the_unread_binary_on_process_drop() {
        use crate::binary::RcBinary;
        use crate::term::OffHeapHeader;

        static DESTROY: OnceLock<unsafe fn(*mut OffHeapHeader)> = OnceLock::new();
        static RELEASES: AtomicUsize = AtomicUsize::new(0);

        unsafe fn count_destroy(blob: *mut OffHeapHeader) {
            unsafe { (DESTROY.get().unwrap())(blob) };
            RELEASES.fetch_add(1, Ordering::Relaxed);
        }

        let blob = RcBinary::from_static(&[7; 128]);
        unsafe {
            DESTROY.set(crate::abi_slot::unpack(&(*blob).hdr.destroy)).unwrap();
            (*blob).hdr.destroy = crate::abi_slot::pack(count_destroy as unsafe fn(*mut OffHeapHeader));
        }
        let mut source = HeapFrag::new();
        let binary = heap::make_refc_binary(&mut source, blob, 96);
        let msg = InlineMessage::from_term(binary).unwrap();
        let cell = local_message_test_cell();
        cell.sh.inbound.push(Signal::InlineMsg(msg));
        drop(source);
        assert_eq!(unsafe { RcBinary::refcount(blob) }, 1);
        drop(cell);
        assert_eq!(RELEASES.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn inline_local_message_does_not_change_fifo_priority_or_alias_order() {
        let mut source = HeapFrag::new();
        let binary = heap::make_binary(&mut source, &[11; 128]);
        let slice = heap::make_sub_binary(&mut source, binary, 8, 96);
        let with_sub_binary = heap::make_tuple(&mut source, &[Eterm::OK, slice]);
        assert!(InlineMessage::from_term(slice).is_none());
        assert!(InlineMessage::from_term(with_sub_binary).is_none());

        let first = heap::make_tuple(&mut source, &[Eterm::small(1)]);
        let last = heap::make_tuple(&mut source, &[binary, Eterm::small(4)]);
        let cell = local_message_test_cell();
        let p = unsafe { cell.proc_mut() };
        p.aliases.extend([(17, false), (42, true)]);
        for sig in [
            Signal::InlineMsg(InlineMessage::from_term(first).unwrap()),
            Signal::AliasMsg {
                alias: 17,
                msg: OwnedTerm::immediate(Eterm::small(2)),
            },
            Signal::Msg(OwnedTerm::copy_of(with_sub_binary)),
            Signal::PrioMsg {
                alias: 42,
                msg: OwnedTerm::immediate(Eterm::small(3)),
            },
            Signal::InlineMsg(InlineMessage::from_term(last).unwrap()),
        ] {
            p.shared().inbound.push(sig);
        }
        drop(source);
        fetch_signals(p);
        assert_eq!(p.mbox.peek(), Some(Eterm::small(3)));
        assert_eq!(recv_remove(p), Eterm::small(3));
        assert_eq!(p.mbox.peek().unwrap().tuple_elems(), &[Eterm::small(1)]);
        recv_remove(p);
        assert_eq!(p.mbox.peek(), Some(Eterm::small(2)));
        assert_eq!(recv_remove(p), Eterm::small(2));
        let sub_binary = p.mbox.peek().unwrap().tuple_elems()[1];
        assert_eq!(
            crate::binary::as_bytes(sub_binary),
            Some([11; 12].as_slice())
        );
        recv_remove(p);
        let [payload, tag] = p.mbox.peek().unwrap().tuple_elems() else {
            panic!("expected a two-element tuple");
        };
        assert_eq!(*tag, Eterm::small(4));
        assert_eq!(
            crate::binary::as_bytes(*payload),
            Some([11; 128].as_slice())
        );
        recv_remove(p);
        assert!(p.mbox.is_empty());
    }

    #[test]
    fn try_deliver_self_direct_respects_on_heap_and_inbound_ordering() {
        let cell = local_message_test_cell();
        let p = unsafe { cell.proc_mut() };
        assert_eq!(p.mbox.data(), crate::mailbox::MessageQueueData::OnHeap);

        // On-heap with empty inbound queue delivers directly onto `p`'s heap.
        assert!(try_deliver_self_direct(p, |alloc| {
            let r = heap::make_ref(alloc, 42, 0);
            heap::make_tuple(alloc, &[Eterm::OK, r])
        }));
        let m1 = p.mbox.peek().expect("direct message");
        assert!(m1.is_tuple());
        assert_eq!(m1.tuple_elems()[0], Eterm::OK);
        assert_eq!(m1.tuple_elems()[1].word(0), 42);
        let _ = p.mbox.remove();

        // Non-empty inbound queue must decline so FIFO signal ordering is preserved.
        p.shared()
            .inbound
            .push(Signal::Msg(OwnedTerm::immediate(Eterm::small(1))));
        assert!(!try_deliver_self_direct(p, |_| Eterm::small(2)));
        fetch_signals(p);
        assert_eq!(p.mbox.peek(), Some(Eterm::small(1)));
        let _ = p.mbox.remove();

        // Off-heap mailbox data must decline so GC does not miss unfragmented terms.
        p.mbox.set_data(crate::mailbox::MessageQueueData::OffHeap);
        assert!(!try_deliver_self_direct(p, |_| Eterm::small(3)));

        // Pending exit must decline so messages are not pushed onto an exiting process.
        p.mbox.set_data(crate::mailbox::MessageQueueData::OnHeap);
        p.pending_exit = crate::process::PendingExit::Some(OwnedTerm::immediate(Eterm::NORMAL));
        assert!(!try_deliver_self_direct(p, |_| Eterm::small(4)));
        p.pending_exit = crate::process::PendingExit::None;
    }

    #[test]
    fn demonitor_checked_distinguishes_live_and_closed_ports() {
        let proc = Process::new(
            990_002,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let cell = Arc::new(ProcCell {
            p: UnsafeCell::new(proc),
            sh: Shared {
                id: 990_002,
                state: AtomicU32::new(ST_RUNNING),
                inbound: Default::default(),
                prio_hint: AtomicUsize::new(0),
                killed: AtomicBool::new(false),
                timed_out: AtomicU64::new(0),
                wait_gen: AtomicU64::new(0),
                idle_heap_deadline: AtomicU64::new(0),
                priority: AtomicU8::new(2),
                home: AtomicUsize::new(0),
                alive: AtomicBool::new(true),
                system: AtomicBool::new(false),
                named: AtomicBool::new(false),
                literal_generation: AtomicU64::new(pterm::NO_BORROW),
                group_leader: Mutex::new(None),
                trace: Default::default(),
            },
        });
        let p = unsafe { cell.proc_mut() };
        let driver = heap::make_bytelist(p, b"tcp_inet");
        let name = heap::make_tuple(p, &[crate::atom!("spawn_driver"), driver]);
        let port = crate::port::open_port(p, name, Eterm::NIL).expect("open tcp_inet port");

        // Monitoring a live port and demonitoring before close returns RemovedLivePort.
        let mref1 = monitor(p, port);
        assert_eq!(
            demonitor_checked(p, mref1),
            DemonitorOutcome::RemovedLivePort
        );
        assert_eq!(demonitor_checked(p, mref1), DemonitorOutcome::NotFound);

        // If the port closes before demonitor, port::demonitor returns false -> Removed.
        let mref2 = monitor(p, port);
        crate::port::port_close(p, port).expect("close tcp_inet port");
        assert_eq!(demonitor_checked(p, mref2), DemonitorOutcome::Removed);
    }

    #[test]
    fn start_timer_10k_fire_and_cancel_leaves_timer_refs_empty() {
        let rt = start(Config {
            schedulers: 2,
            ..Config::default()
        });
        // A name nobody has: a timer to an ended process already reads as gone.
        let nobody = crate::atom!("start_timer_10k_nobody");
        let mut all_trefs = Vec::with_capacity(10_000);

        // 5,000 cancelled timers scheduled via send_after_with_id (exact path of start_timer).
        for _ in 0..5_000 {
            let tref = new_ref_id();
            all_trefs.push(tref);
            send_after_with_id(tref, 60_000, nobody, OwnedTerm::copy_of(Eterm::OK));
            assert!(cancel_timer(tref).is_some());
        }
        // 5,000 immediately firing timers (0 ms) scheduled via send_after_with_id.
        for _ in 0..5_000 {
            let tref = new_ref_id();
            all_trefs.push(tref);
            send_after_with_id(tref, 0, nobody, OwnedTerm::copy_of(Eterm::OK));
        }
        // Wait up to 2s for all 0 ms timers to fire and clear our 10,000 `timer_refs` entries.
        let start = Instant::now();
        let mut leaked = all_trefs.len();
        while start.elapsed() < Duration::from_secs(2) {
            {
                let refs = rt.root.timer_refs.lock().unwrap_or_else(|e| e.into_inner());
                leaked = all_trefs.iter().filter(|id| refs.contains_key(id)).count();
            }
            if leaked == 0 {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(
            leaked, 0,
            "10k start_timer fire+cancel must not leak any timer_refs entries (leaked={leaked})"
        );
    }

    #[test]
    fn wait_exit_channel_for_dead_pid_does_not_leak_exit_waiters() {
        let _ = start(Config {
            schedulers: 2,
            ..Config::default()
        });
        let dead_pid = Eterm::from_pid((u64::MAX >> 10) - 1);
        for _ in 0..100 {
            assert!(wait_exit_channel(dead_pid).is_none());
        }
        let leaked = EXIT_WAITERS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains_key(&dead_pid.pid_id());
        assert!(
            !leaked,
            "wait_exit_channel on dead pid must not leak EXIT_WAITERS"
        );
    }

    #[test]
    fn mixed_cpu_bound_and_io_wakeup_keeps_bounded_p99_latency() {
        use std::io::{Read, Write};
        use std::os::fd::AsRawFd;
        use std::os::unix::net::UnixStream;
        use std::sync::atomic::AtomicBool;
        use std::sync::Arc;

        let rt = start(Config {
            schedulers: 2,
            ..Config::default()
        });
        let stop = Arc::new(AtomicBool::new(false));
        // Leave at least one scheduler idle when `schedulers >= 2` so scheduler-side
        // non-blocking I/O polling is actively exercised alongside CPU-bound work.
        let n_cpu = rt.schedulers.len().saturating_sub(1).max(1);
        for _ in 0..n_cpu {
            let stop_flag = Arc::clone(&stop);
            spawn_rust(
                move |p| {
                    while !stop_flag.load(Ordering::Relaxed) {
                        p.bump_reds(64);
                    }
                },
                SpawnOpts::default(),
                None,
            );
        }

        let (mut tx, rx) = UnixStream::pair().unwrap();
        rx.set_nonblocking(true).unwrap();
        let rx = Arc::new(Mutex::new(rx));

        let done_tx = Arc::new(Mutex::new(Vec::<u64>::with_capacity(64)));
        let done_cb = Arc::clone(&done_tx);
        let sched_hits = Arc::new(AtomicUsize::new(0));
        let io_hits = Arc::new(AtomicUsize::new(0));
        let responder = spawn_rust(
            move |p| {
                while let Some(msg) = p.receive_any(Some(Duration::from_secs(5))) {
                    if msg == Eterm::OK {
                        break;
                    }
                    if let Some(sent_ns) = msg.as_small() {
                        let now = runtime().now_ns();
                        done_cb
                            .lock()
                            .unwrap()
                            .push(now.saturating_sub(sent_ns as u64));
                    }
                }
            },
            SpawnOpts::default(),
            None,
        );

        let samples = 40usize;
        for i in 0..samples {
            let rx_cb = Arc::clone(&rx);
            let sched_cb = Arc::clone(&sched_hits);
            let io_cb = Arc::clone(&io_hits);
            let sent_ns = rt.now_ns();
            let fd = rx.lock().unwrap().as_raw_fd();
            crate::io_poller::for_fd(fd)
                .unwrap()
                .watch(
                    fd,
                    crate::io_poller::Interest::Read,
                    Box::new(move || {
                        if let Some(name) = std::thread::current().name() {
                            if name.starts_with("beamrt-sched") {
                                sched_cb.fetch_add(1, Ordering::Relaxed);
                            } else if name.starts_with("beamrt-io") {
                                io_cb.fetch_add(1, Ordering::Relaxed);
                            }
                        }
                        let mut buf = [0u8; 8];
                        let _ = rx_cb.lock().unwrap().read(&mut buf);
                        let _ = send(None, responder, Eterm::small(sent_ns as i64), false);
                    }),
                )
                .unwrap();
            tx.write_all(b"1").unwrap();
            let expected = i + 1;
            let deadline = Instant::now() + Duration::from_secs(2);
            let mut spins = 0u32;
            while done_tx.lock().unwrap().len() < expected && Instant::now() < deadline {
                spins = spins.saturating_add(1);
                if spins < 256 {
                    std::thread::yield_now();
                } else {
                    std::thread::sleep(Duration::from_micros(100));
                }
            }
        }
        // Wait for all samples to arrive.
        let deadline = Instant::now() + Duration::from_secs(5);
        while done_tx.lock().unwrap().len() < samples && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(1));
        }

        stop.store(true, Ordering::Relaxed);
        let _ = send(None, responder, Eterm::OK, false);
        let fd = rx.lock().unwrap().as_raw_fd();
        crate::io_poller::for_fd(fd).unwrap().stop(fd);

        let mut lats = done_tx.lock().unwrap().clone();
        assert_eq!(
            lats.len(),
            samples,
            "mixed CPU-bound + I/O wakeup must lose zero wakeups"
        );
        // Every callback must execute on a runtime I/O or scheduler thread (not the test thread).
        // Scheduler-thread execution itself is deterministically pinned by
        // `io_poller::tests::poll_nonblocking_delivers_ready_fd_on_caller_thread`, while here
        // `beamrt-io` races on the same epoll fd so either runtime thread may legitimately win.
        let sched_n = sched_hits.load(Ordering::Relaxed);
        let io_n = io_hits.load(Ordering::Relaxed);
        assert_eq!(
            sched_n + io_n,
            samples,
            "all I/O wakeup callbacks must execute on beamrt-sched ({sched_n}) or beamrt-io ({io_n}) threads"
        );
        if crate::io_poller::is_integrated() {
            assert_eq!(
                io_n, 0,
                "integrated Go-netpoll mode must execute all I/O wakeups on scheduler threads, got {io_n} beamrt-io hits"
            );
        }
        lats.sort_unstable();
        // With 40 samples, ceil(40 * 0.99) - 1 == 39 (the max sample); 500 ms is a CI-safe
        // starvation guard against lost wakeups or scheduling stalls under host load.
        let p99_idx = ((lats.len() * 99).div_ceil(100))
            .saturating_sub(1)
            .min(lats.len() - 1);
        let p99_ns = lats[p99_idx];
        assert!(
            p99_ns < 500_000_000,
            "mixed CPU-bound + I/O wakeup p99 (max of {samples}) latency too high: {} us",
            p99_ns / 1000
        );
    }

    #[test]
    fn signal_msg_batch_preserves_fifo_order_mso_and_cleans_up_on_dead_proc() {
        // 1. OnHeap receiver: single attach_frag + exact FIFO order including >64B ProcBin (MSO).
        let guard = TestProcGuard::register(990_329);
        let pid = guard.pid();
        let big = vec![0x5Au8; 128];
        let mut frag = HeapFrag::new();
        let terms = vec![
            heap::make_binary(&mut frag, b"first"),
            heap::make_binary(&mut frag, &big),
            heap::make_binary(&mut frag, b"third"),
        ];
        deliver_owned_batch(pid, frag, terms);
        {
            let p = unsafe { guard.cell.proc_mut() };
            fetch_signals(p);
            let mut got = Vec::new();
            while let Some(m) = p.mbox.peek() {
                got.push(crate::binary::to_bytes(m));
                let _ = p.mbox.remove();
            }
            assert_eq!(got, vec![b"first".to_vec(), big.clone(), b"third".to_vec()]);
        }

        // 2. OffHeap receiver: copies each term into an independent OwnedTerm cleanly.
        {
            let p = unsafe { guard.cell.proc_mut() };
            p.mbox.set_data(crate::mailbox::MessageQueueData::OffHeap);
        }
        let mut frag2 = HeapFrag::new();
        let terms2 = vec![
            heap::make_binary(&mut frag2, b"off1"),
            heap::make_binary(&mut frag2, &big),
        ];
        deliver_owned_batch(pid, frag2, terms2);
        {
            let p = unsafe { guard.cell.proc_mut() };
            fetch_signals(p);
            let mut got = Vec::new();
            while let Some(m) = p.mbox.peek() {
                got.push(crate::binary::to_bytes(m));
                let _ = p.mbox.remove();
            }
            assert_eq!(got, vec![b"off1".to_vec(), big.clone()]);
        }

        // 3. Dead / exiting receiver: MsgBatch with MSO ProcBin is dropped cleanly with no leak.
        let dead = TestProcGuard::register(990_330);
        let dead_pid = dead.pid();
        {
            let p = unsafe { dead.cell.proc_mut() };
            p.pending_exit = crate::process::PendingExit::Some(OwnedTerm::immediate(Eterm::NORMAL));
        }
        let mut frag3 = HeapFrag::new();
        let proc_bin = heap::make_binary(&mut frag3, &big);
        let rc_ptr =
            crate::binary::root_rc_binary(proc_bin).expect("ProcBin > 64B must have RcBinary");
        // SAFETY: `frag3` holds a live reference to `rc_ptr`.
        assert_eq!(
            unsafe { crate::binary::RcBinary::refcount(rc_ptr) },
            1,
            "fresh ProcBin in batch must have refcount 1"
        );
        // Hold an extra ref so we can observe refcount drop from 2 -> 1 when dead proc discards batch.
        unsafe { crate::binary::RcBinary::inc(rc_ptr) };
        deliver_owned_batch(dead_pid, frag3, vec![proc_bin, Eterm::small(7)]);
        {
            let p = unsafe { dead.cell.proc_mut() };
            fetch_signals(p);
            let mut budget = EXIT_WORK_PER_SLICE;
            assert!(p.drain_copy_cleanup(&mut budget));
            assert!(p.mbox.peek().is_none());
        }
        assert_eq!(
            unsafe { crate::binary::RcBinary::refcount(rc_ptr) },
            1,
            "discarded MsgBatch must release its HeapFrag MSO ProcBin refcount"
        );
        unsafe { crate::binary::RcBinary::dec(rc_ptr) };
    }

    #[test]
    fn solo_yield_continue_guards_all_bailout_conditions() {
        let sched = Scheduler::new(0);
        let rt = runtime();
        let guard = TestProcGuard::register(990_331);
        let cell: &ProcCell = &guard.cell;
        let p = unsafe { cell.proc_mut() };

        // Baseline: empty queue, no urgent work, no controls, no busy-poll, no GC/signals/exit, no timer.
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 1. Local run queue non-empty.
        sched.len.store(1, Ordering::Relaxed);
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        sched.len.store(0, Ordering::Relaxed);
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 2. Global urgent work pending.
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, true, false));

        // 3. Controls pending.
        sched.controls_pending.store(true, Ordering::Relaxed);
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        sched.controls_pending.store(false, Ordering::Relaxed);
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 4. Integrated netpoller needs busy-poll.
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, true));

        // 5. GC wanted (heap_limit lowered below heap_top).
        let saved_limit = p.ctx.heap_limit();
        p.ctx.set_heap_limit(p.ctx.heap_top());
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        p.ctx.set_heap_limit(saved_limit);
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 6. Pending exit.
        p.pending_exit = crate::process::PendingExit::Some(OwnedTerm::immediate(Eterm::NORMAL));
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        p.pending_exit = crate::process::PendingExit::None;
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 7. Literal sweep requested.
        p.pending_work |= WORK_LITERAL_SWEEP;
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        p.pending_work &= !WORK_LITERAL_SWEEP;
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 8. Suspended.
        p.suspended_by.push(Eterm::from_pid(1));
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        p.suspended_by.clear();
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 9. System task queued.
        p.system_tasks.push(crate::process_request::Request::noop());
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        p.system_tasks.clear();
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 10. Inbound signal queued.
        cell.sh
            .inbound
            .push(Signal::Msg(OwnedTerm::immediate(Eterm::OK)));
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        fetch_signals(p);
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));

        // 11. Future timer allows continuation; due timer bails out.
        let now = rt.now_ms();
        sched
            .next_timer_deadline
            .store(now.saturating_add(60_000), Ordering::Relaxed);
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        sched.next_timer_deadline.store(now, Ordering::Relaxed);
        assert!(!sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
        sched
            .next_timer_deadline
            .store(NO_TIMER_DEADLINE, Ordering::Relaxed);
        assert!(sched.can_continue_solo_yield_inner(rt, cell, p, false, false));
    }
}

/// What others can see of the runtime's tables (`rt_calls`), by name: `me`'s own half is left out.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(me: u64) -> Vec<(&'static str, String)> {
    let Runtime {
        root, schedulers,
        // Set at the start; work in progress of other threads, which these tests do not have; the choice of
        // a scheduler and the backing off of idle ones.
        config: _, start: _, dirty_cpu: _, dirty_io: _, sleepers: _, spinners: _, oversub: _, urgent_total: _,
        rr: _, scopes,
    } = runtime();
    let (names, registry, timer_refs) = (&root.names, root.shards(), &root.timer_refs);
    let (next_pid, (spawned, live)) = (&root.next_pid, account::processes(root.account_lines()));
    let mut controlled = Vec::new();
    for scheduler in schedulers {
        let Scheduler {
            timers: _, // `timer_wheel_len`
            controls, controls_pending,
            // Who is to run is in the state of each process; the rest is about sleeping and waking.
            id: _, rq: _, len: _, urgent: _, sleeping: _, netpoller: _, spin_handoff: _, running: _,
            last_push_ns: _, spin_backoff_until_ns: _, spin_loop_entries: _, wake_sent_ns: _, wake_deferred: _,
            thread: _, next_timer_deadline: _, firing: _,
            // statistics/1 alone tells.
            context_switches: _, steals: _, wall_time: _,
        } = scheduler;
        controlled.push((controls.lock().unwrap().len(), controls_pending.load(Ordering::SeqCst)));
    }
    let mut processes = Vec::new();
    for shard in registry.iter() {
        for (id, cell) in shard.read().unwrap_or_else(|e| e.into_inner()).iter().filter(|(id, _)| **id != me) {
            // SAFETY: there is one scheduler and it runs the caller.
            let p = unsafe { cell.proc_mut() };
            processes.push(format!(
                "{id} {} {:?} {:?}",
                cell.sh.state.load(Ordering::SeqCst),
                crate::rt_calls::shared_half(&cell.sh),
                crate::rt_calls::own_half(p)
            ));
        }
    }
    processes.sort();
    let mut named: Vec<_> = names.lock().unwrap().iter().map(|(name, who)| (*name, who.0)).collect();
    named.sort();
    let mut timers: Vec<_> = timer_refs.lock().unwrap().iter().map(|(id, t)| (*id, t.deadline, t.dest.0)).collect();
    timers.sort();
    vec![
        ("processes", format!("{processes:?}")),
        ("spawned", format!("{spawned} {next_pid:?} {live}")),
        ("scheduler_controls", format!("{controlled:?}")),
        ("names", format!("{named:?}")),
        ("timers", format!("{timers:?}")),
        ("timer_wheel", timer_wheel_len().to_string()),
        ("exit_waiters", EXIT_WAITERS.lock().unwrap().len().to_string()),
        ("scopes", scopes.world()),
    ]
}

/// Whether `pid` is suspended in a `receive`.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn waits(pid: Eterm) -> bool {
    lookup(pid.pid_id()).is_some_and(|c| c.sh.state.load(Ordering::SeqCst) == ST_WAITING)
}

/// Changes the table `item` of [`world`] and no other.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn change_world(item: &str, other: Eterm) {
    let rt = runtime();
    match item {
        "processes" => push_signal(&lookup(other.pid_id()).unwrap(), Signal::RequestComplete, false),
        "spawned" => {
            account::process_new(0);
            account::process_ended(0);
        }
        "scheduler_controls" => rt.schedulers[0].controls_pending.store(true, Ordering::SeqCst),
        "names" => drop(rt.root.names.lock().unwrap().insert(u32::MAX, other)),
        "timers" => {
            let timer = TimerRef { deadline: 0, dest: other, scheduler: 0, node: NO_TIMER };
            rt.root.timer_refs.lock().unwrap().insert(u64::MAX, timer);
        }
        "timer_wheel" => drop(rt.schedulers[0].add_recv_timer(rt.now_ms() + 600_000, other.pid_id(), u64::MAX)),
        "scopes" => rt.scopes.change(),
        "exit_waiters" => drop(EXIT_WAITERS.lock().unwrap().insert(u64::MAX, std::sync::mpsc::channel().0)),
        _ => panic!("no table {item}"),
    }
}
