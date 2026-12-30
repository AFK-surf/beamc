//! Queues for migrating processes to the dirty schedulers.
//!
//! The fallback mutex queue is strictly FIFO; the hot lock-free single-slot handoff allows
//! bounded bypass (at most one concurrent job handed directly to the sole spinning worker)
//! in exchange for zero mutex traffic on steady-state short dirty NIF calls.

use crate::pad::CachePadded;
use std::cell::UnsafeCell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
#[cfg(test)]
use std::sync::atomic::AtomicUsize;
use std::sync::{Condvar, Mutex};
use crate::sys::clock::Instant;
use std::time::Duration;

const HANDOFF_IDLE: u8 = 0;
const HANDOFF_WAITING: u8 = 1;
const HANDOFF_CLAIMED: u8 = 2;
const HANDOFF_READY: u8 = 3;
/// The waiting worker gives its CPU away between looks: no job may be put in the slot, and no
/// other worker may start to wait. Only that worker sets it, and only that worker ends it.
const HANDOFF_YIELDING: u8 = 4;

struct HandoffSlot<T> {
    state: AtomicU8,
    slot: UnsafeCell<Option<T>>,
}

// SAFETY: `slot` is exclusively written by the producer that wins `HANDOFF_WAITING -> HANDOFF_CLAIMED`
// before publishing `HANDOFF_READY` (Release), and exclusively read by the single spinning worker that
// won `HANDOFF_IDLE -> HANDOFF_WAITING` after observing `HANDOFF_READY` (Acquire), before resetting to
// `HANDOFF_IDLE` (Release).
unsafe impl<T: Send> Sync for HandoffSlot<T> {}

impl<T> HandoffSlot<T> {
    fn new() -> Self {
        Self {
            state: AtomicU8::new(HANDOFF_IDLE),
            slot: UnsafeCell::new(None),
        }
    }
}

const INITIAL_SPIN: Duration = Duration::from_micros(60);
const MAX_SPIN: Duration = Duration::from_micros(250);
/// Hot `spin_loop()` portion of a dirty worker's handoff wait before switching to
/// cooperative `yield_now()` (`sched_yield`) so longer gaps (e.g. interleaved work
/// between dirty NIF calls) avoid futex sleep/wake without competing with normal schedulers.
const HOT_SPIN_LIMIT: Duration = Duration::from_micros(25);
/// Dirty jobs finishing within this duration remain eligible for a short handoff spin
/// before parking; truly long/descheduled jobs park immediately to spare CPU.
pub(crate) const SHORT_JOB_LIMIT: Duration = Duration::from_millis(2);
/// Single-step wall-clock jump above which the hot-spinning worker assumes real OS CFS
/// preemption / CPU oversubscription and immediately aborts spinning to park (80 us
/// tolerates normal Linux timer IRQ / softirq jitter while catching ms-scale preemption).
pub(crate) const SPIN_PREEMPT_THRESHOLD: Duration = Duration::from_micros(80);
/// Higher single-step wall-clock jump threshold during cooperative `yield_phase`: normal
/// `yield_now()` hops of ~10–300 us are expected under moderate load, while a >1 ms stall
/// indicates real CFS oversubscription and triggers backoff + `on_preempt()`.
pub(crate) const YIELD_CONTENTION_THRESHOLD: Duration = Duration::from_micros(1_000);
/// Cooldown after OS preemption during which a dirty worker skips spinning and parks directly.
pub(crate) const SPIN_BACKOFF_COOLDOWN: Duration = Duration::from_millis(5);

#[derive(Default)]
pub(crate) struct DirtyWorker {
    last_job: Option<(Instant, Duration)>,
    backoff_until: Option<Instant>,
}

#[inline]
fn should_spin_at(started: Instant, now: Instant, backoff_until: Option<Instant>) -> bool {
    backoff_until.is_none_or(|until| now >= until)
        && now.saturating_duration_since(started) <= SHORT_JOB_LIMIT
}

pub(crate) struct DirtyQueue<T> {
    state: Mutex<QueueState<T>>,
    ready: Condvar,
    /// Isolated on its own cache line so a spinning dirty worker polling `has_work`
    /// never bounces the mutex/queue cache line touched by normal schedulers.
    has_work: CachePadded<AtomicBool>,
    /// Lock-free single-slot direct handoff for the sole spinning dirty worker, avoiding
    /// mutex lock/unlock traffic on both producer and consumer during hot dirty NIF calls.
    /// A job put here is for that worker alone, so the slot takes one only while the worker spins
    /// without giving its CPU away; before it yields between looks it sets [`HANDOFF_YIELDING`].
    /// It yields with the slot still held only in `HANDOFF_CLAIMED`, once in 64 looks, while the
    /// producer that claimed the slot writes the job.
    handoff: CachePadded<HandoffSlot<T>>,
    spin_enabled: bool,
    #[cfg(test)]
    spin_entries: AtomicUsize,
}

struct QueueState<T> {
    jobs: VecDeque<T>,
    sleepers: usize,
    #[cfg(test)]
    park_entries: usize,
}

impl<T> DirtyQueue<T> {
    pub(crate) fn new(spin_enabled: bool) -> Self {
        Self {
            state: Mutex::new(QueueState {
                jobs: VecDeque::new(),
                sleepers: 0,
                #[cfg(test)]
                park_entries: 0,
            }),
            ready: Condvar::new(),
            has_work: CachePadded::new(AtomicBool::new(false)),
            handoff: CachePadded::new(HandoffSlot::new()),
            spin_enabled,
            #[cfg(test)]
            spin_entries: AtomicUsize::new(0),
        }
    }

    #[cfg(test)]
    fn spin_entries(&self) -> usize {
        self.spin_entries.load(Ordering::Relaxed)
    }

    pub(crate) fn push(&self, job: T) {
        if self
            .handoff
            .state
            .compare_exchange(
                HANDOFF_WAITING,
                HANDOFF_CLAIMED,
                Ordering::SeqCst,
                Ordering::SeqCst,
            )
            .is_ok()
        {
            // SAFETY: Winning `HANDOFF_WAITING -> HANDOFF_CLAIMED` grants exclusive write access
            // to `handoff.slot` until `HANDOFF_READY` is published with Release ordering.
            unsafe {
                *self.handoff.slot.get() = Some(job);
            }
            self.handoff.state.store(HANDOFF_READY, Ordering::Release);
            return;
        }
        let notify = {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            // The pool owns the queue across jobs from different scopes.
            if state.jobs.len() == state.jobs.capacity() {
                crate::account::allocations::shared(|| state.jobs.push_back(job));
            } else {
                state.jobs.push_back(job);
            }
            if state.jobs.len() == 1 {
                self.has_work.store(true, Ordering::SeqCst);
            }
            // The lock-free handoff above takes care of a hot spinner. A yielding one may be
            // off the CPU, so a fallback enqueue wakes a sleeping peer whenever one is parked.
            state.sleepers != 0
        };
        if notify {
            self.ready.notify_one();
        }
    }

    #[cfg(test)]
    pub(crate) fn pop(&self, worker: &mut DirtyWorker) -> T {
        self.pop_with_oversub(worker, false, || {})
    }

    /// Pops the next dirty job, skipping idle busy-waiting whenever `oversub_active` is true
    /// (host CPU oversubscription) and invoking `on_preempt` if a mid-spin OS preemption is
    /// observed so normal schedulers also back off runtime-wide.
    pub(crate) fn pop_with_oversub(
        &self,
        worker: &mut DirtyWorker,
        oversub_active: bool,
        on_preempt: impl FnOnce(),
    ) -> T {
        self.pop_with_oversub_clock(worker, oversub_active, on_preempt, Instant::now)
    }

    fn pop_with_oversub_clock(
        &self,
        worker: &mut DirtyWorker,
        oversub_active: bool,
        on_preempt: impl FnOnce(),
        mut now_fn: impl FnMut() -> Instant,
    ) -> T {
        let mut next_budget = INITIAL_SPIN;
        let mut job_start: Option<Instant> = None;
        let mut pop_start: Option<Instant> = None;
        let mut preempted_spin = false;
        let mut spin_hit_budget: Option<(Instant, Duration)> = None;

        // Fast lock-free handoff path: a worker returning from a recent short call
        // (`<= SHORT_JOB_LIMIT`) claims the sole `handoff` slot without touching `self.state`.
        if !oversub_active && !self.has_work.load(Ordering::Acquire) {
            if let Some((started, budget)) = worker.last_job {
                let start = now_fn();
                if should_spin_at(started, start, worker.backoff_until)
                    && self
                        .handoff
                        .state
                        .compare_exchange(
                            HANDOFF_IDLE,
                            HANDOFF_WAITING,
                            Ordering::SeqCst,
                            Ordering::Relaxed,
                        )
                        .is_ok()
                {
                    pop_start = Some(start);
                    #[cfg(test)]
                    self.spin_entries.fetch_add(1, Ordering::Relaxed);
                    let mut prev = start;
                    let mut iter = 0u32;
                    let mut preempted = false;
                    let mut yield_phase = false;
                    let mut handoff_hit = false;
                    let mut claimed_spins = 0u32;
                    loop {
                        let hs = self.handoff.state.load(Ordering::Acquire);
                        if hs == HANDOFF_READY {
                            handoff_hit = true;
                            break;
                        }
                        if hs == HANDOFF_CLAIMED {
                            // A producer just claimed our slot and is writing the job (~ns).
                            // Yield every 64 spins so an OS-preempted producer under oversub
                            // does not pin this worker for a full scheduling quantum.
                            claimed_spins = claimed_spins.wrapping_add(1);
                            if claimed_spins & 63 == 0 {
                                crate::sys::thread::yield_now();
                            } else {
                                std::hint::spin_loop();
                            }
                            continue;
                        }
                        if self.has_work.load(Ordering::SeqCst) {
                            break;
                        }
                        iter = iter.wrapping_add(1);
                        if yield_phase || iter & 3 == 0 {
                            let cur = now_fn();
                            let step_limit = if yield_phase {
                                YIELD_CONTENTION_THRESHOLD
                            } else {
                                SPIN_PREEMPT_THRESHOLD
                            };
                            if cur.saturating_duration_since(prev) > step_limit {
                                worker.backoff_until = Some(cur + SPIN_BACKOFF_COOLDOWN);
                                preempted = true;
                                break;
                            }
                            prev = cur;
                            let elapsed = cur.saturating_duration_since(start);
                            if elapsed >= budget {
                                break;
                            }
                            if !yield_phase && elapsed >= HOT_SPIN_LIMIT {
                                yield_phase = true;
                                // `yield_now()` may keep this worker off the CPU for a whole time
                                // slice, and a job in the slot would wait for it. From here a
                                // producer queues its job and wakes a parked peer; this worker
                                // still sees it through `has_work`. If a producer has claimed the
                                // slot already, the job is this worker's: look again.
                                let _ = self.handoff.state.compare_exchange(
                                    HANDOFF_WAITING,
                                    HANDOFF_YIELDING,
                                    Ordering::AcqRel,
                                    Ordering::Acquire,
                                );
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
                            for _ in 0..4 {
                                std::hint::spin_loop();
                            }
                        }
                    }
                    if self.handoff.state.load(Ordering::Acquire) == HANDOFF_YIELDING {
                        self.handoff.state.store(HANDOFF_IDLE, Ordering::Release);
                    } else if !handoff_hit
                        && self
                            .handoff
                            .state
                            .compare_exchange(
                                HANDOFF_WAITING,
                                HANDOFF_IDLE,
                                Ordering::AcqRel,
                                Ordering::Acquire,
                            )
                            .is_err()
                    {
                        // SAFETY / protocol invariant: only this single spinning worker may
                        // transition `HANDOFF_WAITING -> HANDOFF_IDLE`; therefore CAS failure
                        // proves a producer already won `HANDOFF_WAITING -> HANDOFF_CLAIMED`
                        // (or already published `HANDOFF_READY`) and will finish writing `slot`.
                        let mut wait_spins = 0u32;
                        while self.handoff.state.load(Ordering::Acquire) != HANDOFF_READY {
                            wait_spins = wait_spins.wrapping_add(1);
                            if wait_spins & 63 == 0 {
                                crate::sys::thread::yield_now();
                            } else {
                                std::hint::spin_loop();
                            }
                        }
                        handoff_hit = true;
                    }
                    let end = now_fn();
                    if !preempted
                        && yield_phase
                        && end.saturating_duration_since(prev) > YIELD_CONTENTION_THRESHOLD
                    {
                        worker.backoff_until = Some(end + SPIN_BACKOFF_COOLDOWN);
                        preempted = true;
                    }
                    if preempted {
                        preempted_spin = true;
                        on_preempt();
                    }
                    let waited = end.saturating_duration_since(start);
                    let adapted_budget = if preempted {
                        INITIAL_SPIN
                    } else if yield_phase {
                        // Cap yield-phase growth to at most `+INITIAL_SPIN` per hit while
                        // still decaying downward when `waited * 2 < budget`, preventing
                        // both single-stall spikes and monotonic ratcheting to `MAX_SPIN`.
                        waited
                            .saturating_mul(2)
                            .min(budget.saturating_add(INITIAL_SPIN))
                            .clamp(INITIAL_SPIN, MAX_SPIN)
                    } else {
                        waited.saturating_mul(2).clamp(INITIAL_SPIN, MAX_SPIN)
                    };
                    if handoff_hit {
                        // SAFETY: Observing `HANDOFF_READY` (Acquire) pairs with the producer's
                        // Release store and grants exclusive read access until `HANDOFF_IDLE`.
                        let job = unsafe { (*self.handoff.slot.get()).take() }
                            .expect("handoff job ready");
                        self.handoff.state.store(HANDOFF_IDLE, Ordering::Release);
                        if self.spin_enabled {
                            worker.last_job = Some((end, adapted_budget));
                        } else {
                            worker.last_job = None;
                        }
                        return job;
                    }
                    spin_hit_budget = Some((end, adapted_budget));
                }
            }
        }

        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if !state.jobs.is_empty() {
            if let Some((end, adapted_budget)) = spin_hit_budget {
                next_budget = adapted_budget;
                job_start = Some(end);
            }
        }

        let mut parked = false;
        if state.jobs.is_empty() {
            parked = true;
            state.sleepers += 1;
            #[cfg(test)]
            {
                state.park_entries += 1;
            }
            state = self
                .ready
                .wait_while(state, |state| state.jobs.is_empty())
                .unwrap_or_else(|e| e.into_inner());
            state.sleepers -= 1;
        }

        let job = state.jobs.pop_front().expect("dirty work available");
        if state.jobs.is_empty() {
            self.has_work.store(false, Ordering::Release);
        }
        drop(state);
        if self.spin_enabled {
            let now = job_start.unwrap_or_else(&mut now_fn);
            // If we parked after spinning because `budget` was slightly shorter than a steady
            // inter-arrival gap (e.g. interleaved work between dirty NIF calls), adapt
            // `next_budget` up to `MAX_SPIN` instead of resetting to `INITIAL_SPIN` and parking
            // on every call. `pop_start` is only set when spinning was actually entered (never
            // during cooldown or `oversub_active`).
            if parked && !preempted_spin {
                if let Some(start) = pop_start {
                    let gap = now.saturating_duration_since(start);
                    if gap <= MAX_SPIN {
                        next_budget = gap.saturating_mul(2).clamp(INITIAL_SPIN, MAX_SPIN);
                    }
                }
            }
            worker.last_job = Some((now, next_budget));
        } else {
            worker.last_job = None;
        }
        job
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{mpsc, Arc};
    use std::thread;

    const TIMEOUT: Duration = Duration::from_secs(5);

    fn wait_until_parked<T>(queue: &DirtyQueue<T>) {
        let start = Instant::now();
        while queue.state.lock().unwrap().sleepers == 0 {
            assert!(start.elapsed() < TIMEOUT, "worker did not park");
            thread::yield_now();
        }
    }

    #[test]
    fn dirty_queue_delivers_across_spin_and_park() {
        let queue = Arc::new(DirtyQueue::new(true));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            thread::spawn(move || {
                let mut worker = DirtyWorker::default();
                for _ in 0..1025 {
                    tx.send(queue.pop(&mut worker)).unwrap();
                }
            })
        };
        wait_until_parked(&queue);
        for job in 0..1024 {
            queue.push(job);
            assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), job);
        }
        wait_until_parked(&queue);
        assert_eq!(queue.handoff.state.load(Ordering::Acquire), HANDOFF_IDLE);
        queue.push(1024);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 1024);
        worker.join().unwrap();
    }

    #[test]
    fn dirty_queue_wakes_peer_for_backlog_with_spinner_reserved() {
        let queue = Arc::new(DirtyQueue::new(true));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            thread::spawn(move || {
                let mut worker = DirtyWorker::default();
                tx.send(queue.pop(&mut worker)).unwrap();
            })
        };
        wait_until_parked(&queue);
        // Simulate a spinner holding the lock-free handoff slot (`HANDOFF_WAITING`):
        // the first push fills the handoff slot, and the second push must still fall back
        // to the mutex queue and wake the parked peer for the backlog.
        queue.handoff.state.store(HANDOFF_WAITING, Ordering::Release);
        queue.push(1);
        queue.push(2);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 2);
        assert_eq!(queue.handoff.state.load(Ordering::Acquire), HANDOFF_READY);
        // Drain the simulated handoff slot and reset to IDLE.
        let handed = unsafe { (*queue.handoff.slot.get()).take() };
        queue.handoff.state.store(HANDOFF_IDLE, Ordering::Release);
        assert_eq!(handed, Some(1));
        worker.join().unwrap();
    }

    #[test]
    fn should_spin_at_respects_short_job_limit_and_preemption_cooldown() {
        let t0 = Instant::now();
        // Sub-2ms job (150 us) spins when no cooldown is active.
        assert!(should_spin_at(t0, t0 + Duration::from_micros(150), None));
        assert!(should_spin_at(t0, t0 + SHORT_JOB_LIMIT, None));
        // Over-2ms job skips spinning.
        assert!(!should_spin_at(
            t0,
            t0 + SHORT_JOB_LIMIT + Duration::from_micros(1),
            None
        ));
        // Active preemption cooldown suppresses spinning even for a fresh short job.
        let cooldown = Some(t0 + SPIN_BACKOFF_COOLDOWN);
        assert!(!should_spin_at(
            t0,
            t0 + Duration::from_micros(50),
            cooldown
        ));
        // Once cooldown expires, short jobs can spin again.
        let t1 = t0 + SPIN_BACKOFF_COOLDOWN;
        assert!(should_spin_at(t1, t1 + Duration::from_micros(50), cooldown));
    }

    #[test]
    fn dirty_queue_spins_after_sub_2ms_job_and_parks_after_long_job() {
        let queue = Arc::new(DirtyQueue::new(true));
        let (tx, rx) = mpsc::channel();
        let (gate_tx, gate_rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            thread::spawn(move || {
                let mut worker = DirtyWorker::default();
                let j1 = queue.pop(&mut worker);
                tx.send(j1).unwrap();
                // Wait for main thread before re-entering pop with a fresh short-job timestamp,
                // avoiding false >2ms expiry if this thread is delayed while main receives j1.
                gate_rx.recv_timeout(TIMEOUT).unwrap();
                if let Some((started, _)) = worker.last_job.as_mut() {
                    *started = Instant::now();
                }
                let j2 = queue.pop(&mut worker);
                // Simulate a long job (> SHORT_JOB_LIMIT) that must skip spinning and park.
                if let Some((started, _)) = worker.last_job.as_mut() {
                    *started = Instant::now()
                        .checked_sub(Duration::from_millis(10))
                        .unwrap_or(*started);
                }
                tx.send(j2).unwrap();
                let j3 = queue.pop(&mut worker);
                tx.send(j3).unwrap();
            })
        };
        wait_until_parked(&queue);
        {
            let st = queue.state.lock().unwrap();
            assert_eq!(queue.spin_entries(), 0);
            assert_eq!(st.park_entries, 1);
        }
        queue.push(1);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 1);
        gate_tx.send(()).unwrap();
        // Wait until the worker enters the post-short-job spin path before handing off job 2.
        let start = Instant::now();
        while queue.spin_entries() < 1 {
            assert!(start.elapsed() < TIMEOUT, "worker did not spin after sub-2ms job");
            thread::yield_now();
        }
        queue.push(2);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 2);
        wait_until_parked(&queue);
        {
            let st = queue.state.lock().unwrap();
            assert_eq!(
                queue.spin_entries(), 1,
                "worker must skip spinning and park immediately after a >2ms job"
            );
            assert!(st.park_entries >= 2);
        }
        queue.push(3);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 3);
        worker.join().unwrap();
    }

    #[test]
    fn oversub_active_skips_dirty_worker_spin_and_parks_directly() {
        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            thread::spawn(move || {
                let mut worker = DirtyWorker::default();
                let j1 = queue.pop_with_oversub(&mut worker, false, || {});
                tx.send(j1).unwrap();
                // Even immediately after a short job, `oversub_active = true` must bypass spin.
                let j2 = queue.pop_with_oversub(&mut worker, true, || {});
                tx.send(j2).unwrap();
            })
        };
        wait_until_parked(&queue);
        queue.push(1);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 1);
        wait_until_parked(&queue);
        {
            let st = queue.state.lock().unwrap();
            assert_eq!(
                queue.spin_entries(), 0,
                "oversub_active=true must skip dirty worker spinning"
            );
            assert_eq!(st.park_entries, 2);
        }
        queue.push(2);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 2);
        worker.join().unwrap();
    }

    #[test]
    fn dirty_preempt_invokes_on_preempt_and_sets_cooldown() {
        use std::sync::atomic::AtomicUsize;

        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let preempt_calls = Arc::new(AtomicUsize::new(0));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            let preempt_calls = Arc::clone(&preempt_calls);
            thread::spawn(move || {
                let t0 = Instant::now();
                let mut worker = DirtyWorker {
                    // Seed a fresh short job so the first pop enters the spin loop immediately.
                    last_job: Some((t0, INITIAL_SPIN)),
                    backoff_until: None,
                };
                // Deterministic synthetic clock:
                // 1st sample (`start`): t0 + 10 us (within SHORT_JOB_LIMIT)
                // 2nd sample (`cur` at iter == 4): jumps by SPIN_PREEMPT_THRESHOLD + 5 us -> preempt!
                // Subsequent samples stay inside SPIN_BACKOFF_COOLDOWN so the next pop skips spinning.
                let mut step = 0usize;
                let mut clock = move || {
                    step += 1;
                    match step {
                        1 => t0 + Duration::from_micros(10),
                        2 => t0 + Duration::from_micros(10) + SPIN_PREEMPT_THRESHOLD + Duration::from_micros(5),
                        _ => t0 + Duration::from_micros(50) + SPIN_PREEMPT_THRESHOLD,
                    }
                };
                let j1 = queue.pop_with_oversub_clock(
                    &mut worker,
                    false,
                    || {
                        preempt_calls.fetch_add(1, Ordering::Relaxed);
                    },
                    &mut clock,
                );
                tx.send(j1).unwrap();
                // Immediately after preemption, worker.backoff_until must suppress spinning
                // even when oversub_active is false.
                let j2 = queue.pop_with_oversub_clock(
                    &mut worker,
                    false,
                    || {
                        preempt_calls.fetch_add(1, Ordering::Relaxed);
                    },
                    &mut clock,
                );
                tx.send(j2).unwrap();
            })
        };
        wait_until_parked(&queue);
        assert_eq!(
            preempt_calls.load(Ordering::Relaxed),
            1,
            "mid-spin OS preemption must invoke on_preempt callback"
        );
        {
            let st = queue.state.lock().unwrap();
            assert_eq!(queue.spin_entries(), 1);
            assert_eq!(st.park_entries, 1);
        }
        queue.push(1);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 1);
        wait_until_parked(&queue);
        {
            let st = queue.state.lock().unwrap();
            assert_eq!(
                queue.spin_entries(), 1,
                "post-preemption cooldown must skip spinning on the next pop"
            );
            assert_eq!(st.park_entries, 2);
        }
        assert_eq!(preempt_calls.load(Ordering::Relaxed), 1);
        queue.push(2);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 2);
        worker.join().unwrap();
    }

    #[test]
    fn dirty_cooperative_yield_phase_does_not_trip_preempt() {
        use std::sync::atomic::AtomicUsize;

        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let preempt_calls = Arc::new(AtomicUsize::new(0));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            let preempt_calls = Arc::clone(&preempt_calls);
            thread::spawn(move || {
                let t0 = Instant::now();
                let mut worker = DirtyWorker {
                    last_job: Some((t0, MAX_SPIN)),
                    backoff_until: None,
                };
                // Synthetic clock:
                // 1 (`start`): t0 + 10 us
                // 2 (hot phase): t0 + 10 us + HOT_SPIN_LIMIT + 5 us -> enters yield_phase (delta < 80 us)
                // 3 (yield phase): jumps by SPIN_PREEMPT_THRESHOLD + 50 us -> voluntary yield must NOT trip on_preempt
                // 4 (yield phase): past MAX_SPIN -> cleanly exits to park
                let mut step = 0usize;
                let mut clock = move || {
                    step += 1;
                    match step {
                        1 => t0 + Duration::from_micros(10),
                        2 => t0 + Duration::from_micros(10) + HOT_SPIN_LIMIT + Duration::from_micros(5),
                        3 => {
                            t0 + Duration::from_micros(10)
                                + HOT_SPIN_LIMIT
                                + SPIN_PREEMPT_THRESHOLD
                                + Duration::from_micros(55)
                        }
                        _ => t0 + Duration::from_micros(10) + MAX_SPIN + Duration::from_micros(10),
                    }
                };
                let j1 = queue.pop_with_oversub_clock(
                    &mut worker,
                    false,
                    || {
                        preempt_calls.fetch_add(1, Ordering::Relaxed);
                    },
                    &mut clock,
                );
                tx.send(j1).unwrap();
                assert!(
                    worker.backoff_until.is_none(),
                    "voluntary yield_phase must not set backoff_until"
                );
            })
        };
        wait_until_parked(&queue);
        assert_eq!(
            preempt_calls.load(Ordering::Relaxed),
            0,
            "voluntary yield_phase must not trigger on_preempt"
        );
        queue.push(42);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 42);
        worker.join().unwrap();
    }

    #[test]
    fn dirty_yield_phase_heavy_contention_trips_preempt() {
        use std::sync::atomic::AtomicUsize;

        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let preempt_calls = Arc::new(AtomicUsize::new(0));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            let preempt_calls = Arc::clone(&preempt_calls);
            thread::spawn(move || {
                let t0 = Instant::now();
                let mut worker = DirtyWorker {
                    last_job: Some((t0, MAX_SPIN)),
                    backoff_until: None,
                };
                // Synthetic clock:
                // 1 (`start`): t0 + 10 us
                // 2 (hot phase): past HOT_SPIN_LIMIT -> enters yield_phase
                // 3 (yield phase): jumps by YIELD_CONTENTION_THRESHOLD + 50 us -> real contention!
                let mut step = 0usize;
                let mut clock = move || {
                    step += 1;
                    match step {
                        1 => t0 + Duration::from_micros(10),
                        2 => t0 + Duration::from_micros(10) + HOT_SPIN_LIMIT + Duration::from_micros(5),
                        _ => {
                            t0 + Duration::from_micros(10)
                                + HOT_SPIN_LIMIT
                                + YIELD_CONTENTION_THRESHOLD
                                + Duration::from_micros(55)
                        }
                    }
                };
                let j1 = queue.pop_with_oversub_clock(
                    &mut worker,
                    false,
                    || {
                        preempt_calls.fetch_add(1, Ordering::Relaxed);
                    },
                    &mut clock,
                );
                tx.send(j1).unwrap();
                assert!(
                    worker.backoff_until.is_some(),
                    "heavy contention (>YIELD_CONTENTION_THRESHOLD) in yield_phase must set backoff_until"
                );
            })
        };
        wait_until_parked(&queue);
        assert_eq!(
            preempt_calls.load(Ordering::Relaxed),
            1,
            "heavy contention in yield_phase must invoke on_preempt"
        );
        queue.push(99);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 99);
        worker.join().unwrap();
    }

    /// A worker in the yielding part of its spin may be off the CPU: a job pushed then must go to a
    /// parked peer. The spinning worker stands still in its clock until the peer has run the job.
    #[test]
    fn dirty_yield_phase_leaves_the_handoff_slot_to_peers() {
        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let (tx, rx) = mpsc::channel();
        let peer = {
            let queue = Arc::clone(&queue);
            thread::spawn(move || tx.send(queue.pop(&mut DirtyWorker::default())).unwrap())
        };
        wait_until_parked(&queue);
        let t0 = Instant::now();
        let mut worker = DirtyWorker { last_job: Some((t0, MAX_SPIN)), backoff_until: None };
        let start = t0 + Duration::from_micros(10);
        let mut step = 0usize;
        let q_ref = Arc::clone(&queue);
        let clock = move || {
            step += 1;
            match step {
                1 => start,
                2 => start + HOT_SPIN_LIMIT + Duration::from_micros(5),
                3 => {
                    assert_eq!(q_ref.handoff.state.load(Ordering::Acquire), HANDOFF_YIELDING);
                    q_ref.push(1);
                    assert_eq!(rx.recv_timeout(TIMEOUT), Ok(1), "the job waits for a yielding worker");
                    q_ref.push(2);
                    start + HOT_SPIN_LIMIT + Duration::from_micros(10)
                }
                _ => start + HOT_SPIN_LIMIT + Duration::from_micros(15),
            }
        };
        let job = queue.pop_with_oversub_clock(&mut worker, false, || {}, clock);
        assert_eq!(job, 2, "the yielding worker still finds queued work itself");
        assert_eq!(queue.spin_entries(), 1);
        assert_eq!(queue.handoff.state.load(Ordering::Acquire), HANDOFF_IDLE);
        peer.join().unwrap();
    }

    #[test]
    fn dirty_parked_short_gap_adapts_next_budget() {
        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            thread::spawn(move || {
                let t0 = Instant::now();
                let mut worker = DirtyWorker {
                    last_job: Some((t0, INITIAL_SPIN)),
                    backoff_until: None,
                };
                // Synthetic clock:
                // 1 (`start`): t0 + 10 us
                // 2 (spin loop): t0 + 10 us + INITIAL_SPIN + 5 us -> budget expires, parks
                // 3 (`end` after spin): same
                // 4 (`now` after wake from park): t0 + 10 us + 100 us (within MAX_SPIN) -> adapts next_budget to 200 us!
                let mut step = 0usize;
                let mut clock = move || {
                    step += 1;
                    match step {
                        1 => t0 + Duration::from_micros(10),
                        2 | 3 => t0 + Duration::from_micros(10) + INITIAL_SPIN + Duration::from_micros(5),
                        _ => t0 + Duration::from_micros(110),
                    }
                };
                let j1 = queue.pop_with_oversub_clock(&mut worker, false, || {}, &mut clock);
                let (_, adapted) = worker.last_job.expect("spin_enabled records last_job");
                assert_eq!(
                    adapted,
                    Duration::from_micros(200).clamp(INITIAL_SPIN, MAX_SPIN),
                    "parking on a short gap (<= MAX_SPIN) must adapt next_budget upward"
                );
                tx.send(j1).unwrap();
            })
        };
        wait_until_parked(&queue);
        queue.push(7);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 7);
        worker.join().unwrap();
    }

    #[test]
    fn dirty_yield_phase_near_threshold_does_not_trip_preempt() {
        use std::sync::atomic::AtomicUsize;

        // Test both ~900 us (< 1 ms) and the exact == YIELD_CONTENTION_THRESHOLD (1_000 us)
        // boundary: contention detection uses strict `>`, so neither must trip `on_preempt`.
        for jump in [Duration::from_micros(900), YIELD_CONTENTION_THRESHOLD] {
            let queue = Arc::new(DirtyQueue::<usize>::new(true));
            let preempt_calls = Arc::new(AtomicUsize::new(0));
            let (tx, rx) = mpsc::channel();
            let worker = {
                let queue = Arc::clone(&queue);
                let preempt_calls = Arc::clone(&preempt_calls);
                thread::spawn(move || {
                    let t0 = Instant::now();
                    let mut worker = DirtyWorker {
                        last_job: Some((t0, MAX_SPIN)),
                        backoff_until: None,
                    };
                    // Synthetic clock:
                    // 1 (`start`): t0 + 10 us
                    // 2 (hot phase): enters yield_phase (+30 us)
                    // 3 (yield phase): jumps by `jump` (<= YIELD_CONTENTION_THRESHOLD = 1_000 us)
                    //    must NOT trip on_preempt; elapsed exceeds MAX_SPIN so it exits to park.
                    let mut step = 0usize;
                    let mut clock = move || {
                        step += 1;
                        match step {
                            1 => t0 + Duration::from_micros(10),
                            2 => {
                                t0 + Duration::from_micros(10)
                                    + HOT_SPIN_LIMIT
                                    + Duration::from_micros(5)
                            }
                            _ => {
                                t0 + Duration::from_micros(10)
                                    + HOT_SPIN_LIMIT
                                    + Duration::from_micros(5)
                                    + jump
                            }
                        }
                    };
                    let j1 = queue.pop_with_oversub_clock(
                        &mut worker,
                        false,
                        || {
                            preempt_calls.fetch_add(1, Ordering::Relaxed);
                        },
                        &mut clock,
                    );
                    tx.send(j1).unwrap();
                    assert!(
                        worker.backoff_until.is_none(),
                        "yield_phase jump {:?} (<= 1 ms threshold) must not set backoff_until",
                        jump
                    );
                })
            };
            wait_until_parked(&queue);
            assert_eq!(
                preempt_calls.load(Ordering::Relaxed),
                0,
                "yield_phase jump {:?} (<= 1 ms threshold) must not invoke on_preempt",
                jump
            );
            queue.push(11);
            assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 11);
            worker.join().unwrap();
        }
    }

    #[test]
    fn dirty_yield_phase_hit_exit_heavy_contention_trips_preempt() {
        use std::sync::atomic::AtomicUsize;

        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let preempt_calls = Arc::new(AtomicUsize::new(0));
        let t0 = Instant::now();
        let mut worker = DirtyWorker {
            last_job: Some((t0, MAX_SPIN)),
            backoff_until: None,
        };
        // Synthetic clock pushes work as soon as we enter yield_phase (step 2), then
        // `end` (step 3) jumps > YIELD_CONTENTION_THRESHOLD past `prev` so the loop
        // exits via the hit path rather than the in-loop timeout check.
        let mut step = 0usize;
        let q_ref = Arc::clone(&queue);
        let mut clock = move || {
            step += 1;
            match step {
                1 => t0 + Duration::from_micros(10),
                2 => {
                    q_ref.push(55);
                    t0 + Duration::from_micros(10) + HOT_SPIN_LIMIT + Duration::from_micros(5)
                }
                _ => {
                    t0 + Duration::from_micros(10)
                        + HOT_SPIN_LIMIT
                        + Duration::from_micros(5)
                        + YIELD_CONTENTION_THRESHOLD
                        + Duration::from_micros(50)
                }
            }
        };
        let j1 = queue.pop_with_oversub_clock(
            &mut worker,
            false,
            || {
                preempt_calls.fetch_add(1, Ordering::Relaxed);
            },
            &mut clock,
        );
        assert_eq!(j1, 55);
        assert_eq!(
            preempt_calls.load(Ordering::Relaxed),
            1,
            "hit exit after >1 ms yield_phase stall must still invoke on_preempt"
        );
        assert!(
            worker.backoff_until.is_some(),
            "hit exit after >1 ms yield_phase stall must latch backoff_until"
        );
        let (_, next_budget) = worker.last_job.expect("spin_enabled records last_job");
        assert_eq!(
            next_budget, INITIAL_SPIN,
            "preempted hit exit must reset next_budget to INITIAL_SPIN"
        );
    }

    #[test]
    fn dirty_yield_phase_hit_decays_budget_without_ratchet() {
        let queue = Arc::new(DirtyQueue::<usize>::new(true));
        let t0 = Instant::now();
        let mut worker = DirtyWorker {
            last_job: Some((t0, MAX_SPIN)),
            backoff_until: None,
        };
        // Start with budget = MAX_SPIN (250 us), enter yield_phase at +30 us, hit at +70 us.
        // Expected next_budget = (70 * 2) = 140 us (< MAX_SPIN), proving downward decay.
        let mut step = 0usize;
        let q_ref = Arc::clone(&queue);
        let mut clock = move || {
            step += 1;
            match step {
                1 => t0 + Duration::from_micros(10),
                2 => {
                    q_ref.push(88);
                    t0 + Duration::from_micros(10) + HOT_SPIN_LIMIT + Duration::from_micros(5)
                }
                _ => t0 + Duration::from_micros(10) + Duration::from_micros(70),
            }
        };
        let j1 = queue.pop_with_oversub_clock(&mut worker, false, || {}, &mut clock);
        assert_eq!(j1, 88);
        let (_, next_budget) = worker.last_job.expect("spin_enabled records last_job");
        assert_eq!(
            next_budget,
            Duration::from_micros(140),
            "yield_phase hit must decay next_budget downward when waited*2 < budget"
        );

        // Cap branch: start with budget = INITIAL_SPIN (60 us), enter yield_phase at +30 us,
        // hit at waited = 200 us (waited*2 = 400 us > MAX_SPIN = 250 us).
        // Expected next_budget = min(400, 60 + 60) = 120 us (not MAX_SPIN).
        let queue2 = Arc::new(DirtyQueue::<usize>::new(true));
        let mut worker2 = DirtyWorker {
            last_job: Some((t0, INITIAL_SPIN)),
            backoff_until: None,
        };
        let mut step2 = 0usize;
        let q2_ref = Arc::clone(&queue2);
        let mut clock2 = move || {
            step2 += 1;
            match step2 {
                1 => t0 + Duration::from_micros(10),
                2 => {
                    q2_ref.push(89);
                    t0 + Duration::from_micros(10) + HOT_SPIN_LIMIT + Duration::from_micros(5)
                }
                _ => t0 + Duration::from_micros(10) + Duration::from_micros(200),
            }
        };
        let j2 = queue2.pop_with_oversub_clock(&mut worker2, false, || {}, &mut clock2);
        assert_eq!(j2, 89);
        let (_, capped_budget) = worker2.last_job.expect("spin_enabled records last_job");
        assert_eq!(
            capped_budget,
            INITIAL_SPIN + INITIAL_SPIN,
            "yield_phase hit must cap single-step growth to budget + INITIAL_SPIN (120 us)"
        );
    }

    #[test]
    fn dirty_parked_gap_adaptation_negative_boundaries() {
        // Case A: clean budget exhaustion (no preemption) followed by gap > MAX_SPIN
        // must fall back to INITIAL_SPIN via the `gap <= MAX_SPIN` guard.
        {
            let queue = Arc::new(DirtyQueue::<usize>::new(true));
            let (tx, rx) = mpsc::channel();
            let worker = {
                let queue = Arc::clone(&queue);
                thread::spawn(move || {
                    let t0 = Instant::now();
                    let mut worker = DirtyWorker {
                        last_job: Some((t0, MAX_SPIN)),
                        backoff_until: None,
                    };
                    // 1 (`start`): t0 + 10 us
                    // 2 (hot phase): +30 us (<= 80 us) -> enters yield_phase cleanly
                    // 3 (yield phase): +225 us (<= 1_000 us), elapsed = 255 us >= MAX_SPIN -> parks cleanly
                    // 4 (`end` after spin): same as step 3
                    // 5 (`now` after wake from park): elapsed = 350 us (> MAX_SPIN = 250 us)
                    let mut step = 0usize;
                    let mut clock = move || {
                        step += 1;
                        match step {
                            1 => t0 + Duration::from_micros(10),
                            2 => {
                                t0 + Duration::from_micros(10)
                                    + HOT_SPIN_LIMIT
                                    + Duration::from_micros(5)
                            }
                            3 | 4 => {
                                t0 + Duration::from_micros(10) + MAX_SPIN + Duration::from_micros(5)
                            }
                            _ => {
                                t0 + Duration::from_micros(10)
                                    + MAX_SPIN
                                    + Duration::from_micros(100)
                            }
                        }
                    };
                    let j = queue.pop_with_oversub_clock(&mut worker, false, || {}, &mut clock);
                    assert!(
                        worker.backoff_until.is_none(),
                        "Case A must exhaust budget cleanly without tripping spin preemption"
                    );
                    let (_, next_budget) = worker.last_job.unwrap();
                    assert_eq!(
                        next_budget, INITIAL_SPIN,
                        "gap > MAX_SPIN must fall back to INITIAL_SPIN"
                    );
                    tx.send(j).unwrap();
                })
            };
            wait_until_parked(&queue);
            queue.push(1);
            assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 1);
            worker.join().unwrap();
        }

        // Case B: preempted_spin must NOT adapt next_budget upward even if wake gap <= MAX_SPIN.
        {
            let queue = Arc::new(DirtyQueue::<usize>::new(true));
            let (tx, rx) = mpsc::channel();
            let worker = {
                let queue = Arc::clone(&queue);
                thread::spawn(move || {
                    let t0 = Instant::now();
                    let mut worker = DirtyWorker {
                        last_job: Some((t0, MAX_SPIN)),
                        backoff_until: None,
                    };
                    let mut step = 0usize;
                    let mut clock = move || {
                        step += 1;
                        match step {
                            1 => t0 + Duration::from_micros(10),
                            // Hot-phase preemption jump (> 80 us, still < MAX_SPIN = 250 us).
                            2 | 3 => t0 + Duration::from_micros(10) + SPIN_PREEMPT_THRESHOLD + Duration::from_micros(20),
                            _ => t0 + Duration::from_micros(10) + Duration::from_micros(150),
                        }
                    };
                    let j = queue.pop_with_oversub_clock(&mut worker, false, || {}, &mut clock);
                    let (_, next_budget) = worker.last_job.unwrap();
                    assert_eq!(
                        next_budget, INITIAL_SPIN,
                        "preempted_spin must not adapt next_budget upward"
                    );
                    tx.send(j).unwrap();
                })
            };
            wait_until_parked(&queue);
            queue.push(2);
            assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 2);
            worker.join().unwrap();
        }

        // Case C: inside backoff_until cooldown -> skips spin and parks directly; even a
        // short wake gap (<= MAX_SPIN) must NOT adapt next_budget upward.
        {
            let queue = Arc::new(DirtyQueue::<usize>::new(true));
            let (tx, rx) = mpsc::channel();
            let worker = {
                let queue = Arc::clone(&queue);
                thread::spawn(move || {
                    let t0 = Instant::now();
                    let mut worker = DirtyWorker {
                        last_job: Some((t0, INITIAL_SPIN)),
                        backoff_until: Some(t0 + SPIN_BACKOFF_COOLDOWN),
                    };
                    let mut step = 0usize;
                    let mut clock = move || {
                        step += 1;
                        match step {
                            1 => t0 + Duration::from_micros(10),
                            _ => t0 + Duration::from_micros(110),
                        }
                    };
                    let j = queue.pop_with_oversub_clock(&mut worker, false, || {}, &mut clock);
                    let (_, next_budget) = worker.last_job.unwrap();
                    assert_eq!(
                        next_budget, INITIAL_SPIN,
                        "cooldown park must not adapt next_budget upward on a short gap"
                    );
                    tx.send(j).unwrap();
                })
            };
            wait_until_parked(&queue);
            assert_eq!(
                queue.spin_entries(),
                0,
                "cooldown worker must park directly without entering spin"
            );
            queue.push(3);
            assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 3);
            worker.join().unwrap();
        }
    }

    #[test]
    fn dirty_lockfree_handoff_stress_multi_producer_multi_worker() {
        const PRODUCERS: usize = 4;
        const PER_PRODUCER: usize = 2_000;
        const WORKERS: usize = 2;
        const TOTAL: usize = PRODUCERS * PER_PRODUCER;

        let queue = Arc::new(DirtyQueue::<Option<usize>>::new(true));
        let seen = Arc::new(
            (0..TOTAL)
                .map(|_| AtomicUsize::new(0))
                .collect::<Vec<_>>(),
        );
        let received = Arc::new(AtomicUsize::new(0));

        let mut workers = Vec::with_capacity(WORKERS);
        for _ in 0..WORKERS {
            let queue = Arc::clone(&queue);
            let seen = Arc::clone(&seen);
            let received = Arc::clone(&received);
            workers.push(thread::spawn(move || {
                let mut worker = DirtyWorker::default();
                while let Some(id) = queue.pop(&mut worker) {
                    assert_eq!(
                        seen[id].fetch_add(1, Ordering::Relaxed),
                        0,
                        "duplicate delivery for job {id}"
                    );
                    received.fetch_add(1, Ordering::Release);
                }
            }));
        }

        let mut producers = Vec::with_capacity(PRODUCERS);
        for p in 0..PRODUCERS {
            let queue = Arc::clone(&queue);
            producers.push(thread::spawn(move || {
                let base = p * PER_PRODUCER;
                for i in 0..PER_PRODUCER {
                    queue.push(Some(base + i));
                    if i & 63 == 0 {
                        thread::yield_now();
                    }
                }
            }));
        }

        for p in producers {
            p.join().unwrap();
        }
        let start = Instant::now();
        while received.load(Ordering::Acquire) < TOTAL {
            assert!(
                start.elapsed() < TIMEOUT,
                "lost wakeup: received {}/{}",
                received.load(Ordering::Acquire),
                TOTAL
            );
            thread::yield_now();
        }
        for _ in 0..WORKERS {
            queue.push(None);
        }
        for w in workers {
            w.join().unwrap();
        }
        assert_eq!(received.load(Ordering::Acquire), TOTAL);
        assert!(seen.iter().all(|c| c.load(Ordering::Relaxed) == 1));
    }
}
