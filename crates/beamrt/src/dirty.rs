//! FIFO queues for migrating processes to the dirty schedulers.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

const INITIAL_SPIN: Duration = Duration::from_micros(50);
const MAX_SPIN: Duration = Duration::from_micros(150);
/// Dirty jobs finishing within this duration remain eligible for a short handoff spin
/// before parking; truly long/descheduled jobs park immediately to spare CPU.
const SHORT_JOB_LIMIT: Duration = Duration::from_millis(2);

#[derive(Default)]
pub(crate) struct DirtyWorker {
    last_job: Option<(Instant, Duration)>,
}

pub(crate) struct DirtyQueue<T> {
    state: Mutex<QueueState<T>>,
    ready: Condvar,
    has_work: AtomicBool,
    spin_enabled: bool,
}

struct QueueState<T> {
    jobs: VecDeque<T>,
    spinning: bool,
    sleepers: usize,
    #[cfg(test)]
    spin_entries: usize,
    #[cfg(test)]
    park_entries: usize,
}

impl<T> DirtyQueue<T> {
    pub(crate) fn new(spin_enabled: bool) -> Self {
        Self {
            state: Mutex::new(QueueState {
                jobs: VecDeque::new(),
                spinning: false,
                sleepers: 0,
                #[cfg(test)]
                spin_entries: 0,
                #[cfg(test)]
                park_entries: 0,
            }),
            ready: Condvar::new(),
            has_work: AtomicBool::new(false),
            spin_enabled,
        }
    }

    pub(crate) fn push(&self, job: T) {
        let notify = {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            state.jobs.push_back(job);
            let first = state.jobs.len() == 1;
            if first {
                self.has_work.store(true, Ordering::Release);
            }
            // A spinner can take one job. A burst still wakes sleeping peers.
            state.sleepers != 0 && (!state.spinning || !first)
        };
        if notify {
            self.ready.notify_one();
        }
    }

    pub(crate) fn pop(&self, worker: &mut DirtyWorker) -> T {
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let mut next_budget = INITIAL_SPIN;
        // A recent short call (<= SHORT_JOB_LIMIT) can spin briefly (up to MAX_SPIN) to catch
        // the next short call without a futex roundtrip; workers returning from a long or
        // descheduled job skip spinning and park immediately to leave CPU to normal schedulers.
        if let Some((_, budget)) = worker.last_job.filter(|(started, _)| {
            state.jobs.is_empty() && !state.spinning && started.elapsed() <= SHORT_JOB_LIMIT
        }) {
            state.spinning = true;
            #[cfg(test)]
            {
                state.spin_entries += 1;
            }
            drop(state);
            let start = Instant::now();
            let mut iter = 0u32;
            while !self.has_work.load(Ordering::Acquire) {
                iter = iter.wrapping_add(1);
                if iter & 3 == 0 && start.elapsed() >= budget {
                    break;
                }
                for _ in 0..32 {
                    std::hint::spin_loop();
                }
            }
            let waited = start.elapsed();
            state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            // Clear the spinner and recheck under the same lock as push. A push that
            // skipped its wake is already visible here. A later push sees the sleeper.
            state.spinning = false;
            if !state.jobs.is_empty() {
                next_budget = waited.saturating_mul(2).clamp(INITIAL_SPIN, MAX_SPIN);
            }
        }

        if state.jobs.is_empty() {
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
        worker.last_job = self.spin_enabled.then(|| (Instant::now(), next_budget));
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
        assert!(!queue.state.lock().unwrap().spinning);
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
                tx.send(queue.pop(&mut worker)).unwrap();
            })
        };
        wait_until_parked(&queue);
        // Simulate a spinner that has reserved the slot but is not currently scheduled.
        queue.state.lock().unwrap().spinning = true;
        queue.push(1);
        queue.push(2);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 1);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 2);
        worker.join().unwrap();
    }

    #[test]
    fn dirty_queue_spins_after_sub_2ms_job_and_parks_after_long_job() {
        let queue = Arc::new(DirtyQueue::new(true));
        let (tx, rx) = mpsc::channel();
        let worker = {
            let queue = Arc::clone(&queue);
            thread::spawn(move || {
                let mut worker = DirtyWorker::default();
                let j1 = queue.pop(&mut worker);
                // Simulate a 150 us dirty CPU NIF (> old 100 us MAX_SPIN, < SHORT_JOB_LIMIT)
                // deterministically without OS sleep overshoot under heavy test load.
                if let Some((started, _)) = worker.last_job.as_mut() {
                    *started = Instant::now() - Duration::from_micros(150);
                }
                tx.send(j1).unwrap();
                let j2 = queue.pop(&mut worker);
                // Simulate a 4 ms long job (> SHORT_JOB_LIMIT) that must skip spinning and park.
                if let Some((started, _)) = worker.last_job.as_mut() {
                    *started = Instant::now() - Duration::from_millis(4);
                }
                tx.send(j2).unwrap();
                let j3 = queue.pop(&mut worker);
                tx.send(j3).unwrap();
            })
        };
        wait_until_parked(&queue);
        {
            let st = queue.state.lock().unwrap();
            assert_eq!(st.spin_entries, 0);
            assert_eq!(st.park_entries, 1);
        }
        queue.push(1);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 1);
        // Wait until the worker enters the post-short-job spin path before handing off job 2.
        let start = Instant::now();
        while queue.state.lock().unwrap().spin_entries < 1 {
            assert!(start.elapsed() < TIMEOUT, "worker did not spin after sub-2ms job");
            thread::yield_now();
        }
        queue.push(2);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 2);
        wait_until_parked(&queue);
        {
            let st = queue.state.lock().unwrap();
            assert_eq!(
                st.spin_entries, 1,
                "worker must skip spinning and park immediately after a >2ms job"
            );
            assert!(st.park_entries >= 2);
        }
        queue.push(3);
        assert_eq!(rx.recv_timeout(TIMEOUT).unwrap(), 3);
        worker.join().unwrap();
    }
}
