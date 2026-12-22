//! Scheduler barriers and wall-time counters.

use crate::bif::{BifResult, Exc};
use crate::heap::{self, OwnedTerm};
use crate::process::Process;
use crate::process_request::{self, Completion};
use crate::scheduler;
use crate::term::Eterm;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

#[derive(Default)]
pub(crate) struct WallTime {
    since: AtomicU64,
    active: AtomicU64,
    running_since: AtomicU64,
}

impl WallTime {
    pub(crate) fn set(&self, enabled: bool) {
        if enabled {
            if self.since.load(Ordering::Acquire) == 0 {
                self.active.store(0, Ordering::Relaxed);
                self.since
                    .store(scheduler::runtime().now_ns(), Ordering::Release);
            }
        } else {
            self.since.store(0, Ordering::Release);
            self.running_since.store(0, Ordering::Relaxed);
        }
    }

    pub(crate) fn begin(&self) {
        if self.since.load(Ordering::Relaxed) != 0 {
            self.running_since
                .store(scheduler::runtime().now_ns(), Ordering::Relaxed);
        }
    }

    pub(crate) fn end(&self) {
        let start = self.running_since.load(Ordering::Relaxed);
        if start != 0 {
            self.active.fetch_add(
                scheduler::runtime().now_ns().saturating_sub(start),
                Ordering::Relaxed,
            );
            self.running_since.store(0, Ordering::Relaxed);
        }
    }

    fn read(&self, now: u64) -> (u64, u64) {
        let since = self.since.load(Ordering::Relaxed);
        let active = self.active.load(Ordering::Relaxed);
        let running = self.running_since.load(Ordering::Relaxed);
        let total = now.saturating_sub(since);
        let running = if running == 0 {
            0
        } else {
            now.saturating_sub(running)
        };
        (active.saturating_add(running).min(total), total)
    }
}

pub(crate) static WALL_TIME: AtomicBool = AtomicBool::new(false);

struct Barrier {
    remaining: AtomicUsize,
    complete: Mutex<Option<Completion>>,
    result: Eterm,
}

pub(crate) struct Control {
    barrier: Arc<Barrier>,
    wall_time: Option<bool>,
}

impl Control {
    pub(crate) fn run(self, scheduler: &scheduler::Scheduler) {
        if let Some(enabled) = self.wall_time {
            scheduler.wall_time.set(enabled);
        }
        if self.barrier.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            if let Some(complete) = self
                .barrier
                .complete
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .take()
            {
                complete.finish(Ok(OwnedTerm::immediate(self.barrier.result)));
            }
        }
    }
}

fn barrier(complete: Completion, result: Eterm, wall_time: Option<bool>) {
    let runtime = scheduler::runtime();
    let barrier = Arc::new(Barrier {
        remaining: AtomicUsize::new(runtime.schedulers.len()),
        complete: Mutex::new(Some(complete)),
        result,
    });
    for scheduler in &runtime.schedulers {
        scheduler.submit_control(Control {
            barrier: Arc::clone(&barrier),
            wall_time,
        });
    }
}

use crate::bif::{BIF_SYSTEM_CHECK as CHECK_REQUEST, BIF_WALL_TIME as WALL_TIME_REQUEST};

pub(crate) fn system_check(process: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0] != crate::atom!("schedulers") {
        return Err(Exc::badarg());
    }
    process_request::wait_for(process, CHECK_REQUEST, |complete| {
        barrier(complete, Eterm::OK, None);
    })
}

pub(crate) fn set_wall_time(process: &mut Process, args: &[Eterm]) -> BifResult {
    let enabled = args[0] == Eterm::TRUE;
    process_request::wait_for(process, WALL_TIME_REQUEST, |complete| {
        let old = WALL_TIME.swap(enabled, Ordering::AcqRel);
        #[cfg(not(target_arch = "wasm32"))]
        for timer in scheduler::runtime()
            .dirty_cpu
            .wall_time
            .iter()
            .chain(&scheduler::runtime().dirty_io.wall_time)
        {
            timer.set(enabled);
        }
        barrier(complete, Eterm::from_bool(old), Some(enabled));
    })
}

pub(crate) fn statistics(process: &mut Process, all: bool) -> Eterm {
    if !WALL_TIME.load(Ordering::Acquire) {
        return Eterm::UNDEFINED;
    }
    let rt = scheduler::runtime();
    let now = rt.now_ns();
    let timers = rt
        .schedulers
        .iter()
        .map(|s| &s.wall_time);
    #[cfg(target_arch = "wasm32")]
    let _ = all;
    #[cfg(not(target_arch = "wasm32"))]
    let timers = timers.chain(&rt.dirty_cpu.wall_time)
        .chain(rt.dirty_io.wall_time.iter().take(if all {
            rt.dirty_io.wall_time.len()
        } else {
            0
        }));
    let mut entries = Vec::new();
    for (index, timer) in timers.enumerate() {
        let (active, total) = timer.read(now);
        let active = heap::make_int_i128(process, i128::from(active));
        let total = heap::make_int_i128(process, i128::from(total));
        entries.push(heap::make_tuple(
            process,
            &[Eterm::small(index as i64 + 1), active, total],
        ));
    }
    heap::make_list(process, &entries)
}
