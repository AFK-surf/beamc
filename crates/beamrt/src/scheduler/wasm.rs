use super::*;
use beamc_wasm_abi::StepResult;

pub(crate) fn spawn_boot(boot: crate::exports::Boot) -> Eterm {
    let opts = SpawnOpts {
        stack_reserve: crate::exports::INIT_STACK_RESERVE,
        ..SpawnOpts::default()
    };
    let (process, _) = make_process(Entry::Boot(Some(Box::new(boot))), &opts, None);
    let pid = process.pid();
    enqueue(process);
    pid
}

/// Runs the shared Wasm scheduler until its reduction budget is spent, then
/// reports what source can make the runtime runnable again.
pub(crate) fn step(now_ms: u64, mut budget: u64) -> StepResult {
    let runtime = runtime();
    let now_ms = now_ms.min(NO_TIMER_DEADLINE - 1);
    runtime.step_time_ms.fetch_max(now_ms, Ordering::Relaxed);
    let sched = &runtime.schedulers[0];
    struct SchedulerScope(usize);
    impl Drop for SchedulerScope {
        fn drop(&mut self) {
            SCHED_ID.set(self.0);
        }
    }
    let _scope = SchedulerScope(SCHED_ID.replace(sched.id));
    let slice_limit = if crate::wasm::stress_reds() {
        1
    } else {
        abi::CONTEXT_REDS
    };
    // The first timer of a step fires whatever the budget, so a step always makes progress.
    let mut timers_fired = false;
    loop {
        if let Some(code) = crate::wasm::exit_status() {
            return StepResult::exited(code);
        }
        crate::ets::pterm::reap(); // (as `run_loop` does)
        if runtime.user_processes.load(Ordering::Relaxed) == 0 {
            // The program ended normally: what its processes queued at busy host ports, and
            // the closes queued behind it, are sent first (each step sends at least one), as a
            // port keeps the commands it scheduled. A `halt` (above) drops them.
            #[cfg(not(target_os = "wasi"))]
            if crate::port::host_ports_pending() {
                return StepResult::more_work();
            }
            return StepResult::exited(0);
        }
        sched.run_controls();
        #[cfg(not(target_os = "wasi"))]
        crate::io_poller::run(runtime.now_ms());
        // Fired timers are work of this step, charged at `TIMER_FIRE_REDS` each. With
        // processes runnable they get at most half of what is left, so both go forward in
        // every step: OTP bumps one batch of timers per scheduled process slice.
        let share = timer_share(budget, sched.len.load(Ordering::Relaxed) != 0);
        let fired = sched.run_timers(runtime, timer_limit(share, timers_fired));
        timers_fired |= fired != 0;
        budget -= (fired as u64 * TIMER_FIRE_REDS).min(share);
        if budget == 0 && (sched.len.load(Ordering::Relaxed) != 0 || sched.timers_due(runtime)) {
            return StepResult::more_work();
        }
        let Some(pr) = sched.pop() else {
            // Due timers left: fire more if the budget still pays for them, else next step.
            if sched.timers_due(runtime) {
                if fired == 0 {
                    return StepResult::more_work();
                }
                continue;
            }
            // Ops queued at a busy host port are sent at the start of the next step.
            #[cfg(not(target_os = "wasi"))]
            if crate::port::host_ports_pending() {
                return StepResult::more_work();
            }
            let deadline = sched.next_live_timer(runtime);
            #[cfg(not(target_os = "wasi"))]
            let deadline = deadline.into_iter().chain(crate::io_poller::next_deadline()).min();
            if let Some(deadline) = deadline {
                return StepResult::wait_timer(deadline.saturating_sub(runtime.now_ms()));
            }
            heap::release_idle_large_blocks();
            return StepResult::idle();
        };
        if pr.sh.state.load(Ordering::Acquire) == ST_EXITED {
            let work = (budget.min(slice_limit as u64) / EXIT_REDS_PER_WORK)
                .clamp(1, EXIT_WORK_PER_SLICE as u64);
            let used = finalize_slice(pr, work as usize) as u64;
            budget = budget.saturating_sub(used.max(1) * EXIT_REDS_PER_WORK);
            continue;
        }
        let Some(pr) = sched.prepare_slice(pr) else {
            budget = budget.saturating_sub(1);
            continue;
        };
        let slice_limit = crate::wasm::schedule::slice_limit(slice_limit);
        let budget_here = budget.min(slice_limit as u64) as i64;
        let p = unsafe { pr.proc_mut() };
        let slice_budget = refill_reductions(p, budget_here);
        if slice_budget <= 0 {
            // A turn spent entirely on debt consumes scheduling credit, but
            // the work itself was already counted on the preceding switch-out.
            budget -= budget_here as u64;
            requeue(pr);
            continue;
        }
        p.ctx
            .set_scheduler_ptr(sched as *const Scheduler as *mut u8);
        p.yield_reason = Y_NONE;
        p.started = true;
        p.context_switches += 1;
        sched.context_switches.fetch_add(1, Ordering::Relaxed);
        let system_monitor = crate::trace::system::schedule_in(p);
        sched.wall_time.begin();
        unsafe { crate::wasm::run_slice(pr.ctx()) };
        sched.wall_time.end();
        let p = unsafe { pr.proc_mut() };
        if let Some(slice) = system_monitor {
            slice.complete(p);
        }
        budget = budget.saturating_sub(reductions_used(p, slice_budget).max(1));
        after_switch_out(pr, false, slice_budget);
    }
}

impl Scheduler {
    /// The earliest deadline of a timer that can still wake a process or deliver a message.
    /// Dead timers at the front are dropped as they are found (`TimerWheel::next_live_deadline`).
    fn next_live_timer(&self, rt: &Runtime) -> Option<u64> {
        self.next_timer()?;
        let mut wheel = self.lock_timers();
        let refs = rt.timer_refs.lock().unwrap_or_else(|e| e.into_inner());
        wheel.next_live_deadline(|kind| match kind {
            TimerKind::Recv { pid, gen } => {
                let live = lookup(*pid).is_some_and(|p| {
                    p.sh.alive.load(Ordering::Relaxed)
                        && p.sh.wait_gen.load(Ordering::Relaxed) == *gen
                });
                if !live {
                    STALE_RECV_TIMERS.fetch_add(1, Ordering::Relaxed);
                }
                live
            }
            TimerKind::Send { tref, .. } => refs.contains_key(tref),
        })
    }
}
