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
        crate::ets::pterm::reap(runtime.root()); // (as `run_loop` does)
        if runtime.root.user_processes.load(Ordering::Relaxed) == 0 {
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
        let timers = fired as u64 * TIMER_FIRE_REDS;
        crate::wasm::STEP_REDS.set(crate::wasm::STEP_REDS.get().saturating_add(timers));
        budget -= timers.min(share);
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
        let _in = scope::enter(pr.scope());
        sched.wall_time.begin();
        let spent = sched.turn(pr, budget.min(slice_limit as u64) as i64);
        crate::wasm::STEP_REDS.set(crate::wasm::STEP_REDS.get().saturating_add(spent));
        budget = budget.saturating_sub(spent);
        sched.wall_time.end();
    }
}

impl Scheduler {
    /// The earliest deadline of a timer that can still wake a process or deliver a message.
    /// Dead timers at the front are dropped as they are found (`TimerWheel::next_live_deadline`).
    fn next_live_timer(&self, rt: &Runtime) -> Option<u64> {
        self.next_timer()?;
        let mut wheel = self.lock_timers();
        wheel.next_live_deadline(|kind| match kind {
            TimerKind::Recv { pid, gen } => {
                let waits = |p: &ProcRef| p.sh.wait_gen.load(Ordering::Relaxed) == *gen;
                let live = scope::with_process(*pid, waits).unwrap_or(false);
                if !live {
                    STALE_RECV_TIMERS.fetch_add(1, Ordering::Relaxed);
                }
                live
            }
            TimerKind::Send { scope, tref, .. } => {
                let scope = scope.as_ref().map_or(rt.root(), |owner| *owner.0);
                let refs = scope.timer_refs.lock().unwrap_or_else(|e| e.into_inner());
                refs.contains_key(tref)
            }
        })
    }
}
