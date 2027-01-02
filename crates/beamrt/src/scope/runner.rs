//! The process that runs a scope. To the schedulers it is a process of the root scope like any
//! other: it is queued, stolen and preempted as one, and what it runs is charged to it. In its
//! turns it gives turns to the processes of its scope, and it ends the scope when its entry
//! function returns, its memory runs out, its owner ends, or it is told to.

use super::border::{self, Request, REASON_BYTES};
use super::cross::{Packed, Refused};
use super::{enter, Scope, ScopeRef, REG_SHARDS};
use crate::bif::Exc;
use crate::heap::{self, OwnedTerm};
use crate::mailbox::MessageQueueData;
use crate::pad::FastIdMap;
use crate::process::*;
use crate::scheduler::{self, current_scheduler, runtime, SpawnOpts};
use crate::sys::clock::{thread_cpu_ns, Instant};
use crate::term::Eterm;
use crate::asm_ctx;
use beamc_core::abi;
use std::sync::atomic::Ordering;
use std::sync::Arc;

/// Reductions a process of a scope runs for at a time. It is charged to the runner, whose own
/// turn is as long as any process's.
const QUANTUM: i64 = abi::CONTEXT_REDS / 4;

/// A reduction takes no longer than this.
const NS_PER_RED: u64 = 250;

/// Reductions for each process or timer the runner visits while it ends the scope.
const VISIT_REDS: i64 = 4;

/// State of the process that runs a scope.
#[doc(hidden)]
pub struct Runner {
    /// [`turn`]: known by no other way, a program that starts no scope does not have it linked.
    turn: fn(&mut Process),
    scope: Arc<Scope>,
    /// The process of the entry function; none once its outcome is known.
    entry: Option<ProcRef>,
    /// The runner's monitor on the scope's owner.
    owner: u64,
    ending: Option<Ending>,
    /// The processes of other scopes that processes of this one monitored, until they end: a scope
    /// has them told of one monitor each, however often it changes its mind.
    watched: FastIdMap<u64, Watched>,
    /// What the scope's processes found by name: what they may call is not what others may.
    #[cfg(not(target_arch = "wasm32"))]
    mfa_cache: Box<crate::exports::fast_mfa::Cache>,
}

/// A process of another scope, which the runner monitors for those of its own.
struct Watched {
    /// The runner's monitor.
    ref_id: u64,
    /// The monitors it stands for, with their processes and whether their `'DOWN'` has priority.
    monitors: FastIdMap<u64, (Eterm, bool)>,
}

/// A scope that ends: its processes are marked dead a shard at a time, and then end the way any
/// process does, except that none of their own code runs and none of them finds another alive.
struct Ending {
    outcome: Outcome,
    shard: usize,
    /// The scope's timers that are still to be cancelled.
    timers: std::collections::hash_map::IntoIter<u64, scheduler::TimerRef>,
}

/// What the owner is told, as the runner's exit reason.
enum Outcome {
    Known(OwnedTerm),
    /// `{stopped, Bytes}`: what the scope sent and nobody has received yet.
    Stopped,
}

/// A started scope.
pub(crate) struct Started {
    pub runner: Eterm,
    /// The owner's monitor on the runner.
    pub monitor: Eterm,
    pub entry: Eterm,
    #[cfg(test)]
    pub scope: Arc<Scope>,
}

/// Starts a scope that `owner` owns, for the modules of Island `runs`, which may hold `limit` bytes.
/// Its first process begins at `entry`, code of one argument, with a copy of `input`.
pub(super) fn open(owner: &mut Process, runs: u32, limit: u64, entry: Entry, opts: SpawnOpts, input: Eterm) -> Result<Started, Exc> {
    let input = Packed::new(input, None).map_err(|_| Exc::badarg())?;
    #[cfg(not(target_arch = "wasm32"))]
    let stack = asm_ctx::try_alloc_stack(opts.stack_reserve).ok_or_else(Exc::system_limit)?;
    let scope = Scope::limited(runs, limit);
    let entry = {
        let _in = enter(ScopeRef::new(&scope));
        // Unlike the native reservation, the first wasm chunk is a global allocation.
        #[cfg(target_arch = "wasm32")]
        let stack = asm_ctx::alloc_stack(opts.stack_reserve);
        let input = match input.unpack() {
            Ok(input) => input,
            Err(_) => {
                asm_ctx::free_stack(stack);
                while !scope.close() {
                    std::thread::yield_now();
                }
                scope.dissolve();
                return Err(Exc::system_limit());
            }
        };
        let (entry, _) = scheduler::make_process_on(entry, &opts, None, stack);
        crate::stdio::install_group_leader(&entry.sh, OwnedTerm::immediate(scope.nobody()));
        // SAFETY: nobody else can reach the process before it is queued.
        let p = unsafe { entry.proc_mut() };
        p.ret_val = abi::TERM_THE_NON_VALUE;
        p.set_x(0, input.term);
        p.attach_frag(input.frag);
        scheduler::enqueue(entry.clone());
        entry
    };
    let opts = SpawnOpts {
        monitor: true,
        // Only `kill` ends it by signal, and then it ends the scope first.
        trap_exit: true,
        message_queue_data: MessageQueueData::OffHeap,
        ..Default::default()
    };
    let started_entry = entry.pid();
    let (cell, monitor) = scheduler::make_process(Entry::Scope(None), &opts, Some(owner));
    // SAFETY: as above.
    let p = unsafe { cell.proc_mut() };
    let watch = scheduler::new_ref_id();
    p.monitors.push(MonEntry::Out { ref_id: watch, target: owner.pid(), registered_name: None, tag: crate::atom!("DOWN"), priority: false });
    owner.monitors.push(MonEntry::In { ref_id: watch, watcher: cell.pid(), priority: false });
    scope.island().runner.store(cell.sh.id, Ordering::Release);
    #[cfg(test)]
    let hold = scope.clone();
    let _in = enter(ScopeRef::new(&scope));
    p.entry = Entry::Scope(Some(Box::new(Runner {
        turn,
        scope,
        entry: Some(entry),
        owner: watch,
        ending: None,
        watched: FastIdMap::default(),
        #[cfg(not(target_arch = "wasm32"))]
        mfa_cache: Box::new(crate::exports::fast_mfa::Cache::new()),
    })));
    drop(_in);
    let runner = cell.pid();
    scheduler::enqueue(cell);
    Ok(Started { runner, monitor: monitor.expect("the runner is monitored"), entry: started_entry, #[cfg(test)] scope: hold })
}

/// Runs the scope for the rest of the runner's turn.
pub(crate) fn step(p: &mut Process) {
    let Entry::Scope(Some(runner)) = &p.entry else {
        unreachable!("not the process of a scope");
    };
    (runner.turn)(p);
}

fn turn(p: &mut Process) {
    let Entry::Scope(state) = &mut p.entry else {
        unreachable!("not the process of a scope");
    };
    let mut runner = state.take().expect("the state of the scope's process");
    match runner.step(p) {
        Some(wait) => {
            p.yield_reason = wait;
            p.entry = Entry::Scope(Some(runner));
        }
        None => {
            let reason = runner.finish();
            p.exit_reason = Some(p.pending_exit.take().unwrap_or(reason));
            p.yield_reason = Y_EXIT;
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
extern "C" fn step_impl(ctx: *mut ProcessCtx) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    step(p);
    u64::from(p.yield_reason == Y_EXIT)
}

#[cfg(not(target_arch = "wasm32"))]
crate::os_thunk!(
    /// Internal: a scope's process, on the scheduler's OS stack, from where it switches to the
    /// stacks of the scope's processes.
    beamrt_rt_scope_step => step_impl; (ctx: *mut ProcessCtx)
);

/// The native entry of a scope's process.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) extern "C" fn runner_entry(ctx: *mut ProcessCtx) -> u64 {
    while unsafe { beamrt_rt_scope_step(ctx) } == 0 {
        unsafe { asm_ctx::beamrt_ctx_switch_out(ctx) };
    }
    Eterm::NORMAL.0
}

impl Runner {
    /// Why the runner stops for now; `None` when the scope is gone.
    fn step(&mut self, p: &mut Process) -> Option<u64> {
        // Nothing the runner has lives on its heap.
        p.ctx.set_saved_pc(beamc_wasm_abi::SITE_NONE as usize);
        self.take_messages(p);
        let scope = ScopeRef::new(&self.scope);
        let _in = enter(scope);
        crate::ets::pterm::reap(scope);
        let worked = thread_cpu_ns();
        let mut first = true;
        loop {
            if self.ending.is_none() {
                let outcome = if p.pending_exit.is_some() { Some(Outcome::Stopped) } else { self.outcome() };
                self.ending = outcome.map(|outcome| Ending { outcome, shard: 0, timers: Default::default() });
            }
            // Debt delays ordinary work. Once ending, advance at least
            // one shard, child exit or timer on every turn, even in debt.
            if p.ctx.reds_left.get() <= 0 && !(first && self.ending.is_some()) {
                return Some(Y_YIELD);
            }
            first = false;
            if let Some(ending) = &mut self.ending {
                if ending.shard < REG_SHARDS {
                    crate::bif::charge(p, VISIT_REDS * (1 + mark_dead(scope, ending.shard)));
                    ending.shard += 1;
                    continue;
                }
            }
            let next = {
                let mut queue = scope.island().queue.lock().unwrap_or_else(|e| e.into_inner());
                let next = queue.ready.pick();
                queue.idle = next.is_none() && self.ending.is_none();
                next
            };
            if let Some((_, pr)) = next {
                let cost = self.turn(p, pr, worked);
                crate::bif::charge(p, cost);
            } else if self.ending.is_none() {
                // What the processes let go of in this turn: nothing brings the scope back for it.
                crate::ets::pterm::reap(scope);
                // Whoever ended the scope before `idle` was set does not wake the runner.
                if self.cut_short().is_some() {
                    continue;
                }
                return Some(Y_WAIT);
            } else if !self.cancel_timer(p) {
                self.entry = None;
                if !scope.close() {
                    p.ctx.reds_left.set(0);
                    return Some(Y_YIELD);
                }
                scope.dissolve();
                return None;
            }
        }
    }

    /// The owner may have ended, or a watched process. Any other message is nobody's business.
    fn take_messages(&mut self, p: &mut Process) {
        scheduler::fetch_signals(p);
        while let Some(message) = p.mbox.peek() {
            if message.is_tuple() {
                if let &[tag, monitor, _, pid, reason] = message.tuple_elems() {
                    if tag == crate::atom!("DOWN") && monitor.is_local_ref() && pid.is_local_pid() {
                        self.ended(monitor.word(0), pid.pid_id(), reason);
                    }
                }
            }
            p.mbox.remove();
        }
    }

    /// Process `id` ended, as `monitor` of the runner's tells. The scope's processes are not told
    /// of what: the reason was not made for them.
    fn ended(&mut self, monitor: u64, id: u64, reason: Eterm) {
        if monitor == self.owner {
            self.scope.account().stop();
        } else if self.watched.get(&id).is_some_and(|watched| watched.ref_id == monitor) {
            let _in = enter(ScopeRef::new(&self.scope));
            let noproc = crate::atom!("noproc");
            let reason = if reason == noproc { noproc } else { border::exited() };
            let monitors = self.watched.remove(&id).expect("just found").monitors;
            for (ref_id, (watcher, priority)) in monitors {
                scheduler::send_monitor_down(watcher, ref_id, reason, priority);
            }
        }
    }

    /// Sees to what the scope's processes asked for.
    fn take_requests(&mut self, p: &mut Process) {
        let requests = std::mem::take(&mut *self.scope.island().requests.lock().unwrap_or_else(|e| e.into_inner()));
        if requests.is_empty() || self.ending.is_some() {
            return;
        }
        for request in requests {
            match request {
                Request::Watch { target, ref_id, watcher, priority } => {
                    let watched = self.watched.entry(target).or_insert_with(|| {
                        let ref_id = scheduler::new_ref_id();
                        let _in = enter(p.scope);
                        scheduler::monitor_as(p, ref_id, Eterm::from_pid(target), None, false);
                        Watched { ref_id, monitors: FastIdMap::default() }
                    });
                    watched.monitors.insert(ref_id, (watcher, priority));
                }
                Request::Unwatch { target, ref_id } => {
                    if let Some(watched) = self.watched.get_mut(&target) {
                        watched.monitors.remove(&ref_id);
                    }
                }
            }
        }
        let _in = enter(p.scope);
        scheduler::send_late_downs(p);
    }

    /// Gives `pr` a turn and returns the reductions it took. `worked` is what the
    /// thread's processor time was when the runner got its own turn.
    fn turn(&mut self, p: &mut Process, pr: ProcRef, worked: u64) -> i64 {
        let sched = current_scheduler(p);
        let begun = Instant::now();
        #[cfg(all(test, not(target_arch = "wasm32")))]
        let before = thread_cpu_ns();
        // SAFETY: the runner alone runs these processes. A timer firing
        // sets timed_out, not recv_timer. Only the process consumes it.
        let armed = || unsafe { pr.proc_mut().recv_timer.is_some() };
        let had_timer = armed();
        let used = sched.turn(
            pr.clone(),
            QUANTUM,
            #[cfg(not(target_arch = "wasm32"))]
            &raw mut *self.mfa_cache,
        );
        let has_timer = armed();
        if had_timer != has_timer {
            let bytes = size_of::<scheduler::TimerNode>() as i64;
            self.scope.account().line().post(if has_timer { bytes } else { -bytes });
        }
        #[cfg(all(test, not(target_arch = "wasm32")))]
        self.scope.island().longest_turn.fetch_max(thread_cpu_ns() - before, Ordering::Relaxed);
        self.take_requests(p);
        // Bound CPU time even when builtins charge few reductions.
        let mut took = begun.elapsed().as_nanos() as u64 / NS_PER_RED;
        if took > QUANTUM as u64 {
            // Some of that the thread may have waited for a core itself, where many want one. The
            // earlier turns of `worked` are less than one of the runner's together.
            took = took.min((thread_cpu_ns() - worked) / NS_PER_RED);
        }
        used.max(took).min(i64::MAX as u64) as i64
    }

    /// The outcome of a scope that is ended from outside: by its owner, or for its memory.
    fn cut_short(&self) -> Option<Outcome> {
        if self.scope.account().is_stopped() {
            return Some(Outcome::Stopped);
        }
        self.scope.account().is_over().then(out_of_memory)
    }

    /// The scope's outcome, once there is one.
    fn outcome(&mut self) -> Option<Outcome> {
        if let Some(outcome) = self.cut_short() {
            return Some(outcome);
        }
        if self.entry.as_ref()?.sh.state.load(Ordering::Relaxed) != ST_EXITED {
            return None;
        }
        let entry = self.entry.take()?;
        // SAFETY: as in `turn`.
        let p = unsafe { entry.proc_mut() };
        let reason = p.exit_state.as_ref().map_or(Eterm::NORMAL, |state| state.reason.term);
        let returned = reason == Eterm::NORMAL && p.ret_val != abi::TERM_THE_NON_VALUE;
        if returned {
            match report(crate::atom!("returned"), Eterm(p.ret_val), None) {
                // The scope pays for the copy that leaves it.
                Ok(outcome) if !self.scope.account().is_over() => return Some(outcome),
                Ok(_) | Err(Refused::Memory) => return Some(self.cut_short().unwrap_or_else(out_of_memory)),
                Err(Refused::Term) => {}
            }
            // What the function returned cannot leave the scope: it is shown in the reason.
            let shown = OwnedTerm::build(|f| {
                let value = heap::copy_term(Eterm(p.ret_val), f);
                heap::make_tuple(f, &[crate::atom!("bad_return_value"), value])
            });
            return Some(crashed(shown.term));
        }
        Some(crashed(reason))
    }

    /// Cancels one of the scope's timers, if there is one.
    fn cancel_timer(&mut self, p: &mut Process) -> bool {
        let timers = &mut self.ending.as_mut().expect("the scope is ending").timers;
        crate::bif::charge(p, VISIT_REDS);
        if timers.len() == 0 {
            // All at once: to look for the first one left each time takes longer the more are gone.
            *timers = std::mem::take(&mut *self.scope.timer_refs.lock().unwrap_or_else(|e| e.into_inner())).into_iter();
        }
        timers.next().map(|(tref, timer)| timer.cancel(tref)).is_some()
    }

    fn finish(self) -> OwnedTerm {
        match self.ending.expect("the scope has ended").outcome {
            Outcome::Known(reason) => reason,
            Outcome::Stopped => {
                let left = self.scope.account().used().max(0) as u64;
                OwnedTerm::build(|f| {
                    let left = heap::make_uint(f, left);
                    heap::make_tuple(f, &[crate::atom!("stopped"), left])
                })
            }
        }
    }
}

fn out_of_memory() -> Outcome {
    Outcome::Known(OwnedTerm::immediate(crate::atom!("memory_exceeded")))
}

/// `{Tag, Term}` for the owner, made in the root scope; or why `term` cannot leave its scope, or
/// not as a report of `limit` bytes.
fn report(tag: Eterm, term: Eterm, limit: Option<usize>) -> Result<Outcome, Refused> {
    let packed = Packed::new(term, limit)?;
    let _in = enter(runtime().root());
    let term = packed.unpack().map_err(|_| Refused::Term)?;
    Ok(Outcome::Known(OwnedTerm::build(|f| {
        let term = heap::copy_term(term.term, f);
        heap::make_tuple(f, &[tag, term])
    })))
}

fn crashed(reason: Eterm) -> Outcome {
    let tag = crate::atom!("crashed");
    report(tag, reason, Some(REASON_BYTES)).unwrap_or_else(|_| {
        let _in = enter(runtime().root());
        Outcome::Known(OwnedTerm::build(|f| heap::make_tuple(f, &[tag, tag])))
    })
}

/// Marks the processes in a shard of `scope` dead and has each run once more, to end; how many
/// there are.
fn mark_dead(scope: ScopeRef, shard: usize) -> i64 {
    let shard = &scope.shards()[shard];
    let processes: Vec<ProcRef> = shard.read().unwrap_or_else(|e| e.into_inner()).values().cloned().collect();
    for pr in &processes {
        pr.sh.alive.store(false, Ordering::SeqCst);
        if pr.sh.state.load(Ordering::SeqCst) == ST_EXITED {
            continue;
        }
        // SAFETY: as in `Runner::turn`.
        let p = unsafe { pr.proc_mut() };
        if p.pending_exit.is_none() {
            p.pending_exit = PendingExit::Some(OwnedTerm::immediate(Eterm::KILLED));
        }
        scheduler::wake_process(pr);
    }
    processes.len() as i64
}

#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) mod tests {
    use super::*;
    use crate::account;
    use crate::scheduler::spawn_and_wait;
    use std::sync::mpsc::channel;
    use std::time::Duration;

    pub(crate) const MB: u64 = 1 << 20;

    pub(crate) fn body(f: impl FnOnce(&mut Proc) + Send + 'static) -> Entry {
        Entry::Rust(Some(Box::new(f)))
    }

    /// Runs `f` as a process of the root scope, whose failure is the test's.
    pub(crate) fn owner(f: impl FnOnce(&mut Proc) + Send + 'static) {
        assert_eq!(spawn_and_wait(f, SpawnOpts::default()).term, Eterm::NORMAL);
    }

    /// Starts a scope and keeps a hold of it past its end.
    pub(crate) fn started(h: &mut Proc, limit: u64, entry: Entry, input: Eterm) -> (Started, Arc<Scope>) {
        let started = open_plain(h.process(), limit, entry, input);
        let scope = started.scope.clone();
        (started, scope)
    }

    pub(in crate::scope) fn open_plain(owner: &mut Process, limit: u64, entry: Entry, input: Eterm) -> Started {
        open(owner, 0, limit, entry, SpawnOpts::default(), input).unwrap_or_else(|_| panic!("not started"))
    }

    /// How long `work` goes on once `scope` is stopped, which is `after` it began. What it waits for a core
    /// is no work, so that is not more than all it did. Only for what never waits for anything else: a lock
    /// or I/O that kept it after the stop would not be seen.
    pub(in crate::scope) fn goes_on(scope: ScopeRef, after: Duration, work: impl FnOnce()) -> Duration {
        use std::time::Instant;
        let stop = std::thread::spawn(move || {
            std::thread::sleep(after);
            scope.stop();
            Instant::now()
        });
        let before = thread_cpu_ns();
        work();
        let (over, worked) = (Instant::now(), Duration::from_nanos(thread_cpu_ns() - before));
        let late = over.saturating_duration_since(stop.join().unwrap());
        println!("{late:?} late, {worked:?} of work");
        late.min(worked)
    }

    /// The reason in the owner's `DOWN` for the runner, as text. By then the scope is gone.
    pub(crate) fn outcome(h: &mut Proc, started: &Started, scope: &Scope) -> String {
        let Some(down) = h.receive_any(Some(Duration::from_secs(60))) else {
            let queue = scope.island().queue.lock().unwrap();
            let runner = runtime().root.with(started.runner.pid_id(), |pr| pr.sh.state.load(Ordering::SeqCst));
            let timers = scope.timer_refs.lock().unwrap().len();
            panic!("the scope does not end: idle {}, runner {runner:?}, {} processes, {timers} timers", queue.idle, scope.process_count());
        };
        let &[tag, monitor, _, pid, reason] = down.tuple_elems() else { panic!("not a DOWN") };
        assert_eq!((tag, pid), (crate::atom!("DOWN"), started.runner));
        assert_eq!(monitor.word(0), started.monitor.word(0));
        assert_eq!(scope.process_count(), 0);
        assert!(scope.pids().is_empty());
        assert!(super::super::home(started.entry.pid_id()).is_none(), "its numbers are given up");
        reason.to_string()
    }

    #[test]
    fn a_scope_ends_when_its_entry_returns_and_gives_everything_back() {
        owner(|h| {
            let entry = body(|h| {
                let input = h.x(0);
                assert_eq!(input.to_string(), "{hello,[1,2,3]}");
                assert!(h.pid().pid_id() >= super::super::ROOT_PIDS_END);
                for i in 0..200 {
                    let child = h.spawn(|h| {
                        h.receive_any(None);
                    });
                    if i % 2 == 0 {
                        h.monitor(child);
                    } else {
                        h.link(child);
                    }
                }
                crate::atom::try_intern("an atom of the scope's own").unwrap();
                h.register(crate::atom!("name"));
                scheduler::send_after(1 << 40, h.pid(), OwnedTerm::build(|f| heap::make_tuple(f, &[Eterm::OK])));
                h.yield_now();
            });
            let input = h.list(&[Eterm::small(1), Eterm::small(2), Eterm::small(3)]);
            let input = h.tuple(&[crate::atom!("hello"), input]);
            let (s, scope) = started(h, 64 * MB, entry, input);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            assert!(crate::atom::lookup("an atom of the scope's own").is_none());
            assert!(scheduler::whereis(crate::atom!("name")).is_none());
            assert_eq!(scope.account().used(), 0);
        });
    }

    /// A block belongs to the scope of the process that made it, whatever thread it grows and goes on.
    #[test]
    fn a_process_that_moves_to_another_thread_is_charged_in_its_own_scope() {
        use std::hint::black_box;
        use std::sync::atomic::AtomicUsize;
        const MOVES: usize = 20;
        const SIZE: usize = 5000;
        // Not inline, as `timer_bytes`.
        #[inline(never)]
        fn thread() -> Option<usize> {
            scheduler::current_scheduler_index()
        }
        if runtime().schedulers.len() < 2 {
            return;
        }
        owner(|h| {
            // How often it has been woken, how often it has waited since, and how often that was
            // on another thread than the time before.
            let counts: Arc<[AtomicUsize; 3]> = Arc::default();
            let told = counts.clone();
            let entry = body(move |h| {
                let [woken, waited, moved] = &*told;
                let scope = h.process().scope;
                let live = || {
                    let (bytes, blocks, _) = scope.account().live_allocations();
                    (bytes, blocks as i64)
                };
                let block = || black_box(vec![7u8; black_box(SIZE)]);
                let (mut held, mut last, mut before) = (block(), thread(), None);
                while moved.load(Ordering::Relaxed) < MOVES {
                    let turn = waited.fetch_add(1, Ordering::Release) + 1;
                    while woken.load(Ordering::Acquire) < turn {
                        h.wait_bif();
                    }
                    // (The scope's queue has its first block from the first time on.)
                    let (bytes, blocks) = *before.get_or_insert_with(live);
                    // (This function reads it itself, as one does into which the allocator is inlined.)
                    let own = crate::account::allocations::with_active(|account| account.is_some_and(|own| std::ptr::eq(own, scope.account())));
                    assert!(own, "another scope's thread");
                    assert_eq!(live(), (bytes, blocks), "with what it held");
                    held.reserve_exact(black_box(2 * SIZE - held.len()));
                    assert_eq!(live(), (bytes + SIZE as i64, blocks), "with what grew");
                    assert!(held.iter().all(|&b| b == 7));
                    drop(black_box(held));
                    assert_eq!(live(), (bytes - SIZE as i64, blocks - 1), "without it");
                    held = block();
                    let now = thread();
                    moved.fetch_add(usize::from(now != last), Ordering::Relaxed);
                    last = now;
                }
                waited.fetch_add(1, Ordering::Release);
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            let [woken, waited, moved] = &*counts;
            let wake = || super::super::with_process(s.entry.pid_id(), scheduler::wake_process);
            let deadline = Instant::now() + Duration::from_secs(60);
            for turn in 1.. {
                while waited.load(Ordering::Acquire) < turn {
                    assert!(Instant::now() < deadline, "moved {} times", moved.load(Ordering::Relaxed));
                    h.yield_now();
                    // (Again: it may not have been waiting yet.)
                    wake();
                }
                if moved.load(Ordering::Relaxed) >= MOVES {
                    break;
                }
                // It is woken here. If this thread stays busy another takes it over, else it goes on here.
                woken.store(turn, Ordering::Release);
                wake();
                let busy = Instant::now() + Duration::from_micros(200);
                while turn % 2 == 0 && waited.load(Ordering::Acquire) <= turn && Instant::now() < busy {
                    std::hint::spin_loop();
                }
            }
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    /// A scope that has no room for its input is as gone as one that has ended.
    #[test]
    fn a_scope_that_does_not_start_leaves_nothing() {
        const LIMIT: u64 = 12_345;
        owner(|h| {
            let input = h.tuple(&[Eterm::NIL; 5000]);
            let opened = open(h.process(), 0, LIMIT, body(|_| {}), SpawnOpts::default(), input);
            assert!(opened.is_err());
            let scopes = runtime().scopes.segments.read().unwrap();
            assert!(!scopes.values().any(|scope| scope.limit() == LIMIT as usize), "it can still be found");
        });
    }

    #[test]
    fn a_crash_is_told_with_its_reason() {
        owner(|h| {
            let entry = body(|h| {
                let own = Eterm::from_atom(crate::atom::try_intern("known in the scope only").unwrap());
                let reason = h.tuple(&[crate::atom!("badarg"), own]);
                h.exit(reason);
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{crashed,{badarg,<<\"known in the scope only\">>}}");
            assert_eq!(scope.account().used(), 0);
            // One with a record that nobody else knows.
            let entry = body(|h| {
                let own = Eterm::from_atom(crate::atom::try_intern("a_record_of_the_scope").unwrap());
                let reason = crate::record::make(h.process(), own, own, true, &[own], &[Eterm::OK]);
                h.exit(reason);
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{crashed,{<<\"a_record_of_the_scope\">>,ok}}");
            assert_eq!(scope.account().used(), 0);
            // One that is small only as long as its parts are shared.
            let entry = body(|h| {
                let own = Eterm::from_atom(crate::atom::try_intern("a_record_of_the_scope").unwrap());
                let mut shared = Eterm::OK;
                for _ in 0..18 {
                    shared = h.tuple(&[shared, shared]);
                }
                let reason = crate::record::make(h.process(), own, own, true, &[own], &[shared]);
                h.exit(reason);
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{crashed,crashed}");
            assert_eq!(scope.account().used(), 0);
            // One too long to tell.
            let entry = body(|h| {
                let reason = h.binary(&vec![0; 2 * REASON_BYTES]);
                h.exit(reason);
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{crashed,crashed}");
            assert_eq!(scope.account().used(), 0);
        });
    }

    #[test]
    fn a_scope_ends_when_its_memory_runs_out() {
        owner(|h| {
            let entry = body(|h| {
                // Live data, in many processes.
                for _ in 0..64 {
                    h.spawn(|h| {
                        let mut list = Eterm::NIL;
                        loop {
                            list = h.cons(Eterm::small(1), list);
                            h.push_root(list);
                            h.yield_now();
                            list = h.pop_root().unwrap();
                        }
                    });
                }
                h.receive_any(None);
            });
            let (s, scope) = started(h, 4 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "memory_exceeded");
            assert_eq!(scope.account().used(), 0);
        });
    }

    #[test]
    fn a_scope_that_waits_ends_when_another_thread_passes_its_limit() {
        owner(|h| {
            let (s, scope) = started(h, 4 * MB, body(|h| _ = h.receive_any(None)), Eterm::NIL);
            while !scope.island().queue.lock().unwrap().idle {
                h.yield_now();
            }
            let in_scope = enter(ScopeRef::new(&scope));
            account::other(5 * MB as i64);
            account::other(-5 * MB as i64);
            drop(in_scope);
            assert_eq!(outcome(h, &s, &scope), "memory_exceeded");
            assert_eq!(scope.account().used(), 0);
        });
    }

    #[test]
    fn a_scope_is_stopped_busy_or_idle() {
        owner(|h| {
            for busy in [true, false] {
                let (tell, told) = channel();
                let entry = body(move |h| {
                    tell.send(()).unwrap();
                    if busy {
                        loop {
                            h.yield_now();
                        }
                    }
                    h.receive_any(None);
                });
                let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
                while told.try_recv().is_err() {
                    h.yield_now();
                }
                scope.stop();
                assert_eq!(outcome(h, &s, &scope), "{stopped,0}");
                assert_eq!(scope.account().used(), 0);
            }
        });
    }

    #[test]
    fn a_scope_ends_with_its_owner_or_its_runner() {
        let (tell, told) = channel();
        owner(move |h| {
            let (_, scope) = started(h, 64 * MB, body(|h| while h.receive_any(None).is_some() {}), Eterm::NIL);
            tell.send(scope).unwrap();
        });
        let scope = told.recv().unwrap();
        for _ in 0..2000 {
            if scope.process_count() == 0 && scope.account().used() == 0 {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!((scope.process_count(), scope.account().used()), (0, 0));

        owner(|h| {
            let (s, scope) = started(h, 64 * MB, body(|h| while h.receive_any(None).is_some() {}), Eterm::NIL);
            h.exit_signal(s.runner, Eterm::KILL);
            assert_eq!(outcome(h, &s, &scope), "killed");
            assert_eq!(scope.account().used(), 0);
        });
    }

    #[test]
    fn a_scope_lists_its_own_processes_and_calls_no_nif() {
        owner(|h| {
            let entry = body(|h| {
                let children: Vec<_> = (0..100).map(|_| h.spawn(|h| while h.receive_any(None).is_some() {}).pid_id()).collect();
                let (mut listed, mut cursor) = (Vec::new(), Eterm::small(0));
                loop {
                    let next = scheduler::processes_next(h.process(), &[cursor]).unwrap_or_else(|_| panic!("refused"));
                    if next.is_atom() {
                        break;
                    }
                    let &[next, mut pids] = next.tuple_elems() else { panic!("not a pair") };
                    while pids != Eterm::NIL {
                        listed.push(pids.head().pid_id());
                        pids = pids.tail();
                    }
                    cursor = next;
                }
                assert_eq!(listed[0], h.pid().pid_id());
                assert_eq!(listed[1..], children);
                assert!(h.process().nif_modules().iter().all(|word| word.load(Ordering::Relaxed) == 0));
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    #[test]
    fn a_scope_runs_the_modules_of_its_island_and_the_mainlands() {
        use crate::exports::{export_exists, lookup_export, register_export};
        let [mine, other, mainland] = ["runs_mine", "runs_other", "runs_mainland"].map(crate::atom::atom);
        let f = crate::atom::atom("runs_f");
        for (at, module) in [mine, other, mainland].into_iter().enumerate() {
            register_export(module, f, 1, 0x1000 + at);
        }
        crate::program::mark_islands(&[(mine, 1), (other, 2)]);
        let seen = move || {
            // Twice: what one scope looked up is nothing to another.
            let one = [mine, other, mainland].map(|module| lookup_export(module, f, 1));
            assert_eq!(one, [mine, other, mainland].map(|module| lookup_export(module, f, 1)));
            assert_eq!(one.map(|code| code.is_some()), [mine, other, mainland].map(|m| export_exists(m, f, 1)));
            one
        };
        let entry: &'static _ = Box::leak(Box::new(crate::term::FunEntry {
            code: crate::abi_slot::pack(0x5000),
            module: mine.0,
            name: f.0,
            arity: 1,
            num_free: 0,
            index: 7,
            uniq: 7,
        }));
        owner(move |h| {
            assert_eq!(seen(), [None, None, Some(0x1002)]);
            let uniq = crate::program::written_uniq(crate::term::FunId::Known(entry));
            let known = move || crate::program::resolve_fun_entry(mine, 1, 0, 7, 7, uniq).is_ok();
            assert!(!known());
            for (runs, expected) in [(0, [None, None]), (1, [Some(0x1000), None]), (2, [None, Some(0x1001)])] {
                let entry = body(move |_| {
                    assert_eq!(seen(), [expected[0], expected[1], Some(0x1002)]);
                    assert_eq!(known(), runs == 1);
                });
                let started = open(h.process(), runs, MB, entry, SpawnOpts::default(), Eterm::NIL).unwrap_or_else(|_| panic!("not started"));
                let scope = started.scope.clone();
                assert_eq!(outcome(h, &started, &scope), "{returned,normal}");
                assert_eq!(seen(), [None, None, Some(0x1002)]);
            }
        });
        crate::program::mark_islands(&[]);
    }

    /// What is read of a fun the program does not have goes with the fun.
    #[test]
    fn unknown_funs_leave_nothing_behind() {
        const FUNS: u32 = 2000;
        #[inline(never)]
        fn read(module: Eterm, from: u32) -> usize {
            for index in from..from + FUNS {
                let mut heap = crate::nif::heap::Heap::new();
                let (nil, small) = (Eterm::NIL.0, Eterm::small(index.into()).0);
                let fun = Eterm(heap.fun(1, [7; 16], index, module.0, small, small, nil, &[small]));
                let (id, free) = crate::term::fun_view(fun);
                assert_eq!((id.entry().index, free), (index, &[Eterm(small)][..]));
            }
            crate::scope::current().account().live_allocations().1
        }
        let module = crate::atom::atom("no_such_module");
        owner(move |h| {
            let entry = body(move |_| {
                let before = read(module, 0);
                let after = read(module, FUNS);
                assert!(after < before + FUNS as usize / 10, "{before} allocations, then {after}");
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    // These processes start with one stack window each. Exclude allocator
    // storage (including retained capacity), and settle pooled signal nodes
    // before looking for any borrowed timer nodes.
    // Not inline: the process may go on in another thread between two calls.
    #[inline(never)]
    fn timer_bytes(scope: ScopeRef) -> i64 {
        super::super::settle_signals();
        let stack = asm_ctx::STACK_INITIAL.next_multiple_of(Process::STACK_PAGE);
        scope.account().outside_register() - (scope.process_count() * stack) as i64
    }

    fn parked(h: &mut Proc, child: Eterm) -> ProcRef {
        let pr = scheduler::lookup(child.pid_id()).unwrap();
        while pr.sh.state.load(Ordering::Acquire) != ST_WAITING {
            h.yield_now();
        }
        pr
    }

    #[test]
    fn processes_without_timers_pay_only_for_their_stacks_outside_the_allocator() {
        owner(|h| {
            let entry = body(|h| {
                let scope = h.process().scope;
                let before = timer_bytes(scope);
                let children: Vec<_> = (0..32).map(|_| h.spawn(|h| {
                    h.receive_any(None);
                })).collect();
                for &child in &children {
                    parked(h, child);
                }
                assert_eq!(timer_bytes(scope), before);
                for child in children {
                    h.send(child, Eterm::OK);
                }
                while scope.process_count() > 1 {
                    h.yield_now();
                }
                assert_eq!(timer_bytes(scope), before);
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    #[test]
    fn a_timer_costs_one_node_only_while_held() {
        use crate::mailbox::Signal;
        use crate::process_request::Request;
        const NODE: i64 = size_of::<scheduler::TimerNode>() as i64;

        extern "C" fn hibernate(ctx: *mut ProcessCtx) -> u64 {
            let p = unsafe { from_ctx(ctx) };
            scheduler::recv_wait_body(p, 60_000);
            unsafe { asm_ctx::beamrt_ctx_switch_out(ctx) };
            let p = unsafe { from_ctx(ctx) };
            p.yield_reason = Y_HIBERNATE;
            unsafe { asm_ctx::beamrt_ctx_switch_out(ctx) };
            unreachable!("hibernate discarded the stack");
        }

        owner(|h| {
            let entry = body(|h| {
                let scope = h.process().scope;
                let before = timer_bytes(scope);
                for kill in [false, true] {
                    let child = h.spawn(|h| {
                        h.receive_any(Some(Duration::from_secs(60)));
                    });
                    let pr = parked(h, child);
                    assert_eq!(timer_bytes(scope), before + NODE);
                    scheduler::push_signal(&pr, Signal::ProcessRequest(Request::suspend(h.pid())), false);
                    parked(h, child);
                    assert_eq!(timer_bytes(scope), before);
                    scheduler::push_signal(&pr, Signal::ProcessRequest(Request::release(h.pid())), false);
                    parked(h, child);
                    assert_eq!(timer_bytes(scope), before + NODE);
                    if kill {
                        h.exit_signal(child, crate::atom!("kill"));
                    } else {
                        h.send(child, Eterm::OK);
                    }
                    while scope.process_count() > 1 {
                        h.yield_now();
                    }
                    assert_eq!(timer_bytes(scope), before);
                }
                assert_eq!(h.receive_any(Some(Duration::from_millis(1))), None);
                h.yield_now();
                assert_eq!(timer_bytes(scope), before);

                let child = scheduler::spawn_compiled(hibernate as *const () as usize, &[], SpawnOpts::default(), Some(h.process())).pid;
                let pr = parked(h, child);
                assert_eq!(timer_bytes(scope), before + NODE);
                scheduler::wake_process(&pr);
                parked(h, child);
                assert_eq!(timer_bytes(scope), before);
                h.exit_signal(child, crate::atom!("kill"));
                while scope.process_count() > 1 {
                    h.yield_now();
                }
                assert_eq!(timer_bytes(scope), before);

                let id = scheduler::send_after(60_000, h.pid(), OwnedTerm::immediate(Eterm::OK));
                assert_eq!(timer_bytes(scope), before + NODE);
                assert!(scheduler::cancel_timer(id).is_some());
                assert_eq!(timer_bytes(scope), before);
                scheduler::send_after(1, h.pid(), OwnedTerm::immediate(Eterm::OK));
                assert_eq!(h.receive_any(None), Some(Eterm::OK));
                // Delivery wakes us before the firing scheduler drops the owner.
                while scope.island().visitors.load(Ordering::Acquire) != 0 {
                    h.yield_now();
                }
                assert_eq!(timer_bytes(scope), before);
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    /// Were the timers looked for one by one, this would take minutes.
    #[test]
    fn a_scope_with_many_timers_ends() {
        owner(|h| {
            let entry = body(|h| {
                for i in 0..400_000 {
                    scheduler::send_after(3_600_000, h.pid(), OwnedTerm::immediate(Eterm::OK));
                    if i % 1000 == 0 {
                        h.yield_now();
                    }
                }
            });
            let (s, scope) = started(h, 512 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            assert_eq!(scope.account().used(), 0);
        });
    }

    #[test]
    fn processes_of_a_scope_send_and_wait_as_any_do() {
        owner(|h| {
            let entry = body(|h| {
                let parent = h.pid();
                // Ping-pong, a timed wait and a timer, each of which parks the whole scope.
                let echo = h.spawn(move |h| while let Some(m) = h.receive_any(None) {
                    h.send(parent, m);
                });
                for i in 0..5000 {
                    h.send(echo, Eterm::small(i));
                    assert_eq!(h.receive_any(None), Some(Eterm::small(i)));
                }
                assert_eq!(h.receive_any(Some(Duration::from_millis(20))), None);
                scheduler::send_after(20, parent, OwnedTerm::immediate(crate::atom!("timeout")));
                assert_eq!(h.receive_any(None), Some(crate::atom!("timeout")));
                // More numbers than one segment has.
                for _ in 0..70 {
                    for _ in 0..1000 {
                        h.spawn(|_| {});
                    }
                    h.yield_now();
                }
            });
            let (s, scope) = started(h, 512 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            assert_eq!(scope.account().used(), 0);
        });
    }

    fn run_isolated(test: &str, f: fn()) {
        if std::env::var_os("BEAMRT_RUNNER_ISOLATED").is_some() {
            f();
            std::process::exit(0);
        }
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env("BEAMRT_RUNNER_ISOLATED", "1")
            .status()
            .unwrap();
        assert!(status.success(), "{test} failed with {status}");
    }

    #[test]
    fn confined_exit_under_arbitrary_debt_completes_in_bounded_turns() {
        run_isolated("scope::runner::tests::confined_exit_under_arbitrary_debt_completes_in_bounded_turns", || {
            use crate::mailbox::{ExitKind, Signal};
            use crate::process_request::Request;
            const SIGNALS: usize = 2_500;
            // 64 shards + child exit (2 steps/signal at 1000/16 = 62/turn) + runner exit (2 steps/signal at 4000/16 = 250/turn).
            const MAX_TURNS: usize =
                REG_SHARDS + (2 * SIGNALS).div_ceil(62) + (2 * SIGNALS).div_ceil(250) + 32;

            scheduler::start(scheduler::Config { schedulers: 1, ..Default::default() });
            let (tx, rx) = channel();
            scheduler::spawn_rust(move |h| {
                let sched = &runtime().schedulers[0];
                // Case 1: runner and entry child both carry huge debt and queued requests behind kill.
                let s1 = open_plain(h.process(), 64 * MB, body(|h| loop { h.yield_now(); }), Eterm::NIL);
                let scope1 = s1.scope.clone();
                let runner1 = scheduler::lookup(s1.runner.pid_id()).unwrap();
                sched.turn(runner1.clone(), abi::CONTEXT_REDS, std::ptr::null_mut());
                unsafe { runner1.proc_mut() }.ctx.reds_left.set(-10_000_000);
                runner1.sh.inbound.push(Signal::Exit {
                    from: h.pid(),
                    reason: OwnedTerm::immediate(Eterm::KILL),
                    kind: ExitKind::Direct { kill_self_on_normal: false },
                });
                for _ in 0..SIGNALS {
                    runner1.sh.inbound.push(Signal::ProcessRequest(Request::noop()));
                }
                {
                    let _in = enter(ScopeRef::new(&scope1));
                    let entry1 = scheduler::lookup(s1.entry.pid_id()).unwrap();
                    unsafe { entry1.proc_mut() }.ctx.reds_left.set(-10_000_000);
                    for _ in 0..SIGNALS {
                        entry1.sh.inbound.push(Signal::ProcessRequest(Request::noop()));
                    }
                }
                let mut turns1 = 0;
                while turns1 <= MAX_TURNS {
                    turns1 += 1;
                    sched.turn(runner1.clone(), abi::CONTEXT_REDS, std::ptr::null_mut());
                    if runner1.sh.state.load(Ordering::SeqCst) == ST_EXITED
                        && unsafe { runner1.proc_mut() }.exit_state.is_none()
                    {
                        break;
                    }
                }
                assert_eq!(scope1.process_count(), 0);
                assert_eq!(scope1.account().used(), 0);

                // Case 2: runner enters idle, receives debt, then an external overrun wakes and ends it.
                let s2 = open_plain(h.process(), 4 * MB, body(|h| _ = h.receive_any(None)), Eterm::NIL);
                let scope2 = s2.scope.clone();
                let runner2 = scheduler::lookup(s2.runner.pid_id()).unwrap();
                while !scope2.island().queue.lock().unwrap().idle {
                    sched.turn(runner2.clone(), abi::CONTEXT_REDS, std::ptr::null_mut());
                }
                assert_eq!(runner2.sh.state.load(Ordering::SeqCst), ST_WAITING);
                unsafe { runner2.proc_mut() }.ctx.reds_left.set(-10_000_000);
                {
                    let _in = enter(ScopeRef::new(&scope2));
                    crate::account::other(5 * MB as i64);
                    crate::account::other(-5 * MB as i64);
                }
                assert_eq!(runner2.sh.state.load(Ordering::SeqCst), ST_RUNNABLE);
                let mut turns2 = 0;
                while turns2 <= MAX_TURNS {
                    turns2 += 1;
                    sched.turn(runner2.clone(), abi::CONTEXT_REDS, std::ptr::null_mut());
                    if runner2.sh.state.load(Ordering::SeqCst) == ST_EXITED
                        && unsafe { runner2.proc_mut() }.exit_state.is_none()
                    {
                        break;
                    }
                }
                assert_eq!(scope2.process_count(), 0);
                assert_eq!(scope2.account().used(), 0);
                tx.send((turns1, turns2)).unwrap();
                let (_keep, hold) = channel::<()>();
                let _ = hold.recv();
            }, SpawnOpts::default(), None);
            let (turns1, turns2) = rx.recv().unwrap();
            assert!(turns1 <= MAX_TURNS, "killed confined scope took {turns1} turns (limit {MAX_TURNS})");
            assert!(turns2 <= MAX_TURNS, "over-limit idle confined scope took {turns2} turns (limit {MAX_TURNS})");
        });
    }

    #[test]
    fn debt_only_scope_turn_charges_full_quantum() {
        run_isolated("scope::runner::tests::debt_only_scope_turn_charges_full_quantum", || {
            use std::sync::atomic::AtomicUsize;
            scheduler::start(scheduler::Config { schedulers: 1, ..Default::default() });
            let (tx, rx) = channel();
            let steps = Arc::new(AtomicUsize::new(0));
            let steps_child = Arc::clone(&steps);
            scheduler::spawn_rust(move |h| {
                let sched = &runtime().schedulers[0];
                let s = open_plain(h.process(), 64 * MB, body(move |h| loop {
                    steps_child.fetch_add(1, Ordering::Relaxed);
                    h.yield_now();
                }), Eterm::NIL);
                let runner = scheduler::lookup(s.runner.pid_id()).unwrap();
                // Start the child once so the runner is live and not ending.
                sched.turn(runner.clone(), QUANTUM, std::ptr::null_mut());
                let ran_before = steps.load(Ordering::Relaxed);
                assert!(ran_before >= 1);

                // Put the runner 3 quanta in debt. Each debt-only turn must report a full
                // quantum to its caller (outer scope or Wasm step) without double-charging
                // `p.reductions` or running the child early.
                let reds_before = unsafe {
                    let p = runner.proc_mut();
                    p.ctx.reds_left.set(-3 * QUANTUM);
                    p.reductions
                };
                let mut spent = 0u64;
                let mut turns = 0usize;
                while spent < (3 * QUANTUM) as u64 {
                    let used = sched.turn(runner.clone(), QUANTUM, std::ptr::null_mut());
                    assert_eq!(used, QUANTUM as u64, "debt-only turn {turns} reported {used}");
                    spent += used;
                    turns += 1;
                }
                assert_eq!(turns, 3);
                assert_eq!(steps.load(Ordering::Relaxed), ran_before);
                let (left_after_debt, reds_after_debt) = unsafe {
                    let p = runner.proc_mut();
                    (p.ctx.reds_left.get(), p.reductions)
                };
                assert_eq!(left_after_debt, 0);
                assert_eq!(reds_after_debt, reds_before);

                // The next turn has positive budget and advances the child.
                sched.turn(runner.clone(), QUANTUM, std::ptr::null_mut());
                assert!(steps.load(Ordering::Relaxed) > ran_before);
                tx.send(()).unwrap();
                let (_keep, hold) = channel::<()>();
                let _ = hold.recv();
            }, SpawnOpts::default(), None);
            rx.recv().unwrap();
        });
    }
}
