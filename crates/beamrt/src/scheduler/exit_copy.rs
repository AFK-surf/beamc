//! Exit reasons too large to be copied at once: for whoever is told of an exit, and for `exit/2,3`.

use super::copy::{advance_copy, CopyFirst, COPY_WORK, COPY_WORK_PER_RED};
use super::*;
use crate::bif::{Exc, BIF_EXIT_COPY};

/// A term of up to so many words is copied at once for each who is to have it.
pub(super) const SHORT_COPY: usize = 1024;

/// What of a copy is one of an exit's works.
const COPY_PER_WORK: usize = COPY_WORK_PER_RED * EXIT_REDS_PER_WORK as usize;

/// What copies of a long reason are made for before anybody is told of the exit.
#[derive(Clone, Copy)]
enum First {
    /// The exiting process itself: so far the reason is in its heap, which goes before it does.
    Own,
    /// The report of an uncaught error.
    Report,
    /// The trace event `exit`.
    Trace,
}

/// The copies of a long reason, one at a time and each in as many turns as it takes. One is handed
/// over in the turn in which it is finished, so none ever waits.
pub(crate) struct LongReason {
    progress: CopyProgress,
    own: bool,
    report: bool,
    trace: bool,
    /// Why nobody is told the reason: there was no room for a copy.
    refused: bool,
}

/// What came of telling one process.
pub(super) enum Told {
    Yes,
    /// There is no such process, or no more.
    Nobody,
    /// It takes another turn.
    Later,
}

impl LongReason {
    /// For a reason that is still in the heap of the process.
    pub(super) fn uncaught(report: bool) -> Box<Self> {
        Box::new(Self { progress: CopyProgress::default(), own: true, report, trace: false, refused: false })
    }

    /// For a reason that the process owns, if it is long. A fragment has all of its term, which
    /// was copied into it.
    pub(super) fn of(reason: &OwnedTerm) -> Option<Box<Self>> {
        (reason.frag.used_words() > SHORT_COPY).then(|| {
            Box::new(Self { progress: CopyProgress::default(), own: false, report: false, trace: false, refused: false })
        })
    }

    pub(super) fn trace(&mut self) {
        self.trace = true;
    }

    fn first(&self) -> Option<First> {
        if self.own {
            Some(First::Own)
        } else if self.report {
            Some(First::Report)
        } else {
            self.trace.then_some(First::Trace)
        }
    }

    /// Goes on with the copy that is being made; `None` if it is not finished.
    fn copy(&mut self, reason: Eterm, budget: &mut usize) -> Option<OwnedTerm> {
        let given = budget.saturating_mul(COPY_PER_WORK).min(COPY_WORK);
        let mut left = given;
        let copied = self.progress.step(reason, &mut left);
        *budget -= (given - left).div_ceil(COPY_PER_WORK).min(*budget);
        match copied {
            Ok((copy, _)) => Some(copy),
            Err(error) => {
                self.refused = !error.is_trap();
                None
            }
        }
    }

    /// Goes on with the copy for process `to`, and hands it over if it is finished.
    pub(super) fn tell(
        &mut self,
        to: u64,
        reason: Eterm,
        budget: &mut usize,
        hand_over: impl FnOnce(&ProcRef, OwnedTerm),
    ) -> Told {
        let Some(cell) = lookup(to) else {
            // It may have ended when a part of its copy was made.
            let gone = self.progress.abort_step(budget, EXIT_BYTES_PER_WORK, || None);
            return if gone { Told::Nobody } else { Told::Later };
        };
        match self.copy(reason, budget) {
            Some(copy) => {
                hand_over(&cell, copy);
                Told::Yes
            }
            None => Told::Later,
        }
    }
}

impl ExitState {
    /// Sees to the copies that come before anybody is told of the exit, and to a reason that nobody is
    /// to be told; whether the process may go on with its exit.
    pub(super) fn prepare_reason(&mut self, p: &mut Process, budget: &mut usize) -> bool {
        loop {
            let Some(long) = &mut self.long else {
                return true;
            };
            // Those of the scope who would be told end too.
            let stopped = p.scope.is_ending();
            if stopped || long.refused {
                if !long.progress.abort_step(budget, EXIT_BYTES_PER_WORK, || None) {
                    return false;
                }
                let said = if stopped { crate::atom!("exited") } else { Eterm::SYSTEM_LIMIT };
                let unsaid = core::mem::replace(&mut self.reason, OwnedTerm::immediate(said));
                self.long = None;
                p.discard_copy(unsaid.frag);
                return p.drain_copy_cleanup(budget);
            }
            let Some(first) = long.first() else {
                return true;
            };
            if *budget == 0 {
                return false;
            }
            let Some(copy) = long.copy(self.reason.term, budget) else {
                continue;
            };
            match first {
                First::Own => {
                    long.own = false;
                    // What goes is only what was put around the terms in the heap.
                    self.reason = copy;
                }
                First::Report => {
                    long.report = false;
                    crate::system_logger::process_error_copied(p, copy);
                }
                First::Trace => {
                    long.trace = false;
                    crate::trace::procs::exited_copied(p, copy);
                }
            }
        }
    }
}

/// `exit/2,3` with a long reason, for a process of this scope.
pub(super) struct ExitCopy {
    to: Eterm,
    kind: ExitKind,
    progress: CopyProgress,
    reason: Option<OwnedTerm>,
    failure: Option<Exc>,
    checkpoint: bool,
}

impl CopyFirst for ExitCopy {
    const BIF: usize = BIF_EXIT_COPY;

    fn failure(&mut self) -> &mut Option<Exc> {
        &mut self.failure
    }

    fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        self.progress.abort_step(budget, bytes_per_work, || self.reason.take().map(|reason| reason.frag))
    }
}

impl ExitCopy {
    fn advance(&mut self, p: &mut Process, reason: Eterm, budget: &mut usize) -> Result<(), Exc> {
        if p.pending_exit.is_some() || p.scope.is_ending() {
            return Err(Exc::trap());
        }
        let Some(cell) = lookup(self.to.pid_id()) else {
            // It ended meanwhile, and is not to be told of anything.
            return if self.abort_step(budget, COPY_BYTES_PER_WORK) { Ok(()) } else { Err(Exc::trap()) };
        };
        if self.reason.is_none() {
            self.reason = Some(self.progress.step(reason, budget)?.0);
        }
        if !self.checkpoint {
            // As for a message: a signal that ends this process comes before what it sends.
            self.checkpoint = true;
            return Err(Exc::trap());
        }
        push_exit(&cell, p.pid(), self.reason.take().expect("copied"), self.kind);
        Ok(())
    }
}

/// Sends the exit signal of `exit/2,3` to local process `to`; whether it is a signal that can be sent.
pub(super) fn send(p: &mut Process, to: Eterm, reason: Eterm, kind: ExitKind) -> Result<bool, Exc> {
    let Some(cell) = lookup(to.pid_id()) else {
        return Ok(!p.scope.is_foreign(to.pid_id()));
    };
    let initial = copy_budget(p);
    if let Some(copy) = OwnedTerm::try_copy_message(reason, initial / 2) {
        charge_short_copy(p, copy.frag.used_words() * 2);
        push_exit(&cell, p.pid(), copy, kind);
        return Ok(true);
    }
    drop(cell);
    let state = ExitCopy { to, kind, progress: CopyProgress::default(), reason: None, failure: None, checkpoint: false };
    advance_copy(p, Box::new(state), initial, |state, p, budget| state.advance(p, reason, budget))?;
    Ok(true)
}

/// Goes on with the call of `exit/2,3` that gave up its turn, if this is one.
#[inline]
pub(crate) fn resume_exit(p: &mut Process, reason: Eterm) -> Option<Result<(), Exc>> {
    p.trap.as_ref()?;
    let state: Box<ExitCopy> = p.take_exit_trap(BIF_EXIT_COPY)?;
    let initial = copy_budget(p);
    Some(advance_copy(p, state, initial, |state, p, budget| state.advance(p, reason, budget)))
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::process::Proc;
    use crate::scope::testing::{body, outcome, owner, started, MB};

    const CELLS: i64 = 100_000;

    fn long_reason() -> OwnedTerm {
        OwnedTerm::build_with_capacity(2 * CELLS as usize, |frag| {
            (0..CELLS).fold(Eterm::NIL, |tail, n| heap::make_cons(frag, Eterm::small(n), tail))
        })
    }

    fn is_long_reason(reason: Eterm) -> bool {
        reason.list_iter().map(|n| n.as_small().unwrap()).eq((0..CELLS).rev())
    }

    fn held(p: &Process) -> i64 {
        p.scope.account().live_allocations().0
    }

    /// Runs `f` as the only process of a scope that gets a turn before `f` returns.
    fn in_a_scope(ends: &'static str, f: impl FnOnce(&mut Proc) + Send + 'static) {
        owner(move |outer| {
            let (entered, scope) = started(outer, 64 * MB, body(f), Eterm::NIL);
            let said = outcome(outer, &entered, &scope);
            assert!(said.starts_with(ends), "{said}");
            assert_eq!(scope.account().used(), 0);
        });
    }

    fn cell(pid: Eterm) -> ProcRef {
        lookup(pid.pid_id()).unwrap()
    }

    /// A process that has not run, and is in no queue before it is finalized.
    fn idle(h: &mut Proc) -> ProcRef {
        make_process(body(|_| unreachable!("it ends first")), &SpawnOpts::default(), Some(h.process())).0
    }

    /// Links `pid` with `of`, or lets it monitor that, without a signal.
    fn watch(pid: Eterm, of: &ProcRef, link: bool) -> u64 {
        let (watcher, watched) = (cell(pid), Eterm::from_pid(of.sh.id));
        let (p, q) = unsafe { (watcher.proc_mut(), of.proc_mut()) };
        let ref_id = new_ref_id();
        if link {
            assert!(p.add_link(watched, None) && q.add_link(pid, None));
        } else {
            let tag = crate::atom!("DOWN");
            p.monitors.push(MonEntry::Out { ref_id, target: watched, registered_name: None, tag, priority: false });
            q.monitors.push(MonEntry::In { ref_id, watcher: pid, priority: false });
        }
        ref_id
    }

    /// Goes on with the exit of `cell` by hand, one work at a time, until `enough`; how many
    /// that took.
    fn step_until(cell: &ProcRef, mut enough: impl FnMut(&ExitState) -> bool) -> usize {
        let p = unsafe { cell.proc_mut() };
        let mut state = p.exit_state.take().unwrap();
        for steps in 0..100_000 {
            if enough(&state) {
                p.exit_state = Some(state);
                return steps;
            }
            assert!(!state.step(&cell.sh, p, &mut 1), "it was to stop before");
        }
        panic!("it does not get there");
    }

    /// Three processes that are linked with one that ends, or monitor it; the second one has been told, and
    /// a part of the copy for the third is made. What was held before that part.
    fn third_half_told(h: &mut Proc, links: [bool; 3]) -> (ProcRef, [ProcRef; 3], i64) {
        let opts = || SpawnOpts { trap_exit: true, ..SpawnOpts::default() };
        let watchers = links.map(|_| h.spawn_opt(|h| {
            // Who was told has the whole reason, and who was not has nothing.
            while let Some(message) = h.receive_any(Some(std::time::Duration::ZERO)) {
                assert!(is_long_reason(*message.tuple_elems().last().unwrap()));
            }
        }, opts()));
        let ending = idle(h);
        for (pid, link) in watchers.into_iter().zip(links) {
            watch(pid, &ending, link);
        }
        let watchers = watchers.map(cell);
        finalize(ending.clone(), long_reason(), 0);
        let mut before = 0;
        step_until(&ending, |state| {
            let copying = state.long.as_ref().is_some_and(|long| long.progress.is_copying());
            if !copying {
                before = held(h.process());
            }
            copying && watchers[1].sh.inbound.pending() == 1 && held(h.process()) > before
        });
        assert_eq!(watchers.each_ref().map(|to| to.sh.inbound.pending()), [1, 1, 0]);
        (ending, watchers, before)
    }

    #[test]
    fn who_ends_before_its_copy_is_whole_is_told_nothing() {
        for links in [[true; 3], [false; 3]] {
            in_a_scope("{returned,", move |h| {
                let (ending, watchers, before) = third_half_told(h, links);
                watchers[2].sh.alive.store(false, Ordering::SeqCst);
                step_until(&ending, |state| [state.link, state.monitor][usize::from(!links[2])] == 3);
                assert_eq!(watchers[2].sh.inbound.pending(), 0);
                assert_eq!(held(h.process()), before, "the part is given back");
                watchers[2].sh.alive.store(true, Ordering::SeqCst);
            });
        }
    }

    #[test]
    fn a_scope_that_stops_gives_back_the_half_made_copy() {
        for links in [[true; 3], [false; 3]] {
            in_a_scope("{stopped,", move |h| {
                let (ending, watchers, before) = third_half_told(h, links);
                h.process().scope.island().stop();
                let steps = step_until(&ending, |state| {
                    state.long.is_none() && unsafe { ending.proc_mut() }.copy_cleanup.is_empty()
                });
                // Nor is there the reason that the process itself had.
                assert!(steps <= 2 * 16 * CELLS as usize / EXIT_BYTES_PER_WORK + 16, "{steps}");
                assert!(held(h.process()) <= before - 16 * CELLS);
                assert_eq!(watchers[2].sh.inbound.pending(), 0);
            });
        }
    }

    #[test]
    fn who_unlinks_or_demonitors_meanwhile_gets_no_message() {
        for link in [true, false] {
            in_a_scope("{returned,", move |h| {
                let (ending, watchers, _) = third_half_told(h, [link; 3]);
                let p = unsafe { watchers[2].proc_mut() };
                if link {
                    p.remove_link(Eterm::from_pid(ending.sh.id)).unwrap();
                } else {
                    let ref_id = p.monitors.iter().find_map(|m| match m {
                        MonEntry::Out { ref_id, .. } => Some(*ref_id),
                        MonEntry::In { .. } => None,
                    });
                    remove_monitor(p, ref_id.unwrap()).unwrap();
                }
                step_until(&ending, |state| [state.link, state.monitor][usize::from(!link)] == 3);
                fetch_signals(p);
                assert!(p.mbox.is_empty() && p.pending_exit.is_none());
                assert_eq!(p.copy_cleanup.len(), 1, "it goes in turns");
            });
        }
    }

    /// The reason of an uncaught error stays in the heap of the process until it is copied: for the
    /// process, the report, the trace event and who monitors it.
    #[test]
    fn a_long_uncaught_reason_is_told_to_everybody() {
        in_a_scope("{returned,", |h| {
            let me = h.pid();
            assert!(h.register(crate::atom!("logger")));
            let ending = idle(h);
            watch(me, &ending, false);
            ending.sh.trace.set(crate::trace::procs::PROCS, me);
            let p = unsafe { ending.proc_mut() };
            let OwnedTerm { term, frag } = long_reason();
            p.attach_frag(frag);
            p.ctx.exc_class = abi::EXC_ERROR;
            p.ctx.exc_reason = term.0;
            let (reason, copied) = crate::exports::uncaught_exit_reason(p, SHORT_COPY);
            assert!(!copied && reason.term.tuple_elems()[0] == term);
            let state = begin_exit(&ending, reason, Some(LongReason::uncaught(true)));
            finalize_with(ending.clone(), state, 0);
            let mut messages = (0..3).map(|_| h.receive_any(None).unwrap()).map(|m| m.tuple_elems().to_vec());
            let of = |t: Eterm| is_long_reason(t.tuple_elems()[0]) && t.tuple_elems()[1].is_nil();
            let report = messages.next().unwrap();
            assert_eq!(report[..2], [crate::atom!("log"), crate::atom!("error")]);
            assert!(of(report[3].list_iter().nth(1).unwrap()));
            let trace = messages.next().unwrap();
            assert_eq!(trace[..3], [crate::atom!("trace"), Eterm::from_pid(ending.sh.id), crate::atom!("exit")]);
            assert!(of(trace[3]));
            assert!(of(messages.next().unwrap()[4]));
        });
    }

    /// What `exit/2` does with a long reason, given `to`, after its first turns.
    fn half_sent(h: &mut Proc, sender: &ProcRef, to: Eterm) -> (Eterm, i64) {
        let p = unsafe { sender.proc_mut() };
        let OwnedTerm { term, frag } = long_reason();
        p.attach_frag(frag);
        let before = held(h.process());
        p.ctx.reds_left = 200;
        assert_eq!(send_exit_signal(p, to, term, false, true), Err(Exc::trap()));
        assert!(held(h.process()) > before);
        (term, before)
    }

    #[test]
    fn an_exit_signal_is_sent_once_its_reason_is_whole() {
        in_a_scope("{returned,", |h| {
            let to = h.spawn_opt(|h| {
                let message = h.receive_any(None).unwrap();
                assert!(is_long_reason(message.tuple_elems()[2]));
            }, SpawnOpts { trap_exit: true, ..SpawnOpts::default() });
            let sender = idle(h);
            let (reason, _) = half_sent(h, &sender, to);
            let p = unsafe { sender.proc_mut() };
            loop {
                assert_eq!(cell(to).sh.inbound.pending(), 0);
                p.ctx.reds_left = 200;
                match resume_exit(p, reason).unwrap() {
                    Err(error) => assert!(error.is_trap()),
                    Ok(()) => break,
                }
            }
            assert_eq!(cell(to).sh.inbound.pending(), 1);
            assert!(resume_exit(p, reason).is_none());
            finalize(sender, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
        });
    }

    #[test]
    fn an_exit_signal_given_up_half_way_leaves_nothing() {
        for sender_ends in [true, false] {
            in_a_scope("{returned,", move |h| {
                let to = h.spawn(|_| {});
                let sender = idle(h);
                let (reason, before) = half_sent(h, &sender, to);
                let p = unsafe { sender.proc_mut() };
                if sender_ends {
                    finalize(sender.clone(), OwnedTerm::immediate(Eterm::KILLED), 0);
                    step_until(&sender, |state| state.unfinished.is_none());
                    // Its continuation and the state of its exit are no part of what is compared.
                    assert!(held(h.process()) < before + 4096);
                } else {
                    let target = cell(to);
                    target.sh.alive.store(false, Ordering::SeqCst);
                    while resume_exit(p, reason).unwrap().is_err_and(|error| error.is_trap()) {
                        p.ctx.reds_left = 200;
                    }
                    assert_eq!(held(h.process()), before);
                    target.sh.alive.store(true, Ordering::SeqCst);
                    finalize(sender, OwnedTerm::immediate(Eterm::NORMAL), EXIT_WORK_AT_ONCE);
                }
                assert_eq!(cell(to).sh.inbound.pending(), 0);
            });
        }
    }
}
