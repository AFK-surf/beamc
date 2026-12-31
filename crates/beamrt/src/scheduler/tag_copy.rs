//! The tag of a monitor (`{tag, Tag}`) that is too large to be copied when the `'DOWN'` comes. The
//! watcher has its own copy from the start ([`MonitorList::keep_tag`]), which the `'DOWN'` takes over.
//!
//! [`MonitorList::keep_tag`]: crate::process::MonitorList::keep_tag

use super::copy::{advance_copy, CopyFirst};
use super::*;
use crate::bif::{Exc, BIF_TAG_COPY};
use crate::bif_apps::MonitorOptions;

pub(crate) fn is_long(term: &OwnedTerm) -> bool {
    term.frag.used_words() > SHORT_COPY
}

#[inline]
pub(crate) fn is_long_term(term: Eterm) -> bool {
    !term.is_immed() && heap::copy_words_bounded(term, SHORT_COPY).is_none()
}

/// `monitor/3` with a long tag.
pub(super) struct TagCopy {
    /// The process, port or name; none for the time offset.
    target: Option<Eterm>,
    options: MonitorOptions,
    progress: CopyProgress,
    tag: Option<OwnedTerm>,
    failure: Option<Exc>,
}

impl CopyFirst for TagCopy {
    const BIF: usize = BIF_TAG_COPY;

    fn failure(&mut self) -> &mut Option<Exc> {
        &mut self.failure
    }

    fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        self.progress.abort_step(budget, bytes_per_work, || self.tag.take().map(|tag| tag.frag))
    }
}

impl TagCopy {
    fn advance(&mut self, p: &mut Process, budget: &mut usize) -> Result<Eterm, Exc> {
        if p.pending_exit.is_some() || p.scope.is_ending() {
            return Err(Exc::trap());
        }
        if self.tag.is_none() {
            let tag = self.options.tag.expect("it is copied");
            self.tag = Some(self.progress.step(tag, budget)?.0);
            // As for a message: a signal that ends this process comes before what others see.
            return Err(Exc::trap());
        }
        self.options.tag = Some(LONG_TAG);
        let reference = set_up(p, self.target, &self.options);
        p.monitors.keep_tag(reference.word(0), self.tag.take().expect("copied"));
        Ok(reference)
    }
}

#[inline(always)]
fn set_up(p: &mut Process, target: Option<Eterm>, options: &MonitorOptions) -> Eterm {
    let MonitorOptions { alias, tag, priority } = *options;
    let reference = match target {
        Some(target) => monitor_tagged(p, target, tag, priority),
        None => monitor_time_offset(p, tag, priority),
    };
    if let Some(mode) = alias {
        install_monitor_alias(p, reference.word(0), mode, priority);
    }
    reference
}

/// `monitor/3` once its options are read; without a `target`, of the time offset.
#[inline]
pub(crate) fn monitor_with(p: &mut Process, target: Option<Eterm>, options: MonitorOptions) -> Result<Eterm, Exc> {
    if options.tag.is_some_and(is_long_term) {
        return monitor_long(p, target, options);
    }
    Ok(set_up(p, target, &options))
}

#[cold]
fn monitor_long(p: &mut Process, target: Option<Eterm>, options: MonitorOptions) -> Result<Eterm, Exc> {
    let state = TagCopy { target, options, progress: CopyProgress::default(), tag: None, failure: None };
    let initial = copy_budget(p);
    advance_copy(p, Box::new(state), initial, TagCopy::advance)
}

/// Goes on with the call of `monitor/3` that gave up its turn for its tag, if this is one.
#[inline]
pub(crate) fn resume_monitor(p: &mut Process) -> Option<Result<Eterm, Exc>> {
    p.trap.as_ref()?;
    let state: Box<TagCopy> = p.take_exit_trap(BIF_TAG_COPY)?;
    let initial = copy_budget(p);
    Some(advance_copy(p, state, initial, TagCopy::advance))
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::process::Proc;
    use crate::scope::testing::{body, outcome, owner, started, MB};

    const CELLS: i64 = 100_000;
    /// What a long tag takes at least.
    const BYTES: i64 = 16 * CELLS;

    /// On the heap of `p`.
    fn long_tag(p: &mut Process) -> Eterm {
        let tag = OwnedTerm::build_with_capacity(2 * CELLS as usize, |frag| {
            (0..CELLS).fold(Eterm::NIL, |tail, n| heap::make_cons(frag, Eterm::small(n), tail))
        });
        p.attach_frag(tag.frag);
        tag.term
    }

    fn is_long_tag(tag: Eterm) -> bool {
        tag.list_iter().map(|n| n.as_small().unwrap()).eq((0..CELLS).rev())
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

    /// A process that has not run, and is in no queue before it is finalized.
    fn idle(h: &mut Proc) -> ProcRef {
        make_process(body(|_| unreachable!("it ends first")), &SpawnOpts::default(), Some(h.process())).0
    }

    fn options(p: &mut Process, tag: Eterm) -> Eterm {
        let tag = heap::make_tuple(p, &[crate::atom!("tag"), tag]);
        heap::make_list(p, &[tag])
    }

    /// Calls `call` until it has its answer, in turns of so little; how many it took.
    fn in_turns(p: &mut Process, mut call: impl FnMut(&mut Process) -> Result<Eterm, Exc>) -> (Eterm, usize) {
        for turns in 1.. {
            p.ctx.reds_left = 200;
            match call(p) {
                Ok(answer) => return (answer, turns),
                Err(error) => assert!(error.is_trap()),
            }
            assert!(p.monitors.is_empty(), "nothing is there before the tag is whole");
        }
        unreachable!()
    }

    fn monitor(p: &mut Process, target: Eterm, tag: Eterm) -> Eterm {
        let args = [crate::atom!("process"), target, options(p, tag)];
        let (reference, turns) = in_turns(p, |p| crate::bif_apps::monitor3(p, &args));
        assert!(turns > 10, "{turns}");
        reference
    }

    #[test]
    fn a_down_takes_over_the_long_tag() {
        in_a_scope("{returned,", |h| {
            let target = h.spawn(|h| { h.receive_any(None); });
            let p = h.process();
            let tag = long_tag(p);
            let reference = monitor(p, target, tag);
            let before = held(p);
            let down = Signal::MonitorDown { ref_id: reference.word(0), reason: OwnedTerm::immediate(Eterm::NORMAL) };
            push_signal(&lookup(p.id).unwrap(), down, false);
            fetch_signals(p);
            assert!(held(p) < before + 4096, "it is not copied once more");
            assert!(p.monitors.is_empty());
            let message = p.mbox.peek().unwrap();
            assert!(is_long_tag(message.tuple_elems()[0]));
            assert!(crate::term::eq(message.tuple_elems()[1], reference));
            // What was the message is a part of the heap now, and stays whole in a collection.
            let message = h.receive_any(None).unwrap();
            h.set_x(0, message);
            h.gc(true);
            assert!(is_long_tag(h.x(0).tuple_elems()[0]));
            h.send(target, Eterm::OK);
        });
    }

    #[test]
    fn a_removed_monitor_gives_back_its_long_tag_in_turns() {
        in_a_scope("{returned,", |h| {
            let target = h.spawn(|h| { h.receive_any(None); });
            let p = h.process();
            let tag = long_tag(p);
            let before = held(p);
            let reference = monitor(p, target, tag);
            assert!(held(p) >= before + BYTES);
            assert!(demonitor(p, reference) && p.monitors.is_empty());
            assert_eq!(p.copy_cleanup.len(), 1);
            assert!(!p.drain_copy_cleanup(&mut 1), "it takes more than one work");
            assert!(p.drain_copy_cleanup(&mut 100_000));
            assert!(held(p) < before + 4096);
            h.send(target, Eterm::OK);
        });
    }

    /// Whoever ends when the tag is half copied, or with a monitor that has one.
    #[test]
    fn who_ends_gives_back_its_long_tags() {
        for (whole, stopped) in [(false, false), (false, true), (true, false), (true, true)] {
            in_a_scope(if stopped { "{stopped," } else { "{returned," }, move |h| {
                let target = h.spawn(|_| {});
                let watcher = idle(h);
                let p = unsafe { watcher.proc_mut() };
                let tag = long_tag(p);
                let before = held(p);
                if whole {
                    monitor(p, target, tag);
                } else {
                    let args = [crate::atom!("process"), target, options(p, tag)];
                    p.ctx.reds_left = 200;
                    assert_eq!(crate::bif_apps::monitor3(p, &args), Err(Exc::trap()));
                    assert!(p.monitors.is_empty());
                    assert_eq!(lookup(target.pid_id()).unwrap().sh.inbound.pending(), 0);
                }
                assert!(held(p) > before);
                if stopped {
                    p.scope.island().stop();
                }
                finalize(watcher.clone(), OwnedTerm::immediate(Eterm::KILLED), 0);
                let mut state = p.exit_state.take().unwrap();
                for steps in 0.. {
                    if state.unfinished.is_none() && state.monitor == p.monitors.len() && p.copy_cleanup.is_empty() {
                        break;
                    }
                    assert!(steps < 1000, "one work gives back 16 KiB");
                    assert!(!state.step(&watcher.sh, p, &mut 1));
                }
                assert!(held(p) < before + 4096);
                p.exit_state = Some(state);
            });
        }
    }

    #[test]
    fn a_spawn_copies_the_long_tag_of_its_monitor_first() {
        in_a_scope("{returned,", |h| {
            let p = h.process();
            let tag = long_tag(p);
            let monitor = options(p, tag);
            let monitor = heap::make_tuple(p, &[crate::atom!("monitor"), monitor]);
            let monitor = heap::make_list(p, &[monitor]);
            let [m, f] = [crate::atom!("erlang"), crate::atom!("process")];
            let args = [m, f, Eterm::NIL, monitor];
            let processes = |p: &Process| p.scope.shards().iter().map(|shard| shard.read().unwrap().len()).sum::<usize>();
            let before = processes(p);
            let (answer, turns) = in_turns(p, |p| {
                assert_eq!(processes(p), before);
                crate::exports::b_spawn_opt(p, &args)
            });
            assert!(turns > 10, "{turns}");
            let &[_, reference] = answer.tuple_elems() else { panic!("{answer}") };
            assert!(is_long_tag(p.monitors.tag(reference.word(0), LONG_TAG)));
            demonitor(p, reference);
        });
    }
}
