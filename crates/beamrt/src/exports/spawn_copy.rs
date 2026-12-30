//! Local spawn preparation. None of these phases shares a child process.

use super::*;
use crate::heap::OwnedTerm;
use crate::process::LONG_TAG;
use crate::scheduler::{CopyProgress, PreparedSpawn, SpawnArgument, Spawned};

#[derive(Clone, Copy)]
pub(super) struct Request {
    pub(super) tag: Eterm,
    pub(super) on_success: bool,
    pub(super) on_error: bool,
    pub(super) badopt: bool,
    pub(super) proper_options: bool,
    pub(super) internal: bool,
}

enum Target {
    Fun(Eterm),
    Mfa { module: Eterm, function: Eterm, list: Eterm, rest: Eterm, arity: u32 },
    Ready(Eterm),
    Invalid,
}

impl Target {
    fn new(args: &[Eterm]) -> Self {
        match *args {
            [fun] if fun_arity_of(fun) == Some(0) => Self::Fun(fun),
            [module, function, list] if module.is_atom() && function.is_atom() => {
                Self::Mfa { module, function, list, rest: list, arity: 0 }
            }
            _ => Self::Invalid,
        }
    }

    fn step(&mut self, p: &mut Process, opts: &mut SpawnOpts, budget: &mut usize) -> Result<Eterm, Exc> {
        match self {
            Self::Ready(term) => Ok(*term),
            Self::Invalid => Err(Exc::badarg()),
            Self::Fun(fun) => {
                opts.initial_call = Some((crate::atom!("erlang"), crate::atom!("apply"), 2));
                Ok(*fun)
            }
            Self::Mfa { module, function, list, rest, arity } => {
                while rest.is_cons() && *budget != 0 {
                    *rest = rest.tail();
                    *arity = arity.checked_add(1).ok_or_else(Exc::system_limit)?;
                    *budget -= 1;
                }
                if rest.is_cons() {
                    return Err(Exc::trap());
                }
                if !rest.is_nil() {
                    return Err(Exc::badarg());
                }
                opts.initial_call = Some((*module, *function, *arity));
                Ok(heap::make_tuple(p, &[*module, *function, *list]))
            }
        }
    }
}

pub(super) enum SpawnResult {
    Child(Spawned),
    Value(Eterm),
}

impl SpawnResult {
    pub(super) fn child(self) -> Spawned {
        let Self::Child(child) = self else { unreachable!("plain spawn produces a child") };
        child
    }

    pub(super) fn value(self) -> Eterm {
        match self {
            Self::Value(term) => term,
            Self::Child(child) => child.monitor.expect("spawn request receives a reference"),
        }
    }
}

#[derive(Clone, Copy)]
enum Phase {
    Target,
    Stack,
    Argument,
    Trace,
    Tag,
    Reply,
    Publish,
}

/// An unpublished stack reservation needs the same pool return as a process.
#[derive(Default)]
struct ReservedStack(Option<crate::asm_ctx::Stack>);

impl Drop for ReservedStack {
    fn drop(&mut self) {
        if let Some(stack) = self.0.take() {
            crate::asm_ctx::free_stack(stack);
        }
    }
}

pub(crate) struct SpawnCopy {
    opts: SpawnOpts,
    target: Target,
    entry: usize,
    copy_target: bool,
    request: Option<Request>,
    error_reply: Option<Eterm>,
    phase: Phase,
    progress: CopyProgress,
    arg: Option<SpawnArgument>,
    stack: ReservedStack,
    traces: [Option<OwnedTerm>; 2],
    trace_index: usize,
    long_tag: Option<OwnedTerm>,
    reply: Option<OwnedTerm>,
    suspended: bool,
    checked_commit: bool,
    failure: Option<Exc>,
}

impl SpawnCopy {
    fn new(args: &[Eterm], mut opts: SpawnOpts, request: Option<Request>, copy_target: bool) -> Self {
        opts.stack_reserve = opts.stack_reserve.max(COMPILED_STACK_RESERVE);
        let entry = if copy_target { apply_entry as *const () as usize } else { exit_noconnection_entry as *const () as usize };
        Self {
            opts,
            target: Target::new(args),
            entry,
            copy_target,
            request,
            error_reply: None,
            phase: Phase::Target,
            progress: CopyProgress::default(),
            arg: None,
            stack: ReservedStack::default(),
            traces: [None, None],
            trace_index: 0,
            long_tag: None,
            reply: None,
            suspended: false,
            checked_commit: false,
            failure: None,
        }
    }

    pub(crate) fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        self.progress.abort_step(budget, bytes_per_work, || {
            self.reply.take().or_else(|| self.long_tag.take()).map(|tag| tag.frag)
                .or_else(|| self.traces.iter_mut().find_map(Option::take).map(|trace| trace.frag))
                .or_else(|| self.arg.take().and_then(SpawnArgument::take_fragment))
        })
    }

    fn copy_part(&mut self, part: Eterm, direct: bool, budget: &mut usize) -> Result<SpawnArgument, Exc> {
        if !self.progress.is_copying() {
            if let Some(words) = heap::copy_words_bounded(part, *budget / 2) {
                *budget -= 2 * words;
                return if direct {
                    Ok(SpawnArgument::Direct(part, words))
                } else {
                    Ok(SpawnArgument::Owned(OwnedTerm::copy_sized(part, words), 0))
                };
            }
        }
        let (term, binaries) = self.progress.step(part, budget)?;
        Ok(SpawnArgument::Owned(term, binaries))
    }

    fn prepare(&mut self, p: &mut Process, budget: &mut usize) -> Result<Option<SpawnResult>, Exc> {
        loop {
            if p.pending_exit.is_some() || p.scope.is_ending() {
                return Err(Exc::trap());
            }
            match self.phase {
                Phase::Target => {
                    let target = match self.target.step(p, &mut self.opts, budget) {
                        Ok(target) => target,
                        Err(exc) if exc.class != bif::EXC_TRAP && self.request.is_some_and(|r| r.internal) => {
                            return Ok(Some(SpawnResult::Value(exc.reason)));
                        }
                        Err(exc) => return Err(exc),
                    };
                    self.target = Target::Ready(target);
                    if let Some(request) = self.request {
                        if !request.proper_options {
                            return if request.internal {
                                Ok(Some(SpawnResult::Value(crate::atom!("badopt"))))
                            } else {
                                Err(Exc::badarg())
                            };
                        }
                        if request.badopt {
                            self.error_reply = Some(crate::atom!("badopt"));
                            self.phase = Phase::Reply;
                            continue;
                        }
                    }
                    self.phase = Phase::Stack;
                }
                Phase::Stack => {
                    self.stack.0 = scheduler::spawn_stack(&self.opts, Some(p));
                    if self.stack.0.is_none() {
                        if self.request.is_none() {
                            return Err(Exc::system_limit());
                        }
                        self.error_reply = Some(crate::atom!("system_limit"));
                        self.phase = Phase::Reply;
                    } else {
                        self.phase = if self.copy_target { Phase::Argument } else { Phase::Tag };
                    }
                }
                Phase::Argument => {
                    let Target::Ready(target) = self.target else { unreachable!() };
                    self.arg = Some(self.copy_part(target, true, budget)?);
                    self.phase = Phase::Trace;
                }
                Phase::Trace => {
                    if matches!(&self.arg, Some(SpawnArgument::Owned(..))) {
                        let traces = crate::trace::procs::prepare_spawn_events(p);
                        // Copy from the original caller's term. The prepared child term may
                        // contain pointers into private storage under this same continuation.
                        let Target::Ready(source) = self.target else { unreachable!() };
                        while self.trace_index < self.traces.len() {
                            let index = self.trace_index;
                            if self.progress.is_copying() || (traces[index] && self.traces[index].is_none()) {
                                let SpawnArgument::Owned(data, _) = self.copy_part(source, false, budget)? else {
                                    unreachable!();
                                };
                                self.traces[index] = Some(data);
                            }
                            self.trace_index += 1;
                        }
                    }
                    self.phase = Phase::Tag;
                }
                Phase::Tag => {
                    if let Some(tag) = self.opts.monitor_tag.filter(|_| self.long_tag.is_none()) {
                        if self.progress.is_copying() || scheduler::is_long_term(tag) {
                            self.long_tag = Some(self.progress.step(tag, budget)?.0);
                            self.opts.monitor_tag = Some(LONG_TAG);
                        }
                    }
                    self.phase = Phase::Reply;
                }
                Phase::Reply => {
                    if let Some(request) = self.request {
                        let reply = if self.error_reply.is_some() { request.on_error } else { request.on_success };
                        if reply && self.reply.is_none() {
                            let SpawnArgument::Owned(tag, _) = self.copy_part(request.tag, false, budget)? else {
                                unreachable!();
                            };
                            self.reply = Some(tag);
                        }
                    }
                    self.phase = Phase::Publish;
                }
                Phase::Publish => {
                    if matches!(&self.arg, Some(SpawnArgument::Owned(..))) {
                        let wanted = crate::trace::procs::prepare_spawn_events(p);
                        if let Some(index) = wanted.into_iter().zip(&self.traces).position(|(want, trace)| want && trace.is_none()) {
                            self.trace_index = index;
                            self.phase = Phase::Trace;
                            self.checked_commit = false;
                            continue;
                        }
                    }
                    if self.suspended && !self.checked_commit {
                        self.checked_commit = true;
                        return Err(Exc::trap());
                    }
                    return Ok(None);
                }
            }
        }
    }

    fn publish(mut self, p: &mut Process) -> SpawnResult {
        if let Some(error) = self.error_reply {
            let reference = heap::make_ref(p, scheduler::new_ref_id(), 0);
            if let Some(tag) = self.reply.take() {
                scheduler::send_spawn_reply_copied(p, tag, reference, Err(error));
            }
            return SpawnResult::Value(reference);
        }
        let prepared = PreparedSpawn {
            stack: self.stack.0.take().unwrap(),
            arg: self.arg.take(),
            traces: self.traces,
            reply: self.reply.take(),
            long_tag: self.long_tag.take(),
        };
        SpawnResult::Child(scheduler::publish_spawn(self.entry, self.opts, p, prepared, self.request.is_some()))
    }
}

fn run(p: &mut Process, state: SpawnCopy) -> Result<SpawnResult, Exc> {
    let initial = scheduler::copy_budget(p);
    run_budget(p, state, initial, initial)
}

fn run_budget(
    p: &mut Process,
    mut state: SpawnCopy,
    initial: usize,
    mut left: usize,
) -> Result<SpawnResult, Exc> {
    let mut result = state.failure.map_or_else(|| state.prepare(p, &mut left), Err);
    if matches!(result, Ok(None)) && (p.scope.is_ending() || p.pending_exit.is_some()) {
        result = Err(Exc::trap());
    }
    let result = match result {
        Err(error) if !error.is_trap() && p.scope.is_ending() => Err(Exc::trap()),
        Err(error) if !error.is_trap() && !state.abort_step(&mut left, scheduler::COPY_BYTES_PER_WORK) => {
            state.failure = Some(error);
            Err(Exc::trap())
        }
        other => other,
    };
    if state.suspended || result.as_ref().is_err_and(|error| error.class == bif::EXC_TRAP) {
        scheduler::charge_copy(p, initial, left);
    } else {
        scheduler::charge_short_copy(p, initial - left);
    }
    match result {
        Ok(Some(value)) => Ok(value),
        Ok(None) => Ok(state.publish(p)),
        Err(error) if error.class == bif::EXC_TRAP => {
            state.suspended = true;
            Err(bif::set_trap(p, bif::BIF_SPAWN_COPY, state))
        }
        Err(error) => Err(error),
    }
}

pub(super) fn resume(p: &mut Process) -> Option<Result<SpawnResult, Exc>> {
    p.take_exit_trap::<SpawnCopy>(bif::BIF_SPAWN_COPY).map(|state| run(p, *state))
}

pub(super) fn start(
    p: &mut Process,
    args: &[Eterm],
    opts: SpawnOpts,
    request: Option<Request>,
    copy_target: bool,
) -> Result<SpawnResult, Exc> {
    if request.is_some() {
        return run(p, SpawnCopy::new(args, opts, request, copy_target));
    }
    start_plain(p, args, opts, copy_target)
}

fn start_plain(
    p: &mut Process,
    args: &[Eterm],
    mut opts: SpawnOpts,
    copy_target: bool,
) -> Result<SpawnResult, Exc> {
    opts.stack_reserve = opts.stack_reserve.max(COMPILED_STACK_RESERVE);
    let mut target = Target::new(args);
    let initial = scheduler::copy_budget(p);
    let mut left = initial;
    match target.step(p, &mut opts, &mut left) {
        Ok(term) => {
            let long_tag = opts.monitor_tag.is_some_and(scheduler::is_long_term);
            if !copy_target && !long_tag {
                scheduler::charge_short_copy(p, initial - left);
                return scheduler::spawn_short(exit_noconnection_entry as *const () as usize, None, opts, p)
                    .map(SpawnResult::Child).ok_or_else(Exc::system_limit);
            }
            let words = heap::copy_words_bounded(term, left / 2);
            if let Some(words) = words.filter(|_| !long_tag) {
                scheduler::charge_short_copy(p, initial - left + 2 * words);
                return scheduler::spawn_short(apply_entry as *const () as usize, Some((term, words)), opts, p)
                    .map(SpawnResult::Child).ok_or_else(Exc::system_limit);
            }
            let mut state = SpawnCopy::new(&[], opts, None, copy_target);
            state.target = Target::Ready(term);
            state.phase = Phase::Stack;
            if copy_target && words.is_none() {
                state.progress.start(term);
            }
            run_budget(p, state, initial, left)
        }
        Err(error) if error.class == bif::EXC_TRAP => {
            let mut state = SpawnCopy::new(&[], opts, None, copy_target);
            state.target = target;
            run_budget(p, state, initial, left)
        }
        Err(error) => Err(error),
    }
}

pub(super) fn failed_request(p: &mut Process, request: Request, reason: Eterm) -> Result<Eterm, Exc> {
    let mut state = SpawnCopy::new(&[], SpawnOpts::default(), Some(request), false);
    state.phase = Phase::Reply;
    state.error_reply = Some(reason);
    run(p, state).map(SpawnResult::value)
}
