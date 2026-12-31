//! Copying done on behalf of a process before it publishes a signal or a child.

use super::*;
use crate::bif::{BifResult, Exc, BIF_SEND_COPY, BIF_TIMER_COPY};
use heap::copy::{CopyStep, TermCopy};

/// Bound independently of the remaining reductions: a stop can arrive at any
/// instruction inside a slice. Count visits and written words in the same unit.
pub(super) const COPY_WORK: usize = 32 * 1024;
pub(crate) const COPY_WORK_PER_RED: usize = 16;
pub(crate) const COPY_BYTES_PER_WORK: usize = 64;

pub(crate) fn copy_budget(p: &Process) -> usize {
    work_of(p.ctx.reds_left)
}

pub(crate) fn charge_copy(p: &mut Process, initial: usize, left: usize) {
    p.ctx.reds_left -= (initial - left).div_ceil(COPY_WORK_PER_RED) as i64;
}

/// `run` has the work of a turn, of which it leaves what it does not need.
pub(crate) fn with_copy_budget<T>(p: &mut Process, run: impl FnOnce(&mut Process, &mut usize) -> T) -> T {
    let most = copy_budget(p);
    let mut budget = most;
    let result = run(p, &mut budget);
    charge_copy(p, most, budget);
    result
}

/// The work of a turn of `quantum` reductions, and the reductions of so much work.
pub(super) fn work_of(quantum: i64) -> usize {
    (quantum.max(1) as usize).saturating_mul(COPY_WORK_PER_RED).min(COPY_WORK)
}

pub(super) fn reductions_of(work: usize) -> u64 {
    work.div_ceil(COPY_WORK_PER_RED).max(1) as u64
}

pub(crate) fn charge_short_copy(p: &mut Process, work: usize) {
    p.ctx.reds_left -= (work / COPY_WORK_PER_RED) as i64;
}

impl Process {
    /// A commit may discover that a prepared fragment has nowhere to go. In
    /// particular a tracer can disappear while its event is being constructed.
    pub(crate) fn discard_copy(&mut self, frag: HeapFrag) {
        if !frag.is_empty() {
            self.copy_cleanup.push(heap::FragmentCleanup::new(frag));
            self.pending_work |= WORK_COPY_CLEANUP;
        }
    }

    /// [`Self::discard_copy`] for what is mostly small, which is given back at once.
    #[inline]
    pub(crate) fn drop_copy(&mut self, frag: HeapFrag) {
        if !frag.small_drop() {
            self.discard_copy(frag);
        }
    }

    pub(super) fn drain_copy_cleanup(&mut self, budget: &mut usize) -> bool {
        while let Some(frag) = self.copy_cleanup.last_mut() {
            if *budget == 0 {
                return false;
            }
            if !frag.run(budget, EXIT_BYTES_PER_WORK) {
                return false;
            }
            self.copy_cleanup.pop();
        }
        self.copy_cleanup = Vec::new();
        while self.dict.has_old() {
            if *budget == 0 {
                return false;
            }
            self.dict.release_old_step(budget, EXIT_BYTES_PER_WORK);
        }
        self.pending_work &= !WORK_COPY_CLEANUP;
        true
    }
}

/// An operation may prepare several terms before publishing them. Only the current
/// root needs a cursor, and only the current fragment being discarded needs a cleanup.
#[derive(Default)]
pub(crate) struct CopyProgress {
    cursor: Option<TermCopy>,
    discard: Option<heap::FragmentCleanup>,
}

impl CopyProgress {
    pub(crate) fn is_copying(&self) -> bool {
        self.cursor.is_some()
    }

    pub(crate) fn start(&mut self, term: Eterm) {
        debug_assert!(self.cursor.is_none());
        self.cursor = Some(unsafe { TermCopy::new(term, false) });
    }

    /// The caller keeps the original term and its heap alive until copying finishes.
    pub(crate) fn step(&mut self, term: Eterm, budget: &mut usize) -> Result<(OwnedTerm, usize), Exc> {
        let cursor = self.cursor.get_or_insert_with(|| unsafe { TermCopy::new(term, false) });
        match cursor.step(budget) {
            CopyStep::Ready => {
                let cursor = self.cursor.take().unwrap();
                let binaries = cursor.binary_words();
                Ok((cursor.finish(), binaries))
            }
            CopyStep::Pending => Err(Exc::trap()),
            CopyStep::Refused => Err(Exc::system_limit()),
        }
    }

    pub(crate) fn abort_step(
        &mut self,
        budget: &mut usize,
        bytes_per_work: usize,
        mut next_fragment: impl FnMut() -> Option<HeapFrag>,
    ) -> bool {
        if let Some(cursor) = &mut self.cursor {
            if !cursor.abort_step(budget, bytes_per_work) {
                return false;
            }
            self.cursor = None;
        }
        loop {
            if let Some(discard) = &mut self.discard {
                if !discard.run(budget, bytes_per_work) {
                    return false;
                }
                self.discard = None;
            } else if let Some(frag) = next_fragment() {
                self.discard = Some(heap::FragmentCleanup::new(frag));
            } else {
                return true;
            }
        }
    }
}

/// What a BIF keeps between its turns that copies first, gives up its turn once more so that a
/// signal that ends the process is seen, and then publishes everything at once.
pub(super) trait CopyFirst: std::any::Any + Send {
    const BIF: usize;
    /// Where the error waits that is raised once the copies are given back.
    fn failure(&mut self) -> &mut Option<Exc>;
    fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool;
}

/// One turn of such a BIF: `advance` goes on with it, and traps until it has published.
#[inline(always)]
pub(super) fn advance_copy<S: CopyFirst, T>(
    p: &mut Process,
    mut state: Box<S>,
    initial: usize,
    advance: impl FnOnce(&mut S, &mut Process, &mut usize) -> Result<T, Exc>,
) -> Result<T, Exc> {
    let mut budget = initial;
    let result = match *state.failure() {
        Some(error) => Err(error),
        None => advance(&mut state, p, &mut budget),
    };
    let result = match result {
        Err(error) if !error.is_trap() && p.scope.is_ending() => Err(Exc::trap()),
        Err(error) if !error.is_trap() && !state.abort_step(&mut budget, COPY_BYTES_PER_WORK) => {
            *state.failure() = Some(error);
            Err(Exc::trap())
        }
        other => other,
    };
    charge_copy(p, initial, budget);
    if result.as_ref().is_err_and(|e| e.class == crate::bif::EXC_TRAP) {
        p.put_trap(crate::process::Trap { bif: S::BIF, state, within: None });
    }
    result
}

pub(crate) enum TimerTime {
    Relative(u64),
    Absolute(i64),
}

struct TimerMessage {
    time: TimerTime,
    dest: Eterm,
    wrap: bool,
}

impl TimerMessage {
    fn install(&self, p: &mut Process, id: u64, message: OwnedTerm) -> Eterm {
        let delay = match self.time {
            TimerTime::Relative(millis) => millis,
            TimerTime::Absolute(at) => {
                // Absolute Erlang time starts at runtime creation. On Wasm the
                // wheel uses the host clock, so translate to a relative delay.
                let rt = runtime();
                let now = rt.start.elapsed().as_millis() as i64;
                if at <= now {
                    0
                } else {
                    let rounded = if cfg!(target_arch = "wasm32") { now } else { rt.now_ms_up() as i64 };
                    at.saturating_sub(rounded).max(1) as u64
                }
            }
        };
        send_after_with_id(id, delay, self.dest, message);
        heap::make_ref(p, id, 0)
    }
}

// A reference takes three words and the three-element tuple takes four.
const TIMEOUT_WORDS: usize = 7;

fn timeout_term(frag: &mut HeapFrag, id: u64, payload: Eterm) -> Eterm {
    let reference = heap::make_ref(frag, id, 0);
    heap::make_tuple(frag, &[crate::atom!("timeout"), reference, payload])
}

pub(super) struct TimerCopy {
    request: TimerMessage,
    progress: CopyProgress,
    ready: Option<OwnedTerm>,
    failure: Option<Exc>,
}

impl CopyFirst for TimerCopy {
    const BIF: usize = BIF_TIMER_COPY;

    fn failure(&mut self) -> &mut Option<Exc> {
        &mut self.failure
    }

    fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        self.progress.abort_step(budget, bytes_per_work, || self.ready.take().map(|term| term.frag))
    }
}

impl TimerCopy {
    fn advance(&mut self, p: &mut Process, root: Eterm, budget: &mut usize) -> BifResult {
        if p.pending_exit.is_some() || p.scope.is_ending() {
            return Err(Exc::trap());
        }
        let Some(payload) = self.ready.take() else {
            self.ready = Some(self.progress.step(root, budget)?.0);
            // Check signals in a new turn before a timer becomes visible.
            return Err(Exc::trap());
        };
        let id = new_ref_id();
        let message = if self.request.wrap {
            // The finished payload may exactly fill a large block. Keep the
            // fixed-size wrapper separate and splice the two fragments once.
            let mut wrapped = OwnedTerm::build_with_capacity(TIMEOUT_WORDS, |f| timeout_term(f, id, payload.term));
            wrapped.frag.absorb(payload.frag);
            wrapped
        } else {
            payload
        };
        Ok(self.request.install(p, id, message))
    }
}

pub(crate) fn resume_timer_copy(p: &mut Process, root: Eterm) -> Option<BifResult> {
    let state: Box<TimerCopy> = p.take_exit_trap(BIF_TIMER_COPY)?;
    let budget = copy_budget(p);
    Some(advance_copy(p, state, budget, |state, p, left| state.advance(p, root, left)))
}

pub(crate) fn copy_timer_message(p: &mut Process, root: Eterm, time: TimerTime, dest: Eterm, wrap: bool) -> BifResult {
    let request = TimerMessage { time, dest, wrap };
    let budget = copy_budget(p);
    if wrap {
        if let Some(words) = heap::copy_words_bounded(root, budget.saturating_sub(TIMEOUT_WORDS) / 2) {
            let id = new_ref_id();
            let msg = OwnedTerm::build_with_capacity(words + TIMEOUT_WORDS, |f| {
                let payload = heap::copy_sized_arg(root, f, words);
                timeout_term(f, id, payload)
            });
            charge_short_copy(p, words * 2 + TIMEOUT_WORDS);
            return Ok(request.install(p, id, msg));
        }
    } else if let Some(msg) = OwnedTerm::try_copy_message(root, budget / 2) {
        charge_short_copy(p, msg.frag.used_words() * 2);
        return Ok(request.install(p, new_ref_id(), msg));
    }
    let state = Box::new(TimerCopy { request, progress: CopyProgress::default(), ready: None, failure: None });
    advance_copy(p, state, budget, |state, p, left| state.advance(p, root, left))
}

#[derive(Clone, Copy)]
pub(crate) struct SendOptions {
    pub(crate) priority: bool,
    pub(crate) nosuspend: bool,
    pub(crate) connect: bool,
}

impl Default for SendOptions {
    fn default() -> Self {
        Self { priority: false, nosuspend: false, connect: true }
    }
}

#[derive(Default)]
pub(super) struct SendCopy {
    progress: CopyProgress,
    options: SendOptions,
    msg: Option<OwnedTerm>,
    trace: Option<OwnedTerm>,
    cross: Option<Box<dyn scope::AcrossSend>>,
    failure: Option<Exc>,
    checkpoint: bool,
}

impl CopyFirst for SendCopy {
    const BIF: usize = BIF_SEND_COPY;

    fn failure(&mut self) -> &mut Option<Exc> {
        &mut self.failure
    }

    fn abort_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        if let Some(cross) = &mut self.cross {
            if !cross.abort_step(budget, bytes_per_work) {
                return false;
            }
            self.cross = None;
        }
        self.progress.abort_step(budget, bytes_per_work, || {
            self.trace.take().or_else(|| self.msg.take()).map(|term| term.frag)
        })
    }
}

impl SendCopy {
    fn advance(&mut self, p: &mut Process, dest: Eterm, msg: Eterm, budget: &mut usize) -> Result<Sent, Exc> {
        if p.pending_exit.is_some() || p.scope.is_ending() {
            return Err(Exc::trap());
        }
        if self.cross.is_some() {
            return self.advance_across(p, dest, msg, budget);
        }
        if self.msg.is_none() {
            self.msg = Some(self.progress.step(msg, budget)?.0);
        }
        if self.progress.is_copying()
            || (p.shared().trace.flags() & crate::trace::procs::SEND != 0 && self.trace.is_none())
        {
            self.trace = Some(self.progress.step(msg, budget)?.0);
            self.checkpoint = false;
        }

        if !self.checkpoint {
            // In particular, a kill queued during the last copying slice is
            // processed before we can publish anything. No helper fetches signals.
            self.checkpoint = true;
            return Err(Exc::trap());
        }
        if p.scope.is_ending() {
            return Err(Exc::trap());
        }

        let recipient = resolve_local_dest(p.scope, dest);
        if recipient.is_none() && dest.is_atom() {
            return Err(Exc::badarg());
        }
        publish_local(p, dest, msg, recipient, self.msg.take().unwrap(), self.trace.take(), self.options)
    }

    #[cold]
    #[inline(never)]
    fn advance_across(&mut self, p: &mut Process, dest: Eterm, msg: Eterm, budget: &mut usize) -> Result<Sent, Exc> {
        let cross = self.cross.as_mut().expect("crossing send in progress");
        if !self.checkpoint {
            if self.progress.is_copying()
                || (p.shared().trace.flags() & crate::trace::procs::SEND != 0 && self.trace.is_none())
            {
                self.trace = Some(self.progress.step(msg, budget)?.0);
            }
            if cross.step(budget)? {
                self.checkpoint = true;
            }
            return Err(Exc::trap());
        }
        if let Some(trace) = self.trace.take() {
            crate::trace::procs::send_copied(p, trace, dest, true);
        }
        if !cross.publish(budget, COPY_BYTES_PER_WORK) {
            return Err(Exc::trap());
        }
        #[cfg(all(test, not(target_arch = "wasm32")))]
        crate::rt_calls::happened(p.id, || {
            crate::rt_calls::Event::Sent(crate::rt_calls::show(dest), crate::rt_calls::show(msg))
        });
        Ok(Sent::Yes)
    }
}

fn publish_local(
    p: &mut Process,
    dest: Eterm,
    msg: Eterm,
    recipient: Option<Eterm>,
    data: OwnedTerm,
    trace: Option<OwnedTerm>,
    options: SendOptions,
) -> Result<Sent, Exc> {
    if let Some(trace) = trace {
        let exists = !dest.is_local_pid() || lookup(dest.pid_id()).is_some();
        crate::trace::procs::send_copied(p, trace, dest, exists);
    }
    if let Some(recipient) = recipient {
        if recipient.is_local_pid() {
            // register_name only takes a process found in this Scope's registry.
            // An unsuccessful local delivery cannot turn into a cross-Scope send.
            if let Err(Signal::Msg(message)) =
                deliver_to_pid(p.scope, recipient.pid_id(), Signal::Msg(data), false)
            {
                p.discard_copy(message.frag);
            }
        } else if recipient.is_local_ref() && recipient.word(1) != 0 {
            let alias = recipient.word(0);
            let signal = if options.priority {
                Signal::PrioMsg { alias, msg: data }
            } else {
                Signal::AliasMsg { alias, msg: data }
            };
            if let Err(Signal::AliasMsg { msg, .. } | Signal::PrioMsg { msg, .. }) =
                deliver_to_pid(p.scope, recipient.word(1), signal, options.priority)
            {
                p.discard_copy(msg.frag);
            }
        } else {
            p.discard_copy(data.frag);
            if recipient.is_local_port() {
                let pid = p.pid();
                let nosuspend = options.nosuspend && dest.is_atom();
                let queued = crate::port::port_message(Some(p), recipient, pid, msg, nosuspend)
                    .map_err(|_| Exc::badarg())?;
                if nosuspend && !queued {
                    return Ok(Sent::Busy);
                }
            }
        }
    } else {
        p.discard_copy(data.frag);
    }
    #[cfg(all(test, not(target_arch = "wasm32")))]
    crate::rt_calls::happened(p.id, || {
        crate::rt_calls::Event::Sent(crate::rt_calls::show(dest), crate::rt_calls::show(msg))
    });
    Ok(Sent::Yes)
}

fn resolve_local_dest(scope: ScopeRef, dest: Eterm) -> Option<Eterm> {
    if dest.is_atom() {
        whereis_in(scope, dest)
    } else if dest.is_tuple() {
        whereis_in(scope, dest.tuple_elems()[0])
    } else {
        Some(dest)
    }
}

/// Syntactic classification only. Names and aliases are resolved when committing.
fn local_destination(scope: ScopeRef, dest: Eterm) -> bool {
    if dest.is_local_pid() {
        return !scope.is_foreign(dest.pid_id());
    }
    if dest.is_local_ref() {
        let owner = dest.word(1);
        return owner != 0 && !scope.is_foreign(owner);
    }
    dest.is_atom() || dest.is_tuple() && matches!(dest.tuple_elems(),
        [name, node] if name.is_atom() && *node == crate::term::local_node())
}

#[inline]
pub(crate) fn send_compiled(p: &mut Process, dest: Eterm, msg: Eterm) -> Result<(), Exc> {
    send_entry::<true>(p, dest, msg)
}

#[cfg(not(target_arch = "wasm32"))]
#[inline]
pub(crate) fn send_fresh(p: &mut Process, dest: Eterm, msg: Eterm) -> Result<(), Exc> {
    send_entry::<false>(p, dest, msg)
}

#[inline]
fn send_entry<const CAN_RESUME: bool>(p: &mut Process, dest: Eterm, msg: Eterm) -> Result<(), Exc> {
    if dest.is_local_pid() {
        if msg.is_immed() {
            return send_short_pid(p, dest, msg, Signal::Msg(OwnedTerm::immediate(msg))).map(|_| ());
        }
        if let Some(inline) = InlineMessage::from_term(msg) {
            return send_short_pid(p, dest, msg, Signal::InlineMsg(inline)).map(|_| ());
        }
    }
    if msg.is_immed() {
        return send(Some(p), dest, msg, false).map_err(|_| Exc::badarg());
    }
    let options = SendOptions::default();
    if CAN_RESUME {
        if let Some(result) = resume_send(p, dest, msg) {
            return result.map(|_| ());
        }
    }
    send_compound(p, dest, msg, options).map(|_| ())
}

#[inline]
fn send_short_pid(p: &mut Process, dest: Eterm, msg: Eterm, signal: Signal) -> Result<Sent, Exc> {
    if p.shared().trace.flags() & crate::trace::procs::SEND != 0 {
        trace_send(p, dest, msg).map_err(|_| Exc::badarg())?;
    }
    if deliver_to_pid(p.scope, dest.pid_id(), signal, false).is_err() {
        scope::send(Some(p), dest.pid_id(), None, false, msg).map_err(|_| Exc::badarg())?;
    }
    #[cfg(all(test, not(target_arch = "wasm32")))]
    crate::rt_calls::happened(p.id, || {
        crate::rt_calls::Event::Sent(crate::rt_calls::show(dest), crate::rt_calls::show(msg))
    });
    Ok(Sent::Yes)
}

pub(crate) fn resume_send(p: &mut Process, dest: Eterm, msg: Eterm) -> Option<Result<Sent, Exc>> {
    let state: Box<SendCopy> = p.take_exit_trap(BIF_SEND_COPY)?;
    let initial = copy_budget(p);
    Some(advance_send(p, dest, msg, state, initial))
}

pub(crate) fn send_with_options(
    p: &mut Process,
    dest: Eterm,
    msg: Eterm,
    options: SendOptions,
) -> Result<Sent, Exc> {
    if msg.is_immed() {
        return send_with(Some(p), dest, msg, options.priority, options.nosuspend, options.connect)
            .map_err(|_| Exc::badarg());
    }
    if let Some(inline) = dest.is_local_pid().then(|| InlineMessage::from_term(msg)).flatten() {
        return send_short_pid(p, dest, msg, Signal::InlineMsg(inline));
    }
    send_compound(p, dest, msg, options)
}

fn send_small(
    p: &mut Process,
    dest: Eterm,
    msg: Eterm,
    data: OwnedTerm,
    work: usize,
    options: SendOptions,
    traced: bool,
) -> Result<Sent, Exc> {
    charge_short_copy(p, work);
    if dest.is_local_pid() && !traced {
        if let Err(Signal::Msg(message)) = deliver_to_pid(p.scope, dest.pid_id(), Signal::Msg(data), false) {
            p.discard_copy(message.frag);
        }
        #[cfg(all(test, not(target_arch = "wasm32")))]
        crate::rt_calls::happened(p.id, || {
            crate::rt_calls::Event::Sent(crate::rt_calls::show(dest), crate::rt_calls::show(msg))
        });
        return Ok(Sent::Yes);
    }
    let recipient = resolve_local_dest(p.scope, dest);
    if recipient.is_none() && dest.is_atom() {
        return Err(Exc::badarg());
    }
    let trace = if traced {
        let words = data.frag.used_words();
        charge_short_copy(p, words.saturating_mul(2));
        Some(OwnedTerm::copy_sized(msg, words))
    } else {
        None
    };
    publish_local(p, dest, msg, recipient, data, trace, options)
}

#[inline(never)]
fn send_compound(
    p: &mut Process,
    dest: Eterm,
    msg: Eterm,
    options: SendOptions,
) -> Result<Sent, Exc> {
    if !local_destination(p.scope, dest) {
        let foreign = if dest.is_local_pid() {
            Some((dest.pid_id(), None))
        } else if dest.is_local_ref() && dest.word(1) != 0 {
            Some((dest.word(1), Some(dest.word(0))))
        } else {
            None
        };
        if let Some((id, alias)) = foreign {
            // SAFETY: the send's original term remains rooted until the trap resumes or
            // is taken for exit. Only the copy cursors refer to the original storage.
            let cross = unsafe { scope::begin_across_send(id, alias, options.priority, msg) };
            if cross.is_some() {
                let initial = copy_budget(p);
                let state = Box::new(SendCopy { cross, options, ..SendCopy::default() });
                return advance_send(p, dest, msg, state, initial);
            }
            return Ok(Sent::Yes);
        }
        return send_with(Some(p), dest, msg, options.priority, options.nosuspend, options.connect)
            .map_err(|_| Exc::badarg());
    }
    let initial = copy_budget(p);
    let traced = p.shared().trace.flags() & crate::trace::procs::SEND != 0;
    if let Some(data) = OwnedTerm::try_copy_message(msg, initial / if traced { 4 } else { 2 }) {
        let work = data.frag.used_words() * 2;
        return send_small(p, dest, msg, data, work, options, traced);
    }
    advance_send(p, dest, msg, Box::new(SendCopy { options, ..SendCopy::default() }), initial)
}

#[inline(never)]
fn advance_send(
    p: &mut Process,
    dest: Eterm,
    msg: Eterm,
    state: Box<SendCopy>,
    initial: usize,
) -> Result<Sent, Exc> {
    advance_copy(p, state, initial, |state, p, budget| state.advance(p, dest, msg, budget))
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::binary::RcBinary;

    #[test]
    fn cooperative_timer_copy_cleans_its_completed_fragment_before_publication() {
        crate::scope::testing::owner(|owner| {
            let p = owner.process();
            let mut source = HeapFrag::new();
            let binary = heap::make_binary(&mut source, &[33; 1024]);
            let reference = unsafe { heap::offheap_of(binary.boxed_ptr()).cast::<RcBinary>() };
            let data = heap::make_tuple(&mut source, &[binary; 65]);
            let dest = p.pid();
            p.ctx.reds_left = 1;
            assert_eq!(copy_timer_message(p, data, TimerTime::Relative(0), dest, true), Err(Exc::trap()));
            loop {
                let state = p.take_exit_trap::<TimerCopy>(BIF_TIMER_COPY).unwrap();
                if state.ready.is_some() {
                    let mut state = state;
                    assert_eq!(unsafe { RcBinary::refcount(reference) }, 66);
                    assert!(!state.abort_step(&mut 1, COPY_BYTES_PER_WORK));
                    while !state.abort_step(&mut 7, COPY_BYTES_PER_WORK) {}
                    assert_eq!(unsafe { RcBinary::refcount(reference) }, 1);
                    break;
                }
                p.put_trap(crate::process::Trap { bif: BIF_TIMER_COPY, state, within: None });
                p.ctx.reds_left = 1;
                assert_eq!(resume_timer_copy(p, data), Some(Err(Exc::trap())));
            }
        });
    }

    #[test]
    fn cooperative_copy_root_refusal_cleans_up_before_system_limit() {
        crate::scope::testing::owner(|owner| {
            let p = owner.process();
            assert!(p.scope.is_root());
            let mut source = HeapFrag::new();
            let binary = heap::make_binary(&mut source, &[42; 1024]);
            let reference = unsafe { heap::offheap_of(binary.boxed_ptr()).cast::<RcBinary>() };
            let term = heap::make_tuple(&mut source, &[binary; 64]);
            let dest = p.pid();
            let mut state = Box::new(SendCopy { msg: Some(OwnedTerm::copy_of(term)), ..SendCopy::default() });
            state.progress.start(term);
            state.progress.cursor.as_mut().unwrap().set_test_word_limit(0);

            let mut result = advance_send(p, dest, term, state, 1);
            assert_eq!(result, Err(Exc::trap()));
            for _ in 0..128 {
                if result != Err(Exc::trap()) {
                    break;
                }
                p.ctx.reds_left = 1;
                result = resume_send(p, dest, term).expect("cleanup is the send continuation");
            }
            assert_eq!(result, Err(Exc::system_limit()));
            assert_eq!(unsafe { RcBinary::refcount(reference) }, 1);
        });
    }

    #[test]
    fn cooperative_copy_debits_repeated_eight_kib_words() {
        crate::scope::testing::owner(|owner| {
            let p = owner.process();
            let mut source = HeapFrag::new();
            let term = heap::make_bignum(&mut source, false, &[1; 8191]);
            let dead = Eterm::from_pid(p.scope.new_pid());
            p.ctx.reds_left = 1024;
            assert_eq!(send_compiled(p, dead, term), Ok(()));
            assert_eq!(p.ctx.reds_left, 0);
            assert_eq!(send_compiled(p, dead, term), Err(Exc::trap()));
            let mut cleanup_work = EXIT_WORK_PER_SLICE;
            if let Some(mut active) = p.take_exit_trap::<SendCopy>(BIF_SEND_COPY) {
                while !active.abort_step(&mut cleanup_work, EXIT_BYTES_PER_WORK) {
                    cleanup_work = EXIT_WORK_PER_SLICE;
                }
            }
        });
    }

    #[test]
    fn cooperative_copy_to_a_dead_pid_reclaims_the_fragment_before_parking() {
        use crate::scope::testing::{body, outcome, owner, started, MB};
        use std::sync::atomic::AtomicI64;
        use std::time::{Duration, Instant};

        owner(|outer| {
            let entry = body(|parent| {
                let before = Arc::new(AtomicI64::new(-1));
                let sender = parent.spawn({
                    let before = before.clone();
                    move |sender| {
                        let dead = Eterm::from_pid(sender.process().scope.new_pid());
                        let mut source = HeapFrag::with_capacity(200_000);
                        let mut data = Eterm::NIL;
                        for i in 0..100_000 {
                            data = heap::make_cons(&mut source, Eterm::small(i), data);
                        }
                        before.store(sender.process().scope.account().live_allocations().0, Ordering::Release);
                        loop {
                            match send_compiled(sender.process(), dead, data) {
                                Ok(()) => break,
                                Err(exc) if exc.class == crate::bif::EXC_TRAP => sender.yield_now(),
                                Err(exc) => panic!("unexpected send failure: {exc:?}"),
                            }
                        }
                        assert_eq!(sender.receive_any(None), Some(Eterm::OK));
                        drop(source);
                    }
                });
                let deadline = Instant::now() + Duration::from_secs(5);
                loop {
                    let cell = lookup(sender.pid_id()).unwrap();
                    if cell.sh.state.load(Ordering::Acquire) == ST_WAITING {
                        // Only this scope's runner can execute either process.
                        let waiting = unsafe { cell.proc_mut() };
                        assert!(waiting.copy_cleanup.is_empty());
                        assert_eq!(
                            waiting.scope.account().live_allocations().0,
                            before.load(Ordering::Acquire),
                        );
                        break;
                    }
                    assert!(Instant::now() < deadline);
                    parent.yield_now();
                }
                let monitor = parent.monitor(sender);
                parent.send(sender, Eterm::OK);
                let down = parent.receive_any(Some(Duration::from_secs(5))).unwrap();
                assert_eq!(down.tuple_elems()[1].word(0), monitor.word(0));
            });
            let (entered, scope) = started(outer, 32 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(outer, &entered, &scope), "{returned,normal}");
            assert_eq!(scope.account().used(), 0);
        });
    }

    #[test]
    fn cooperative_copy_failure_reclaims_mso_before_reporting_badarg() {
        crate::scope::testing::owner(|owner| {
            let p = owner.process();
            let name = Eterm::from_atom(crate::atom::try_intern("cooperative_copy_failed_target").unwrap());
            assert!(register_name(name, p.pid()));

            let mut source = HeapFrag::new();
            let binary = heap::make_binary(&mut source, &[13; 224]);
            let reference = unsafe { heap::offheap_of(binary.boxed_ptr()).cast::<RcBinary>() };
            let mut root = Eterm::NIL;
            for _ in 0..100_000 {
                root = heap::make_cons(&mut source, binary, root);
            }
            let initial = p.shared().inbound.pending();
            p.ctx.reds_left = 200;
            assert_eq!(send_compiled(p, name, root), Err(Exc::trap()));
            assert!(unregister_name(name));

            let mut high_refcount = 0;
            let mut cleanup_slices = 0;
            loop {
                p.ctx.reds_left = 200;
                let result = send_compiled(p, name, root);
                let references = unsafe { RcBinary::refcount(reference) };
                cleanup_slices += usize::from(references < high_refcount);
                high_refcount = references;
                if result == Err(Exc::badarg()) {
                    break;
                }
                assert_eq!(result, Err(Exc::trap()));
                assert_eq!(p.shared().inbound.pending(), initial);
            }
            assert!(cleanup_slices > 2);
            assert_eq!(unsafe { RcBinary::refcount(reference) }, 1);
            assert!(p.trap.is_none());
            assert_eq!(p.shared().inbound.pending(), initial);
        });
    }
}
