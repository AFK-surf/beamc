//! What goes from a process of one scope to one of another: messages ([`send`]) and monitors
//! ([`watch`]). A pid is what allows it: whoever has one was given it. Nothing else goes, so a
//! scope cannot take a process of another along when it ends.
//!
//! All of this is where a process number was not found in the current scope, which is why a
//! process pays for it only with a pid of another scope.

use super::cross::{Packed, Refused};
use super::confined::Confined;
use super::{current, enter, home, ScopeRef, Stay};
use crate::account::{self, Account};
use crate::bif::Exc;
use crate::heap::OwnedTerm;
use crate::mailbox::{Signal, UncountedNode, PLACE_BYTES, SIGNAL_BYTES};
use crate::nif::builtin::MagicRef;
use crate::nif::resource;
use crate::process::Process;
use crate::scheduler::{self, BadDest};
use crate::term::Eterm;
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, LazyLock, OnceLock};

/// Bytes of an exit reason, encoded, that another scope is told of.
pub(super) const REASON_BYTES: usize = 1 << 16;

/// Encoded bytes that take as long as a reduction should.
const BYTES_PER_RED: usize = 512;

static LOANS: LazyLock<MagicRef<Loan>> = LazyLock::new(|| MagicRef::new("message"));

/// Who a message from another scope is charged to while nobody has received it: its sender. The
/// message is in the receiver's memory, so its account is relieved of what the message adds to it, no
/// more: a scope full of unread messages has the room it had without them. The fragment of the message
/// holds the loan among its off-heap objects, and the loan ends when the message is received
/// ([`received`]) or freed, both in the receiver's scope.
struct Loan {
    /// `None` for the root scope.
    lender: Option<Arc<Account>>,
    /// Bytes of the term; 0 once the loan has ended.
    bytes: AtomicI64,
    /// Those of the queue the message waits in, if that has a limit.
    places: OnceLock<Arc<Places>>,
}

impl Loan {
    /// What the sender pays for each message besides: the signal that brings it, the loan, and two places
    /// in a queue, as many as there can be for one when that has grown. So no message costs more because of
    /// how many others there are. None of it is in the receiver's account, but for the places ([`Places`]).
    const PRICE: i64 = (SIGNAL_BYTES + resource::HDR_SIZE + size_of::<Loan>() + Places::EACH) as i64;

    fn new(lender: Option<Arc<Account>>) -> Self {
        Self { lender, bytes: AtomicI64::new(0), places: OnceLock::new() }
    }

    /// By how many bytes the receiver's account is changed.
    fn begin(&self, bytes: i64) -> i64 {
        self.bytes.store(bytes, Ordering::Relaxed);
        account::charge(self.lender.as_deref(), bytes + Self::PRICE);
        -bytes
    }

    /// The message is the receiver's now, or gone.
    fn end(&self) {
        let bytes = self.bytes.swap(0, Ordering::Relaxed);
        if bytes != 0 {
            account::charge(self.lender.as_deref(), -(bytes + Self::PRICE));
            account::other(bytes);
            if let Some(places) = self.places.get() {
                places.change(-1, 0);
            }
        }
    }
}

/// What a queue in a scope with a limit takes, and how much of that the senders of messages in it pay:
/// their two places for each, but never more than there is. That is what the account of the scope is
/// relieved of. (All of this happens in that scope, by the process the queue is of.)
#[derive(Default)]
pub(crate) struct Places {
    lent: AtomicI64,
    bytes: AtomicI64,
    relief: AtomicI64,
}

impl Places {
    const EACH: usize = 2 * PLACE_BYTES;

    /// Those of a queue of `bytes` in the current scope, if that has a limit.
    pub(crate) fn new(bytes: usize) -> Option<Arc<Self>> {
        account::is_limited().then(|| {
            let places = account::allocations::shared(Arc::<Self>::default);
            places.change(0, bytes as i64);
            places
        })
    }

    /// The queue gets `lent` more messages of others, and `bytes` more.
    pub(crate) fn change(&self, lent: i64, bytes: i64) {
        let lent = self.lent.fetch_add(lent, Ordering::Relaxed) + lent;
        let bytes = self.bytes.fetch_add(bytes, Ordering::Relaxed) + bytes;
        let relief = bytes.min(lent * Self::EACH as i64);
        account::other(self.relief.swap(relief, Ordering::Relaxed) - relief);
    }
}

impl Drop for Loan {
    fn drop(&mut self) {
        self.end();
    }
}

/// Is `obj`, an off-heap object of a message, the loan it came with?
#[cold]
pub(crate) fn is_loan(obj: Eterm) -> bool {
    LOANS.get(&obj).is_some()
}

/// The message that holds resource `obj` was received: if it came from another scope, it is the
/// receiver's from here on.
#[cold]
pub(crate) fn received(obj: Eterm) {
    if let Some(loan) = LOANS.get(&obj) {
        loan.end();
    }
}

/// The message with `loan` is put into the queue with `places`.
#[cold]
pub(crate) fn placed(loan: Eterm, places: &Arc<Places>) {
    if LOANS.get(&loan).is_some_and(|loan| loan.places.set(Arc::clone(places)).is_ok()) {
        places.change(1, 0);
    }
}

/// The term in `packed`, made in the current scope and lent to it by `lender`, which has to have room for all
/// that is made. (An atom that is new there belongs to the scope's own table at once, and can pass its limit
/// before the message is received.) No scope may hold some terms, such as a map whose keys all share one
/// place ([`super::crowd`]).
fn unpack_lent(packed: &Packed, lender: Option<Arc<Account>>) -> Result<OwnedTerm, Refused> {
    // Counted apart, as if the lender had it: the receiver's limit is not to be passed by what it did not
    // ask for. Nor by this account itself: on Darwin its lock is an allocation.
    let (held, limit) = lender.as_deref().map_or((0, u64::MAX), |lender| (lender.used(), lender.limit() as u64));
    let mut made = account::allocations::shared(|| Account::limited(limit));
    account::charge(Some(&made), held);
    let line = account::switch(Some(&made));
    let mut message = packed.unpack().ok().filter(|_| !made.is_over());
    let refused = if lender.is_some() && made.is_over() { Refused::Memory } else { Refused::Term };
    let loan = message.as_mut().and_then(|message| {
        LOANS.make_in(&mut message.frag, Loan::new(lender))
    });
    drop(line);
    account::charge(Some(&made), -held);
    let loan = loan.as_ref().map(|loan| LOANS.get(loan).expect("just made"));
    made.transfer(|bytes| match loan {
        Some(loan) => loan.begin(bytes),
        None => {
            debug_assert!(message.is_none(), "out of memory");
            0
        }
    });
    message.ok_or(refused)
}

/// The code for all this, once there is more than one scope.
fn confined() -> Option<&'static Confined> {
    scheduler::runtime().scopes.confined.get().copied()
}

/// Sends `msg`, a term of the current scope, to process `id` (through `alias`), which is not a
/// process of this scope. Fails if a part of `msg` cannot leave its scope.
#[cold]
#[inline(never)]
pub(crate) fn send(from: Option<&mut Process>, id: u64, alias: Option<u64>, priority: bool, msg: Eterm) -> Result<(), BadDest> {
    let Some(confined) = confined() else {
        return Ok(());
    };
    let Some(packed) = (confined.pack)(id, msg)? else {
        return Ok(());
    };
    if let Some(p) = from {
        crate::bif::charge(p, (packed.len() / BYTES_PER_RED) as i64);
    }
    (confined.deliver)(id, alias, priority, &packed)
}

/// What a timer holds that will send `msg` to process `id`, of another scope: the message as it
/// goes there. So it is whoever sets the timer that encodes it and has the memory, for each timer
/// its own; whoever fires it only has to take in what was paid for. A message that cannot be sent is
/// nothing, as nobody is there to be told once the timer is over.
#[cold]
#[inline(never)]
pub(crate) fn pack(id: u64, msg: OwnedTerm) -> OwnedTerm {
    let packed = confined().and_then(|confined| (confined.pack)(id, msg.term).ok().flatten());
    packed.map_or(OwnedTerm::immediate(Eterm::NIL), Packed::into_binary)
}

/// Sends process `id` what [`pack`] made for it.
#[cold]
#[inline(never)]
pub(crate) fn send_packed(id: u64, msg: OwnedTerm) {
    if let (Some(confined), Some(packed)) = (confined(), Packed::kept(&msg)) {
        let _ = (confined.deliver)(id, None, false, &packed);
    }
}

/// `msg` for process `id`; `None` if there is no such process in another scope, or this scope has no
/// room for it.
pub(super) fn pack_across(id: u64, msg: Eterm) -> Result<Option<Packed>, BadDest> {
    let here = current();
    if !here.is_foreign(id) || super::with_process(id, |_| ()).is_none() {
        return Ok(None);
    }
    match Packed::new(msg, None) {
        Ok(packed) => Ok(Some(packed)),
        Err(Refused::Term) => Err(BadDest),
        Err(Refused::Memory) => {
            here.account().line().pass_limit();
            Ok(None)
        }
    }
}

pub(super) fn deliver_across(id: u64, alias: Option<u64>, priority: bool, packed: &Packed) -> Result<(), BadDest> {
    let here = current();
    let Some(there) = home(id) else {
        return Ok(());
    };
    let _in = enter(there.scope);
    // For a process that ended the message is not even made, nor looked at for atoms.
    if there.with(id, |_| ()).is_none() {
        return Ok(());
    }
    let msg = match unpack_lent(packed, here.account.clone()) {
        Ok(msg) => msg,
        Err(Refused::Term) => return Err(BadDest),
        Err(Refused::Memory) => {
            here.account().line().pass_limit();
            return Ok(());
        }
    };
    let message = Signal::Foreign { alias: alias.and_then(NonZeroU64::new), priority, msg, node: UncountedNode::new() };
    // If the process ended since, the message is dropped, here in its scope.
    let _ = scheduler::deliver_to_pid(there.scope, id, message, priority);
    Ok(())
}

/// Gives process `id`, of whichever scope, the signal `make` makes in that scope. Whether there is
/// such a process.
fn signal(id: u64, priority: bool, make: impl FnOnce() -> Signal) -> bool {
    let Some(there) = home(id) else {
        return false;
    };
    let _in = enter(there.scope);
    let process = there.find(id);
    process.map(|process| scheduler::push_signal(&process, make(), priority)).is_some()
}

/// `badarg` for a process of another scope: all but messages and monitors is for those of one's own.
pub(crate) fn refuse_foreign(pid: Eterm) -> Result<(), Exc> {
    match pid.is_local_pid() && current().is_foreign(pid.pid_id()) {
        true => Err(Exc::badarg()),
        false => Ok(()),
    }
}

/// A monitor of a process of an island on one that is not in it. The island's runner has one of
/// its own on that process, however many the island has: what a scope makes others remember does
/// not grow with what it asks for.
pub(super) enum Request {
    Watch { target: u64, ref_id: u64, watcher: Eterm, priority: bool },
    Unwatch { target: u64, ref_id: u64 },
}

/// Monitors process `target`, which was not found in the current scope, for `watcher`, a process
/// of it. Whether there may be such a process: if there turns out to be none, its `'DOWN'` comes.
#[cold]
#[inline(never)]
pub(crate) fn watch(watcher: Eterm, target: u64, ref_id: u64, priority: bool) -> bool {
    confined().is_some_and(|confined| (confined.watch)(watcher, target, ref_id, priority))
}

pub(super) fn watch_across(watcher: Eterm, target: u64, ref_id: u64, priority: bool) -> bool {
    let here = current();
    if !here.is_foreign(target) {
        return false;
    }
    match &here.island {
        Some(island) => {
            island.request(Request::Watch { target, ref_id, watcher, priority });
            true
        }
        None => signal(target, false, || Signal::Monitor { from: watcher, ref_id, priority }),
    }
}

/// Ends monitor `ref_id` of `watcher`, a process of the current scope, on process `target`, which
/// was not found in it.
#[cold]
#[inline(never)]
pub(crate) fn unwatch(watcher: Eterm, target: u64, ref_id: u64) {
    if let Some(confined) = confined() {
        (confined.unwatch)(watcher, target, ref_id);
    }
}

pub(super) fn unwatch_across(watcher: Eterm, target: u64, ref_id: u64) {
    let here = current();
    if !here.is_foreign(target) {
        return;
    }
    match &here.island {
        Some(island) => island.request(Request::Unwatch { target, ref_id }),
        None => {
            signal(target, false, || Signal::Demonitor { from: watcher, ref_id });
        }
    }
}

/// Tells `watcher`, which was not found in the current scope, that a process of this scope it
/// monitors ended with `reason`. (A watcher is a process of the root scope: see [`Request`].)
#[cold]
#[inline(never)]
pub(crate) fn down(watcher: Eterm, ref_id: u64, reason: Eterm, priority: bool) {
    if let Some(confined) = confined() {
        (confined.down)(watcher, ref_id, reason, priority);
    }
}

pub(super) fn down_across(watcher: Eterm, ref_id: u64, reason: Eterm, priority: bool) {
    let id = watcher.pid_id();
    if !current().is_foreign(id) {
        return;
    }
    // Only borrow the encoding in the watcher's scope. Its buffer belongs here.
    let packed = Packed::new(reason, Some(REASON_BYTES));
    signal(id, priority, || {
        let reason = packed.as_ref().ok().and_then(|packed| packed.unpack().ok());
        Signal::MonitorDown { ref_id, reason: reason.unwrap_or_else(|| OwnedTerm::immediate(exited())) }
    });
}

/// Stands for a reason that is not told.
pub(super) fn exited() -> Eterm {
    crate::atom!("exited")
}

/// The scope a process number belongs to, for as long as a thread works in it.
pub(super) struct Visit {
    pub(super) scope: ScopeRef,
    pub(super) _stay: Option<Stay>,
}

impl std::ops::Deref for Visit {
    type Target = super::Scope;
    fn deref(&self) -> &super::Scope {
        &self.scope
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::super::runner::tests::{body, outcome, owner, started, MB};
    use super::super::Scope;
    use super::*;
    use crate::heap;
    use crate::mailbox;
    use crate::process::Proc;
    use std::sync::mpsc::channel;
    use std::time::Duration;

    /// The bytes a scope is charged for once it has ended, all of them messages it sent.
    fn lent(scope: &Scope) -> i64 {
        scope.account().used()
    }

    fn next(h: &mut Proc) -> Eterm {
        h.receive_any(Some(Duration::from_secs(20))).expect("a message")
    }

    fn sent(h: &mut Proc, to: Eterm, msg: Eterm) -> Result<(), BadDest> {
        scheduler::send(Some(h.process()), to, msg, false)
    }

    /// Waits until `h` has `n` messages it has not received.
    fn arrived(h: &mut Proc, n: usize) {
        scheduler::fetch_signals(h.process());
        while h.process().mbox.len() < n {
            h.yield_now();
            scheduler::fetch_signals(h.process());
        }
    }

    fn collect(h: &mut Proc) {
        // The BIF only requests a collection at the next compiled safepoint.
        // These Rust bodies have to run the collector themselves.
        for major in [false, true, false] {
            h.gc(major);
        }
        assert_eq!(h.process().heap.frag_chunks, 0);
    }

    #[test]
    fn a_report_has_no_more_bytes_than_it_may() {
        owner(|h| {
            // With its tag and length.
            for (bytes, len) in [(REASON_BYTES - 5, Ok(REASON_BYTES)), (REASON_BYTES - 4, Err(Refused::Memory))] {
                let reason = h.binary(&vec![0; bytes]);
                assert_eq!(Packed::new(reason, Some(REASON_BYTES)).map(|packed| packed.len()), len);
            }
        });
    }

    #[test]
    fn a_scope_without_room_still_tells_how_its_processes_ended() {
        owner(|h| {
            let entry = body(|h| {
                let scope = h.process().scope;
                account::other(4 * MB as i64);
                let told = Packed::new(Eterm::KILLED, Some(REASON_BYTES)).is_ok();
                assert!(told && scope.room() == 0 && scope.is_ending());
                account::other(-4 * MB as i64);
            });
            let (s, scope) = started(h, 2 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "memory_exceeded");
        });
    }

    #[test]
    fn a_message_arrives_as_a_copy_with_the_receivers_atoms() {
        owner(|h| {
            crate::atom::intern("only the program's own atom");
            let entry = body(|h| {
                let parent = h.x(0);
                let own = Eterm::from_atom(crate::atom::try_intern("an island's own atom").unwrap());
                assert_eq!(sent(h, parent, own), Err(BadDest), "the receiver does not know it");
                let me = h.pid();
                let big = heap::make_binary(h.process(), &[7; 100_000]);
                let term = h.list(&[me, big, Eterm::small(-5)]);
                let reference = heap::make_ref(h.process(), scheduler::new_ref_id(), 0);
                let term = h.tuple(&[Eterm::TRUE, term, reference]);
                assert_eq!(sent(h, parent, term), Ok(()));
                // The program's atoms come by name.
                let message = next(h);
                let &[atom, back] = message.tuple_elems() else { panic!("{message}") };
                assert_eq!(atom.to_string(), "'only the program\\'s own atom'");
                assert!(crate::atom::is_own(atom.atom_id()));
                assert!(crate::term::eq(back, term));
                assert_eq!(sent(h, parent, atom), Ok(()), "the program knows this one");
            });
            let me = h.pid();
            let (s, scope) = started(h, 64 * MB, entry, me);
            let message = next(h);
            let &[tag, list, _] = message.tuple_elems() else { panic!("{message}") };
            assert_eq!((tag, list.head()), (Eterm::TRUE, s.entry));
            assert_eq!(crate::binary::to_bytes(list.tail().head()), [7; 100_000]);
            let atom = Eterm::from_atom(crate::atom::lookup("only the program's own atom").unwrap());
            let reply = h.tuple(&[atom, message]);
            assert_eq!(sent(h, s.entry, reply), Ok(()));
            assert_eq!(next(h), atom);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            assert_eq!(lent(&scope), 0);
            assert_eq!(sent(h, s.entry, reply), Ok(()), "to a process that ended");
        });
    }

    #[test]
    fn nothing_is_learned_from_a_process_that_ended() {
        owner(|h| {
            let ended = h.spawn(|_| {});
            while scheduler::is_alive(ended) {
                h.yield_now();
            }
            let entry = body(|h| {
                let (ended, own) = (h.x(0), crate::atom::try_intern("only an island's own").unwrap());
                assert_eq!(sent(h, ended, Eterm::from_atom(own)), Ok(()), "not whether the program knows the atom");
            });
            let (s, scope) = started(h, 2 * MB, entry, ended);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    /// Timers that share a binary take no memory for it, but each makes those that fire it copy it.
    #[test]
    fn whoever_sets_a_timer_for_another_scope_encodes_its_message() {
        const TIMERS: usize = 5;
        owner(|h| {
            let entry = body(|h| {
                let parent = h.x(0);
                let big = heap::make_binary(h.process(), &vec![7; MB as usize]);
                let used = |h: &mut Proc| h.process().scope.account().used();
                let before = used(h);
                let after = Eterm::small(100);
                for _ in 0..TIMERS - 1 {
                    let reds = h.process().ctx.reds_left.get();
                    assert!(crate::bif::b_send_after(h.process(), &[after, parent, big]).is_ok());
                    let spent = reds - h.process().ctx.reds_left.get();
                    assert!(spent >= (MB as usize / BYTES_PER_RED) as i64, "{spent}");
                }
                assert!(crate::bif::b_start_timer(h.process(), &[after, parent, big]).is_ok());
                assert!(used(h) - before > (TIMERS as u64 * MB) as i64, "{before} {}", used(h));
                // The atom of an island, known to nobody else, is where nobody can be told.
                let own = Eterm::from_atom(crate::atom::try_intern("an island's timer").unwrap());
                assert!(crate::bif::b_send_after(h.process(), &[Eterm::small(0), parent, own]).is_ok());
                assert_eq!(next(h), Eterm::OK);
                assert!(used(h) - before < MB as i64, "{before} {}", used(h));
            });
            let me = h.pid();
            let (s, scope) = started(h, 64 * MB, entry, me);
            for n in 0..TIMERS {
                let message = next(h);
                let bytes = match n == TIMERS - 1 {
                    true => message.tuple_elems()[2],
                    false => message,
                };
                assert_eq!(crate::binary::to_bytes(bytes), vec![7; MB as usize]);
            }
            assert!(crate::bif::b_send_after(h.process(), &[Eterm::small(1), s.entry, Eterm::OK]).is_ok());
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    #[test]
    fn a_message_is_the_senders_until_it_is_received() {
        owner(|h| {
            let entry = body(|h| {
                let (parent, numbers) = (h.x(0), (0..20_000).map(Eterm::small).collect::<Vec<_>>());
                let numbers = h.list(&numbers);
                let small = h.tuple(&[Eterm::OK, Eterm::small(1)]);
                for message in [Eterm::OK, small, numbers] {
                    assert_eq!(sent(h, parent, message), Ok(()));
                }
            });
            let me = h.pid();
            let (mut s, scope) = started(h, 64 * MB, entry, me);
            h.push_root(s.monitor);
            // Collections leave it the sender's.
            while scheduler::is_alive(s.runner) {
                h.yield_now();
            }
            let all = lent(&scope);
            assert!(all > 320_000, "{all}");
            collect(h);
            assert_eq!(lent(&scope), all);
            assert_eq!(next(h), Eterm::OK);
            collect(h);
            let two = lent(&scope);
            assert!(two < all);
            assert_eq!(next(h).to_string(), "{ok,1}");
            let one = lent(&scope);
            assert!(one < two && one > 320_000);
            let numbers = next(h);
            assert_eq!(lent(&scope), 0);
            h.push_root(numbers);
            collect(h);
            let numbers = h.pop_root().unwrap();
            assert_eq!(numbers.proper_list_len(), Some(20_000));
            assert!(numbers.list_iter().eq((0..20_000).map(Eterm::small)));
            s.monitor = h.pop_root().unwrap();
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    #[test]
    fn the_loan_marker_keeps_a_full_fragment_from_growing() {
        owner(|_| {
            let words = 256 * 1024;
            let payload = vec![Eterm::OK; words - 1];
            let mut frag = heap::HeapFrag::with_capacity(words);
            heap::make_tuple(&mut frag, &payload);
            let original = frag.allocated_bytes();
            LOANS.make_in(&mut frag, Loan::new(None))
                .expect("loan resource");
            assert!(frag.is_lent());
            assert!(frag.allocated_bytes() - original < 4096, "{} extra bytes", frag.allocated_bytes() - original);
        });
    }

    #[test]
    fn received_fragments_are_reclaimed_after_each_round_trip() {
        owner(|h| {
            let entry = body(|h| {
                let parent = h.x(0);
                for _ in 0..3 {
                    for i in 0..128 {
                        let msg = next(h);
                        if i != 0 {
                            assert_eq!(msg, Eterm::small(i));
                        }
                        assert_eq!(sent(h, parent, msg), Ok(()));
                    }
                    assert_ne!(h.process().heap.frag_chunks, 0);
                    collect(h);
                    assert!(h.process().heap.mso.is_empty());
                    assert!(h.process().heap.old_mso.is_empty());
                }
            });
            let me = h.pid();
            let (mut s, scope) = started(h, 8 * MB, entry, me);
            h.push_root(s.monitor);
            for byte in 1..=3 {
                let bytes = vec![byte; 100_000];
                let big = heap::make_binary(h.process(), &bytes);
                assert_eq!(sent(h, s.entry, big), Ok(()));
                assert_eq!(crate::binary::to_bytes(next(h)), bytes);
                for i in 1..128 {
                    assert_eq!(sent(h, s.entry, Eterm::small(i)), Ok(()));
                    assert_eq!(next(h), Eterm::small(i));
                }
                collect(h);
            }
            s.monitor = h.pop_root().unwrap();
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            assert_eq!(lent(&scope), 0);
        });
    }

    #[test]
    fn an_unread_wide_message_uses_the_loan_account_during_decoding() {
        owner(|_| {
            let sender = Arc::new(Account::limited(64 * MB));
            let target = Scope::limited(0, 64 * MB);
            let fields: Vec<_> = (0..1024)
                .map(|i| format!("crossing-field-{i}"))
                .collect();
            let named_fields: Vec<_> = fields.iter().map(|name| crate::atom::atom(name)).collect();
            let values = vec![Eterm::OK; fields.len()];
            let mut storage = heap::HeapFrag::new();
            let tuple = heap::make_tuple(&mut storage, &values);
            let record = crate::record::make(
                &mut storage, Eterm::OK, Eterm::OK, true, &named_fields, &values,
            );
            let packed = [tuple, record].map(|term| Packed::new(term, None).unwrap());
            let _in = enter(ScopeRef::new(&target));
            for name in &fields {
                crate::atom::try_intern(name).unwrap();
            }
            for encoded in &packed {
                let padding = target.room() as i64 - 4096;
                account::other(padding);
                let message = unpack_lent(encoded, Some(sender.clone())).expect("the sender pays until receipt");
                assert!(sender.used() > 4096);
                assert!(!target.account().is_over());
                account::other(-padding);
                drop(message);
                assert_eq!(sender.used(), 0);
            }
            assert!(target.close());
            target.dissolve();
        });
    }

    #[test]
    fn a_flood_of_messages_ends_the_sender() {
        owner(|h| {
            for big in [false, true] {
                // One that never receives, and one that is gone when its messages are freed.
                let (tell, told) = channel::<()>();
                let sink = h.spawn(move |h| while told.try_recv().is_err() { h.yield_now() });
                let entry = body(move |h| {
                    let sink = h.x(0);
                    let message = if big { heap::make_binary(h.process(), &[1; 10_000]) } else { Eterm::OK };
                    h.push_root(message);
                    loop {
                        let message = h.pop_root().unwrap();
                        h.push_root(message);
                        h.send(sink, message);
                        h.bump_reds(1);
                    }
                });
                let (s, scope) = started(h, 4 * MB, entry, sink);
                assert_eq!(outcome(h, &s, &scope), "memory_exceeded");
                assert!(lent(&scope) > 3 << 20);
                h.monitor(sink);
                tell.send(()).unwrap();
                next(h);
                // It is told of before the messages are freed.
                while lent(&scope) != 0 {
                    h.yield_now();
                }
            }
        });
    }

    #[test]
    fn a_stopped_scope_tells_what_it_still_has_out() {
        owner(|h| {
            let entry = body(|h| {
                let (parent, me) = (h.x(0), h.pid());
                let message = h.tuple(&[me, me]);
                h.send(parent, message);
                h.receive_any(None);
            });
            let me = h.pid();
            let (s, scope) = started(h, 64 * MB, entry, me);
            arrived(h, 1);
            scope.stop();
            while scheduler::is_alive(s.runner) {
                h.yield_now();
            }
            let left = lent(&scope);
            assert!(left > 0);
            assert_eq!(next(h).tuple_elems(), [s.entry, s.entry]);
            assert_eq!(outcome(h, &s, &scope), format!("{{stopped,{left}}}"));
            assert_eq!(lent(&scope), 0);
        });
    }

    /// A scope that changes its mind sends nobody anything, and so leaves nobody anything to keep.
    #[test]
    fn a_target_is_told_of_one_monitor_however_often_a_scope_asks() {
        owner(|h| {
            let entry = body(|h| {
                let parent = h.x(0);
                for _ in 0..100 {
                    let dropped = h.monitor(parent);
                    assert!(scheduler::demonitor(h.process(), dropped));
                    h.yield_now();
                }
                h.send(parent, Eterm::OK);
                next(h);
            });
            let me = h.pid();
            let (s, scope) = started(h, 64 * MB, entry, me);
            assert_eq!(next(h), Eterm::OK);
            let item = Eterm::from_atom(crate::atom::intern("monitored_by"));
            let watchers = h.call_bif("erlang", "process_info", &[me, item]).ok().unwrap();
            // The other one is on the scope's owner.
            assert_eq!(watchers.tuple_elems()[1].to_string(), format!("[{0},{0}]", s.runner));
            h.send(s.entry, Eterm::OK);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    /// A message lies in no container of its receiver: that would hold what the receiver makes, too,
    /// and its sender could not pay for a part of it.
    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    #[test]
    fn a_message_lies_in_no_container() {
        owner(|_| {
            let page = crate::sys::memory::binary_carriers().page();
            let mut made = heap::HeapFrag::new();
            let sizes = [1, 2, 9, 60, 250, 2 * page, 40 * page];
            let parts: Vec<_> = sizes.iter().map(|&n| heap::make_binary(&mut made, &vec![1; n])).collect();
            let messages: Vec<_> = parts.iter().map(|&part| Packed::new(part, None).unwrap()).collect();
            let whole = Packed::new(heap::make_list(&mut made, &parts), None).unwrap();
            let sender = Arc::new(Account::limited(64 * MB));
            let target = Scope::limited(0, 64 * MB);
            let _in = enter(ScopeRef::new(&target));
            let census = || target.account().storage().unwrap().census();
            for message in messages.iter().chain([&whole]) {
                // The receiver has no room at all.
                let filled = target.account().room() as i64;
                account::other(filled);
                let before = target.account().used();
                let message = unpack_lent(message, Some(sender.clone())).expect("a message");
                assert_eq!(census(), (0, 0));
                assert!(sender.used() > 0);
                assert!(target.account().used() <= before, "the receiver pays for nothing unread");
                assert!(!target.account().is_over());
                account::other(-filled);
                drop(message);
                assert_eq!(sender.used(), 0);
                assert_eq!(census(), (0, 0));
            }
            assert!(target.close());
            target.dissolve();
        });
    }

    /// Receives a message, and has done with it.
    fn received_from(messages: &mut mailbox::MsgQueue) {
        crate::process::ProcHeap::new(1).attach_frag(messages.remove().expect("a message").frag);
    }

    fn step_by_step(message: heap::HeapFrag) {
        let mut cleanup = heap::FragmentCleanup::new(message);
        while !cleanup.step() {}
    }

    fn queued(message: OwnedTerm) -> mailbox::SignalQueue {
        let queue = mailbox::SignalQueue::new();
        queue.push(Signal::Foreign { alias: None, priority: false, msg: message, node: UncountedNode::new() });
        super::super::settle_signals();
        queue
    }

    #[test]
    fn unread_messages_take_no_room_from_their_receiver() {
        const N: usize = 5000;
        owner(|_| {
            let sender = Arc::new(Account::limited(64 * MB));
            let packed = Packed::new(Eterm::OK, None).unwrap();
            let message = || unpack_lent(&packed, Some(sender.clone())).expect("a message");
            let mut came = Vec::with_capacity(N);
            let target = Scope::limited(0, MB);
            let _in = enter(ScopeRef::new(&target));
            let account = target.account();
            // (Its register may grow by a few entries.)
            let used = || account.used() - account.live_allocations().2 as i64;
            // With messages of its own in the queue, or none.
            for own in [0, 1000usize] {
                let mut messages = mailbox::MsgQueue::new();
                for _ in 0..own {
                    messages.push(OwnedTerm::immediate(Eterm::OK), false);
                }
                super::super::settle_signals();
                let index = messages.index_bytes();
                let fill = account.room() as i64 - 4096 - (own * PLACE_BYTES) as i64;
                account::other(fill);
                // Its own may have two places each, as they can get without the others. Nor is it ever relieved
                // of more than what the queue takes.
                let (empty, full) = (used() - index as i64, used() + (own * PLACE_BYTES) as i64);
                let no_more = |step: &str| {
                    super::super::settle_signals();
                    assert!((empty..=full).contains(&used()) && !account.is_over(), "{own}, {step}: {} of {empty}..={full}", used());
                };
                let signals = mailbox::SignalQueue::new();
                for _ in 0..N {
                    signals.push(Signal::Foreign { alias: None, priority: false, msg: message(), node: UncountedNode::new() });
                    no_more("as signals");
                }
                assert_eq!(used(), empty + index as i64, "nothing of them is in the queue");
                let paid = sender.used();
                signals.drain_all(|signal| {
                    let Signal::Foreign { msg, .. } = signal else { unreachable!() };
                    came.push(msg);
                });
                for msg in came.drain(..) {
                    messages.push_foreign(msg, false);
                    no_more("in the queue");
                }
                assert!(messages.index_bytes() > index);
                assert_eq!(sender.used(), paid, "what is in the queue is not the sender's");
                // The process ends, a few of them at a time.
                for _ in 0..N {
                    step_by_step(messages.take_exit_fragment().expect("a message"));
                    no_more("at its end");
                }
                assert_eq!((messages.index_bytes(), sender.used()), (index, 0));
                account::other(-fill);
                messages.clear();
                // One of them costs its sender the same, however many there are.
                for _ in 0..=messages.index_bytes() / PLACE_BYTES {
                    messages.push(OwnedTerm::immediate(Eterm::OK), false);
                }
                let one = message();
                let alone = sender.used();
                messages.push_foreign(one, false);
                assert!(sender.used() == alone && alone < 2 * Loan::PRICE, "{alone}");
                messages.clear();
                // Those that are received are the receiver's, and so are their places.
                let (before, index) = (used(), messages.index_bytes() as i64);
                for _ in 0..N {
                    messages.push_foreign(message(), false);
                }
                while messages.peek().is_some() {
                    received_from(&mut messages);
                    super::super::settle_signals();
                    assert!(used() >= before - index);
                }
                // And for those that come into places that are there.
                for _ in 0..N {
                    messages.push_foreign(message(), false);
                }
                super::super::settle_signals();
                assert!(used() >= before - index);
                while messages.peek().is_some() {
                    received_from(&mut messages);
                }
                super::super::settle_signals();
                assert_eq!(sender.used(), 0);
                assert_eq!(used() - before, messages.index_bytes() as i64 - index);
            }
            assert!(target.close());
            target.dissolve();
        });
    }

    /// Who looks into what is made for a scope is not its process yet.
    #[test]
    fn making_a_message_ends_no_scope_but_the_senders() {
        owner(|_| {
            let target = Scope::limited(0, MB);
            let _in = enter(ScopeRef::new(&target));
            let made = Account::limited(u64::MAX);
            let line = account::switch(Some(&made));
            super::super::crowd(super::super::CROWD + 1);
            drop(line);
            assert!(made.is_over() && !target.is_ending());
            // Nor does it matter to whoever sends that the scope ends just now.
            target.account().stop();
            let names: Vec<_> = (0..300).map(|i| (Eterm::small(i), Eterm::NIL)).collect();
            let packed = {
                let _root = enter(scheduler::runtime().root());
                let mut storage = heap::HeapFrag::new();
                Packed::new(crate::map::from_pairs(&mut storage, &names), None).unwrap()
            };
            assert!(unpack_lent(&packed, None).is_ok());
            assert!(target.close());
            target.dissolve();
        });
    }

    #[test]
    fn discarding_an_unread_message_does_not_charge_the_receiver() {
        owner(|_| {
            let sender = Arc::new(Account::limited(64 * MB));
            let mut storage = heap::HeapFrag::new();
            let list = (0..100_000).fold(Eterm::NIL, |tail, i| {
                heap::make_cons(&mut storage, Eterm::small(i), tail)
            });
            let encoded = Packed::new(list, None).unwrap();
            type Discard = fn(OwnedTerm);
            let ways: [(&str, Discard); 4] = [
                ("at once", drop),
                ("step by step", |message| step_by_step(message.frag)),
                ("with the signals of a process that goes on", |message| drop(queued(message))),
                ("with the signals of a process that ends", |message| {
                    let mut signals = queued(message).detach_for_exit();
                    while !signals.step(drop) {}
                }),
            ];
            for (way, discard) in ways {
                let target = Scope::limited(0, MB);
                let _in = enter(ScopeRef::new(&target));
                let account = target.account();
                // The first one may make the register grow, which the receiver keeps.
                discard(unpack_lent(&encoded, Some(sender.clone())).expect("a first message"));
                super::super::settle_signals();
                assert!(!account.is_over(), "{way}: with room");
                let table = account.live_allocations().2;
                let fill = account.room() as i64;
                account::other(fill);
                let full = account.used();
                assert_eq!(full, MB as i64);
                let message = unpack_lent(&encoded, Some(sender.clone())).expect("an unread loan");
                assert!(sender.used() > MB as i64);
                assert!(!account.is_over(), "the loan itself must not pass the limit");
                discard(message);
                super::super::settle_signals();
                assert_eq!(account.live_allocations().2, table, "{way}: the register is as it was");
                assert_eq!((account.used(), sender.used()), (full, 0), "{way}");
                assert_eq!(account.peak(), full, "{way}");
                assert!(!account.is_over(), "{way}: discarding it passed the limit");
                account::other(-fill);
                assert!(target.close());
                target.dissolve();
            }
        });
    }

    #[test]
    fn scopes_send_to_each_other_and_through_aliases() {
        owner(|h| {
            let echo = body(|h| {
                // The other scope can send it here only once this one has it.
                crate::atom::try_intern("back").unwrap();
                let parent = h.x(0);
                h.send(parent, Eterm::OK);
                loop {
                    let message = next(h);
                    if message == Eterm::OK {
                        break;
                    }
                    let &[reply_to, term] = message.tuple_elems() else { panic!("{message}") };
                    h.send_priority(reply_to, term);
                }
            });
            let me = h.pid();
            let (a, a_scope) = started(h, 64 * MB, echo, me);
            assert_eq!(next(h), Eterm::OK);
            let asks = body(|h| {
                let input = h.x(0);
                let &[echo, parent] = input.tuple_elems() else { panic!("{input}") };
                h.send(h.pid(), Eterm::small(0));
                for priority in [true, false] {
                    let alias = h.alias(priority);
                    let own = Eterm::from_atom(crate::atom::try_intern("back").unwrap());
                    let message = h.tuple(&[alias, own]);
                    h.send(echo, message);
                    arrived(h, 2);
                    let first = if priority { own } else { Eterm::small(0) };
                    assert_eq!(next(h), first);
                    if priority {
                        continue;
                    }
                    assert_eq!(next(h), own);
                    h.call_bif("erlang", "unalias", &[alias]).unwrap_or_else(|_| panic!("unalias"));
                    h.send(echo, message);
                }
                assert_eq!(h.receive_any(Some(Duration::from_millis(50))), None, "the alias has ended");
                h.send(parent, crate::atom!("true"));
            });
            let input = h.tuple(&[a.entry, me]);
            let (b, b_scope) = started(h, 64 * MB, asks, input);
            assert_eq!(next(h), Eterm::TRUE);
            assert_eq!(outcome(h, &b, &b_scope), "{returned,normal}");
            h.send(a.entry, Eterm::OK);
            assert_eq!(outcome(h, &a, &a_scope), "{returned,normal}");
            assert_eq!((lent(&a_scope), lent(&b_scope)), (0, 0));
        });
    }

    #[test]
    fn exit_reports_leave_no_encoding_in_a_live_scope() {
        const WARM: usize = super::super::REG_SHARDS;
        const ROUNDS: usize = WARM + 128;
        fn length(i: usize) -> usize {
            if i < WARM { 80 } else { 257 + (i - WARM) * 431 }
        }
        owner(|h| {
            let entry = body(|h| {
                let parent = h.x(0);
                let scope = current();
                let mut start = None;
                for i in 0..ROUNDS {
                    h.spawn(move |child| {
                        child.send(parent, child.pid());
                        assert_eq!(next(child), Eterm::OK);
                        let reason = child.binary(&vec![42; length(i)]);
                        child.exit(reason);
                    });
                    // The parent's send can wake the child before the sending
                    // scheduler has settled its signal nodes and left this scope.
                    while scope.process_count() > 1 || scope.island().visitors.load(Ordering::Acquire) != 0 {
                        h.yield_now();
                    }
                    // The pid and the reply have both been received. There are no loans.
                    // Count the register's retained capacity separately from live storage.
                    super::super::settle_signals();
                    // A lock of the runtime that is taken here for the first time is charged here: 64 bytes on macOS.
                    let (live, _, capacity) = scope.account().live_allocations();
                    if i + 1 == WARM {
                        start = Some(live);
                    } else if let Some(start) = start {
                        assert!(live < start + 1024, "{live} from {start} after DOWN {i}, register holds {capacity} bytes");
                    }
                }
            });
            let me = h.pid();
            let (s, scope) = started(h, 64 * MB, entry, me);
            for i in 0..ROUNDS {
                let child = next(h);
                let reference = h.monitor(child);
                h.send(child, Eterm::OK);
                let down = next(h);
                let &[tag, monitor, _, pid, reason] = down.tuple_elems() else { panic!("{down}") };
                assert_eq!((tag, pid), (crate::atom!("DOWN"), child));
                assert!(crate::term::eq(monitor, reference));
                assert_eq!(crate::binary::to_bytes(reason), vec![42; length(i)]);
            }
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
        });
    }

    #[test]
    fn only_the_watcher_can_remove_a_down_tag() {
        owner(|h| {
            for foreign in [false, true] {
                let target = h.spawn(|h| { next(h); });
                let tag = h.tuple(&[Eterm::OK, Eterm::small(42)]);
                let reference = scheduler::monitor_tagged(h.process(), target, Some(tag), false);
                if foreign {
                    let entry = body(|h| {
                        let reference = h.x(0);
                        assert!(!scheduler::demonitor(h.process(), reference));
                    });
                    let (s, scope) = started(h, 64 * MB, entry, reference);
                    assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
                } else {
                    let other = h.spawn(|h| {
                        let msg = next(h);
                        let &[parent, reference] = msg.tuple_elems() else { panic!("{msg}") };
                        assert!(!scheduler::demonitor(h.process(), reference));
                        h.send(parent, Eterm::OK);
                    });
                    let input = h.tuple(&[h.pid(), reference]);
                    h.send(other, input);
                    assert_eq!(next(h), Eterm::OK);
                }
                h.push_root(reference);
                collect(h);
                let reference = h.pop_root().unwrap();
                h.send(target, Eterm::OK);
                let down = next(h);
                let expected = h.tuple(&[Eterm::OK, Eterm::small(42)]);
                assert!(crate::term::eq(down.tuple_elems()[0], expected), "{down}");
                assert!(crate::term::eq(down.tuple_elems()[1], reference));
            }
        });
    }

    #[test]
    fn a_process_is_told_when_one_of_another_scope_ends() {
        owner(|h| {
            // Of the program by the island: whatever the reason, it is not told.
            let secret = h.spawn(|h| {
                h.receive_any(None);
                let reason = h.tuple(&[crate::atom!("badarg"), Eterm::small(1)]);
                h.exit(reason);
            });
            let gone = h.spawn(|_| {});
            h.monitor(gone);
            next(h);
            let entry = body(|h| {
                let input = h.x(0);
                let &[parent, secret, gone] = input.tuple_elems() else { panic!("{input}") };
                let kept: Vec<_> = (0..100).map(|_| h.monitor(secret).word(0)).collect();
                for _ in 0..50 {
                    let dropped = h.monitor(secret);
                    assert!(scheduler::demonitor(h.process(), dropped));
                }
                let noproc = h.monitor(gone).word(0);
                let mut told: Vec<_> = vec![];
                let down = next(h);
                assert_eq!(down.tuple_elems()[1].word(0), noproc);
                assert_eq!(down.tuple_elems()[4], crate::atom!("noproc"));
                h.send(parent, Eterm::OK);
                for _ in 0..100 {
                    let down = next(h);
                    let &[tag, monitor, _, pid, reason] = down.tuple_elems() else { panic!("{down}") };
                    assert_eq!((tag, pid, reason), (crate::atom!("DOWN"), secret, crate::atom!("exited")));
                    told.push(monitor.word(0));
                }
                told.sort_unstable();
                assert_eq!(told, kept);
                assert_eq!(h.receive_any(Some(Duration::from_millis(20))), None);
                // Its own end is told with the reason, as far as it can leave.
                let own = Eterm::from_atom(crate::atom::try_intern("in the island only").unwrap());
                h.exit(own);
            });
            let me = h.pid();
            let input = h.tuple(&[me, secret, gone]);
            let (s, scope) = started(h, 64 * MB, entry, input);
            assert_eq!(next(h), Eterm::OK);
            // The runner has one monitor for all of them.
            let item = Eterm::from_atom(crate::atom::intern("monitored_by"));
            let watchers = h.call_bif("erlang", "process_info", &[secret, item]).ok().unwrap();
            assert_eq!(watchers.tuple_elems()[1].to_string(), format!("[{}]", s.runner));
            let monitor = h.monitor(s.entry);
            let dropped = h.monitor(s.entry);
            assert!(scheduler::demonitor(h.process(), dropped));
            h.send(secret, Eterm::OK);
            let down = next(h);
            assert!(crate::term::eq(down.tuple_elems()[1], monitor));
            assert_eq!(down.tuple_elems()[4].to_string(), "<<\"in the island only\">>");
            assert_eq!(outcome(h, &s, &scope), "{crashed,<<\"in the island only\">>}");
            assert_eq!(lent(&scope), 0);
            let monitor = h.monitor(s.entry);
            let down = next(h);
            assert!(crate::term::eq(down.tuple_elems()[1], monitor));
            assert_eq!(down.tuple_elems()[4], crate::atom!("noproc"));
        });
    }

    /// What a pid of another scope is good for ends at messages and monitors.
    fn refused(h: &mut Proc, pid: Eterm) {
        let me = h.pid();
        for trap_exit in [true, false] {
            h.trap_exit(trap_exit);
            for (name, args) in [
                ("link", vec![pid]),
                ("exit", vec![pid, Eterm::KILL]),
                ("exit", vec![pid, Eterm::NORMAL]),
                ("process_info", vec![pid]),
                ("is_process_alive", vec![pid]),
                ("group_leader", vec![me, pid]),
                ("garbage_collect", vec![pid]),
                ("suspend_process", vec![pid]),
                ("resume_process", vec![pid]),
            ] {
                // What only the root scope may do at all is refused before its arguments are looked at.
                let never = ["suspend_process", "resume_process"].contains(&name);
                let why = if never && !h.process().scope.is_root() { crate::atom!("notsup") } else { Eterm::BADARG };
                match h.call_bif("erlang", name, &args) {
                    Err(e) => assert_eq!(e.reason, why, "{name}"),
                    Ok(term) => panic!("{name}: {term}"),
                }
            }
        }
        // Of one that is not of the scope this tells what it does of one that is not there.
        for flag in [crate::atom!("save_calls"), crate::atom!("priority")] {
            let answer = h.call_bif("erts_internal", "process_flag", &[pid, flag, Eterm::small(10)]);
            match flag == crate::atom!("save_calls") && !h.process().scope.is_root() {
                true => assert_eq!(answer.unwrap_err().reason, crate::atom!("notsup")),
                false => assert_eq!(answer.ok(), Some(crate::atom!("badtype"))),
            }
        }
        assert!(h.process().links.is_empty() && h.process().call_history.is_none());
    }

    #[test]
    fn a_pid_of_another_scope_is_for_messages_and_monitors_only() {
        owner(|h| {
            let entry = body(|h| {
                let parent = h.x(0);
                refused(h, parent);
                h.send(parent, Eterm::OK);
                next(h);
            });
            let me = h.pid();
            let (s, scope) = started(h, 64 * MB, entry, me);
            assert_eq!(next(h), Eterm::OK);
            refused(h, s.entry);
            h.send(s.entry, Eterm::OK);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            refused(h, s.entry);
        });
    }
}
