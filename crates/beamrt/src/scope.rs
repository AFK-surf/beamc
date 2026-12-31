//! Execution scopes: every process belongs to one [`Scope`], which holds everything a program
//! can name (processes, registered names, timers, ...). The program itself runs in the root
//! scope; there is no other path for it. A namespace operation starts from the running process's
//! scope ([`current`]) where it would otherwise start from a global, and takes the same steps
//! from there. What belongs to another scope is simply not found: only the cold miss path
//! tells a process of another scope from one that has ended.
//!
//! A scope other than the root's (an [`Island`]) has a memory limit and can be ended at any time.
//! Its processes take turns inside those of one process of the root scope, its [`Runner`]: the
//! scope as a whole is one more process to the schedulers, never runs on two cores at once, and
//! is found at rest whenever the runner looks.

pub(crate) mod api;
mod border;
mod confined;
mod cross;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod hostile;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod promises;
mod meter;
mod runner;

#[cfg(not(target_arch = "wasm32"))]
pub(crate) use runner::runner_entry;
#[cfg(target_arch = "wasm32")]
pub(crate) use runner::step;
pub(crate) use border::{begin_across_down, begin_across_send, AcrossDown, AcrossSend, down, is_loan, received, refuse_foreign, send, unwatch, watch};
pub(crate) use meter::{admit, crowd, has_room, pass, pass_bytes, pass_wide, Free, Meter, Paced, Walk, CROWD, PER_RED, STRETCH_BITS, WIDE, WIDE_BYTES, WORD, WORDS_PER_RED};
pub(crate) use runner::Runner;
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) use runner::tests as testing;

use confined::Confined;
use crate::account::{self, Account, Line};
use crate::pad::{CachePadded, FastIdMap};
use crate::process::ProcRef;
use crate::scheduler::{self, runtime, RunQueues, TimerRef};
use crate::term::Eterm;
use std::cell::Cell;
use std::collections::HashMap;
use std::ops::{Deref, Range};
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock, Weak};

pub(crate) const REG_SHARDS: usize = 64;
const _: () = assert!(REG_SHARDS.is_power_of_two());

/// One shard of the process table. Pids are runtime-generated sequential ids, never
/// attacker-chosen keys, so the table hashes them with [`crate::pad::FastIdHasher`]
/// (rotating past the shard-selector bits of `REG_SHARDS`) instead of SipHash.
pub(crate) type ProcTable = FastIdMap<u64, ProcRef, { REG_SHARDS.trailing_zeros() }>;

/// The first pid number that is not the root scope's. A pid number is 58 bits wide
/// (`abi::IMMED2_SHIFT`); numbers are never used again, whichever scope they were given to.
const ROOT_PIDS_END: u64 = 1 << 57;

/// How many pid numbers a scope other than the root's is given at a time.
const SEGMENT: u64 = 1 << 16;

/// A process's priorities (`process::Priority`). The value a process is queued by
/// (`Shared::priority`) is its scope's [`Scope::priority_base`] plus one of these, so that the
/// comparison which bounds it also finds what does not go in a scheduler's own queue.
pub(crate) const PRIORITIES: usize = 4;

/// A namespace with its processes.
pub struct Scope {
    registry: [RwLock<ProcTable>; REG_SHARDS],
    pub(crate) next_pid: AtomicU64,
    pub(crate) priority_base: u8,
    /// Processes that keep a Wasm instance alive.
    #[cfg(target_arch = "wasm32")]
    pub(crate) user_processes: AtomicUsize,
    pub(crate) names: Mutex<HashMap<u32, Eterm>>,
    pub(crate) timer_refs: Mutex<FastIdMap<u64, TimerRef>>,
    /// The atoms made at run time, `None` in the root scope: those follow the program's own
    /// (`atom::TABLE`), as they are there before the first process.
    pub(crate) atoms: Option<crate::atom::OwnAtoms>,
    pub(crate) tables: crate::ets::Tables,
    pub(crate) terms: crate::ets::pterm::Terms,
    /// The regular expressions its processes compiled from text.
    pub(crate) patterns: crate::re::Patterns,
    /// What the scope's processes hold, `None` in the root scope: that account is there before
    /// the first process, too ([`account::root`]).
    pub(crate) account: Option<Arc<Account>>,
    /// The code for what its processes do otherwise than those of the root scope, `None` in that one.
    confined: Option<&'static Confined>,
    /// The Island whose modules its processes run besides the Mainland's, which are every scope's
    /// (`program::island_of`); 0: none.
    pub(crate) runs: u32,
    /// The modules whose NIFs its processes call.
    pub(crate) nif_modules: &'static crate::nif::NifModules,
    /// The scope itself, for what may outlive it; none is given out for the root scope, which
    /// nothing outlives.
    me: Weak<Scope>,
    /// What the scope has to be run by another one's process, `None` in the root scope.
    pub(crate) island: Option<Island>,
}

/// The part of a scope that its processes are run and ended by.
pub(crate) struct Island {
    queue: Mutex<Queue>,
    /// The process of the root scope that runs the processes of this one.
    runner: AtomicU64,
    /// The scope is to end.
    stopping: AtomicBool,
    segments: Mutex<Vec<u64>>,
    /// What may come to work in the scope without a process of it: threads, and timers ([`Stay`]).
    visitors: AtomicUsize,
    /// What its processes asked of the runner since it last looked.
    requests: Mutex<Vec<border::Request>>,
    /// What its builtins went through that has not been charged yet ([`meter`]).
    untold: AtomicU64,
    /// Nanoseconds of processor time the longest turn of a process took.
    #[cfg(test)]
    longest_turn: AtomicU64,
}

#[derive(Default)]
struct Queue {
    ready: RunQueues,
    /// The runner found nothing to run and waits: who makes a process ready wakes it.
    idle: bool,
}

/// The scopes besides the root's, by the segments of pid numbers they were given.
#[derive(Default)]
pub(crate) struct Directory {
    segments: RwLock<FastIdMap<u64, Arc<Scope>>>,
    given: AtomicU64,
    /// There since the first of them was made.
    confined: OnceLock<&'static Confined>,
}

impl Directory {
    /// The first number of a segment given to `scope`.
    fn give(&self, scope: &Arc<Scope>) -> u64 {
        let first = ROOT_PIDS_END + self.given.fetch_add(1, Ordering::Relaxed) * SEGMENT;
        assert!(first < 2 * ROOT_PIDS_END, "out of pid numbers");
        account::allocations::shared(|| self.segments.write().unwrap_or_else(|e| e.into_inner()).insert(first / SEGMENT, scope.clone()));
        first
    }

    /// Finds the scope of process number `id` and holds it.
    fn visit(&self, id: u64) -> Option<Stay> {
        let segments = self.segments.read().unwrap_or_else(|e| e.into_inner());
        // Under the lock: `Scope::close` takes the scope out of the map before it looks.
        segments.get(&(id / SEGMENT))?.stay()
    }

    fn remove(&self, segments: &[u64]) {
        let mut map = self.segments.write().unwrap_or_else(|e| e.into_inner());
        for first in segments {
            map.remove(&(first / SEGMENT));
        }
    }

    /// What there is to see of it (`rt_calls`).
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn world(&self) -> String {
        format!("{} {}", self.given.load(Ordering::SeqCst), self.segments.read().unwrap().len())
    }

    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn change(&self) {
        self.given.fetch_add(1, Ordering::SeqCst);
    }
}

impl Scope {
    /// A scope for the modules of Island `runs` that may hold `limit` bytes.
    fn limited(runs: u32, limit: u64) -> Arc<Self> {
        let scopes = &runtime().scopes;
        let account = Arc::new(Account::for_scope(limit));
        let _in = account::switch(Some(&account));
        let scope = Arc::new_cyclic(|me| Self {
            priority_base: PRIORITIES as u8,
            atoms: Some(crate::atom::OwnAtoms::new()),
            account: Some(account.clone()),
            confined: Some(&confined::CONFINED),
            runs,
            nif_modules: &crate::nif::NO_NIF_MODULES,
            me: me.clone(),
            island: Some(Island {
                queue: Default::default(),
                runner: AtomicU64::new(0),
                stopping: AtomicBool::new(false),
                segments: Default::default(),
                visitors: AtomicUsize::new(0),
                requests: Default::default(),
                untold: AtomicU64::new(0),
                #[cfg(test)]
                longest_turn: AtomicU64::new(0),
            }),
            ..Self::new(0)
        });
        scopes.confined.get_or_init(|| &confined::CONFINED);
        let first = scopes.give(&scope);
        scope.next_pid.store(first + 1, Ordering::Relaxed);
        scope.island().segments.lock().unwrap_or_else(|e| e.into_inner()).push(first);
        scope
    }

    /// The parts only a scope other than the root's has.
    pub(crate) fn island(&self) -> &Island {
        self.island.as_ref().expect("the scope is an island")
    }

    /// For one who has terms of the scope, or will work in it, and is no process of it; `None` for
    /// the root scope. The caller is in the scope, or stays in it, or found it under the lock of
    /// the [`Directory`].
    pub(crate) fn stay(&self) -> Option<Stay> {
        let scope = self.me.upgrade()?;
        self.island().visitors.fetch_add(1, Ordering::Relaxed);
        Some(Stay(Handle::new(scope)))
    }

    /// The number of a new process.
    #[inline]
    pub(crate) fn new_pid(&self) -> u64 {
        let id = self.next_pid.fetch_add(1, Ordering::Relaxed);
        // The root scope's segments follow one another. Another scope's do not: `id`, after the
        // last one's end, may be another's.
        match self.confined {
            Some(confined) if id.is_multiple_of(SEGMENT) => (confined.next_segment)(ScopeRef::new(self)),
            _ => id,
        }
    }

    /// The first run of numbers from `first` on that processes of the scope may have: of the root
    /// scope all there are, of another those of a segment. Empty after the last one.
    pub(crate) fn numbers_from(&self, first: u64) -> Range<u64> {
        let end = self.next_pid.load(Ordering::Acquire);
        let Some(island) = &self.island else {
            return first..end;
        };
        let segments = island.segments.lock().unwrap_or_else(|e| e.into_inner());
        match segments.iter().find(|&&segment| first < segment + SEGMENT) {
            Some(&segment) => first.max(segment)..end.min(segment + SEGMENT),
            None => end..end,
        }
    }

    /// Is `id` a process number of another scope?
    pub(crate) fn is_foreign(&self, id: u64) -> bool {
        match &self.island {
            None => id >= ROOT_PIDS_END,
            Some(island) => {
                let segments = island.segments.lock().unwrap_or_else(|e| e.into_inner());
                !segments.contains(&(id / SEGMENT * SEGMENT))
            }
        }
    }

    /// Is it the scope of the program itself, which may use what belongs to no scope: files, the
    /// network, the instance?
    #[inline]
    pub(crate) fn is_root(&self) -> bool {
        self.island.is_none()
    }

    pub(crate) fn account(&self) -> &Account {
        self.account.as_ref().expect("the scope is an island")
    }

    /// Bytes the scope may still take.
    pub(crate) fn room(&self) -> usize {
        self.account.as_ref().map_or(usize::MAX, |account| account.room())
    }

    /// Bytes the scope may hold.
    pub(crate) fn limit(&self) -> usize {
        self.account.as_ref().map_or(usize::MAX, |account| account.limit())
    }

    /// The scope is to end: whatever its process is doing is of no use any more.
    pub(crate) fn is_ending(&self) -> bool {
        self.island.as_ref().is_some_and(|island| island.is_stopping() || self.account().is_over())
    }

    /// A pid of the scope that no process ever has: the group leader its processes start with, so
    /// that `io` calls fail as they do when the server has ended.
    pub(crate) fn nobody(&self) -> Eterm {
        Eterm::from_pid(self.island().segments.lock().unwrap_or_else(|e| e.into_inner())[0])
    }

    /// The process that OTP 29 says made every local fun: `init`. Another scope has none, nor may
    /// its processes name the root's.
    pub(crate) fn init(&self) -> Eterm {
        if self.is_root() { Eterm::from_pid(0) } else { self.nobody() }
    }

    /// Whether its processes reach other nodes: they are the network, which only the program itself
    /// has, and not on wasm. What is sent to them is dropped otherwise, as by OTP's undistributed
    /// node, and a link or a monitor finds `noconnection`.
    pub(crate) fn reaches_nodes(&self) -> bool {
        cfg!(not(target_arch = "wasm32")) && self.is_root()
    }

    /// Whether its processes are told where in memory something is: that is the program's own
    /// business.
    pub(crate) fn sees_addresses(&self) -> bool {
        self.is_root()
    }

    /// Whether its processes may make a pid, a port, a reference or a closure out of bytes. Those of
    /// another scope have the ones they were given.
    pub(crate) fn makes_identities(&self) -> bool {
        self.is_root()
    }

    /// Whether its processes may be told of `pid`. A process of another scope that watches one of
    /// this or that started it is not to be reached for that alone.
    pub(crate) fn may_name(&self, pid: Eterm) -> bool {
        self.is_root() || refuse_foreign(pid).is_ok()
    }

    /// Gives up the numbers of a scope without processes, so that nobody finds it any more.
    /// Whether nobody stays in it either: nobody can come to after that.
    fn close(&self) -> bool {
        debug_assert_eq!(self.process_count(), 0);
        let island = self.island();
        runtime().scopes.remove(&island.segments.lock().unwrap_or_else(|e| e.into_inner()));
        island.visitors.load(Ordering::Acquire) == 0
    }

    /// Frees what is left of a scope that is closed. The caller is in the scope.
    fn dissolve(&self) {
        self.patterns.clear();
        // SAFETY: `close` waits for processes and visitors. Nothing can access
        // the tables again. Any unpublished fragments that retain this scope's
        // numeric atom ids can only be discarded without interpreting them.
        unsafe {
            self.terms.clear();
            self.atoms.as_ref().expect("an island has its own atoms").clear();
        }
        self.account().discard();
    }

    pub(crate) fn new(first_pid: u64) -> Self {
        Self {
            registry: std::array::from_fn(|_| RwLock::new(ProcTable::default())),
            next_pid: AtomicU64::new(first_pid),
            priority_base: 0,
            #[cfg(target_arch = "wasm32")]
            user_processes: Default::default(),
            names: Mutex::new(HashMap::new()),
            timer_refs: Mutex::new(FastIdMap::default()),
            atoms: None,
            tables: Default::default(),
            terms: Default::default(),
            patterns: Default::default(),
            account: None,
            confined: None,
            runs: 0,
            nif_modules: &crate::nif::NIF_MODULES,
            me: Weak::new(),
            island: None,
        }
    }

    #[inline]
    pub(crate) fn shard(&self, id: u64) -> &RwLock<ProcTable> {
        &self.registry[(id as usize) % REG_SHARDS]
    }

    pub(crate) fn shards(&self) -> &[RwLock<ProcTable>; REG_SHARDS] {
        &self.registry
    }

    /// The process or port registered as the atom `name`.
    pub(crate) fn named(&self, name: u32) -> Option<Eterm> {
        self.names.lock().unwrap_or_else(|e| e.into_inner()).get(&name).copied()
    }

    /// The live process `id` of this scope.
    pub(crate) fn find(&self, id: u64) -> Option<ProcRef> {
        self.with(id, ProcRef::clone)
    }

    /// What `f` makes of live process `id` of this scope; `None` if there is none.
    #[inline]
    pub(crate) fn with<R>(&self, id: u64, f: impl FnOnce(&ProcRef) -> R) -> Option<R> {
        let shard = self.shard(id).read().unwrap_or_else(|e| e.into_inner());
        shard.get(&id).filter(|p| p.sh.alive.load(Ordering::Acquire)).map(f)
    }

    pub(crate) fn account_lines(&self) -> &[CachePadded<Line>] {
        match &self.account {
            Some(account) => account.lines(),
            None => account::root(),
        }
    }

    pub fn process_count(&self) -> usize {
        account::processes(self.account_lines()).1
    }

    /// All live process ids.
    pub fn pids(&self) -> Vec<u64> {
        let mut v = Vec::new();
        for s in &self.registry {
            v.extend(
                s.read()
                    .unwrap_or_else(|e| e.into_inner())
                    .values()
                    .filter(|p| p.sh.alive.load(Ordering::Acquire))
                    .map(|p| p.sh.id),
            );
        }
        v.sort_unstable();
        v
    }
}

/// The first number of a new segment for `scope`, whose last one is used up.
fn next_segment(scope: ScopeRef) -> u64 {
    // One process of the scope runs at a time: nobody else takes a number now.
    let first = runtime().scopes.give(&scope.me.upgrade().expect("a live scope"));
    scope.next_pid.store(first + 2, Ordering::Relaxed);
    scope.island().segments.lock().unwrap_or_else(|e| e.into_inner()).push(first);
    first + 1
}

/// The scope process number `id` belongs to; `None` if it ended.
fn home(id: u64) -> Option<border::Visit> {
    let runtime = runtime();
    if id < ROOT_PIDS_END {
        return Some(border::Visit { scope: runtime.root(), _stay: None });
    }
    let island = runtime.scopes.visit(id)?;
    Some(border::Visit { scope: *island, _stay: Some(island) })
}

/// What `f` makes of live process `id`, whichever scope it is in; `None` if there is none.
#[cold]
pub(crate) fn with_process<R>(id: u64, f: impl FnOnce(&ProcRef) -> R) -> Option<R> {
    let visit = home(id)?;
    let _in = enter(visit.scope);
    visit.with(id, f)
}

/// Whether `pid`, a local pid, is alive, whichever scope it is in.
pub(crate) fn is_alive_anywhere(pid: Eterm) -> bool {
    scheduler::is_alive(pid) || with_process(pid.pid_id(), |_| ()).is_some()
}

/// `pr`, of a scope whose processes the schedulers do not run themselves, is runnable.
#[cold]
#[inline(never)]
pub(crate) fn make_ready(pr: ProcRef) {
    // The caller runs in the scope or holds it ([`with_process`], a timer).
    let scope = pr.scope();
    let island = scope.island();
    let prio = pr.sh.priority.load(Ordering::Relaxed) as usize % PRIORITIES;
    let mut queue = island.queue.lock().unwrap_or_else(|e| e.into_inner());
    queue.ready.push(prio, pr);
    let idle = std::mem::take(&mut queue.idle);
    drop(queue);
    if idle {
        island.wake_runner();
    }
}

impl Island {
    /// Leaves `request` to the runner, which sees to it after the turn of the process that asks.
    fn request(&self, request: border::Request) {
        self.requests.lock().unwrap_or_else(|e| e.into_inner()).push(request);
    }

    /// Has the runner look at the scope.
    pub(crate) fn wake_runner(&self) {
        // The runner is a process of the root scope, and so is the signal it gets.
        let _in = enter(runtime().root());
        let runner = runtime().root.find(self.runner.load(Ordering::Acquire));
        if let Some(runner) = runner {
            scheduler::push_signal(&runner, crate::mailbox::Signal::RequestComplete, false);
        }
    }

    /// Ends the scope: its processes do not run again, and all it holds is freed.
    pub(crate) fn stop(&self) {
        self.stopping.store(true, Ordering::SeqCst);
        self.wake_runner();
    }

    pub(crate) fn is_stopping(&self) -> bool {
        self.stopping.load(Ordering::SeqCst)
    }
}

/// A process's reference to its scope. A scope is freed only after the last of its processes,
/// so the reference is good for as long as the process (or the slice it runs in) is.
#[derive(Clone, Copy)]
pub struct ScopeRef(NonNull<Scope>);

// SAFETY: `Scope` is `Sync`, and see above for its lifetime.
unsafe impl Send for ScopeRef {}
unsafe impl Sync for ScopeRef {}

impl ScopeRef {
    pub(crate) fn new(scope: &Scope) -> Self {
        Self(NonNull::from(scope))
    }
}

impl Deref for ScopeRef {
    type Target = Scope;
    #[inline(always)]
    fn deref(&self) -> &Scope {
        // SAFETY: the scope outlives its processes.
        unsafe { self.0.as_ref() }
    }
}

/// Holds a scope other than the root's: an `Arc<Scope>`, except that the code to free a scope is in
/// [`Confined`]. What the scope holds may be gone.
struct Handle(ScopeRef);

impl Handle {
    fn new(scope: Arc<Scope>) -> Self {
        Self(ScopeRef(NonNull::new(Arc::into_raw(scope).cast_mut()).expect("an `Arc` is not null")))
    }
}

impl Drop for Handle {
    fn drop(&mut self) {
        let confined = self.0.confined.expect("the scope is an island");
        // SAFETY: the count is this handle's own, and it is gone.
        unsafe { (confined.release)(self.0) }
    }
}

impl Deref for Handle {
    type Target = ScopeRef;
    fn deref(&self) -> &ScopeRef {
        &self.0
    }
}

/// Keeps a scope other than the root's from being dissolved ([`Scope::stay`]): its memory is good,
/// and that of its terms, until this is dropped. That has to be after those terms.
pub(crate) struct Stay(Handle);

impl Clone for Stay {
    fn clone(&self) -> Self {
        self.stay().expect("the scope is an island")
    }
}

impl Drop for Stay {
    fn drop(&mut self) {
        self.island().visitors.fetch_sub(1, Ordering::Release);
    }
}

impl Deref for Stay {
    type Target = ScopeRef;
    fn deref(&self) -> &ScopeRef {
        &self.0
    }
}

unsafe fn release(scope: ScopeRef) {
    // SAFETY: the caller's.
    drop(unsafe { Arc::from_raw(scope.0.as_ptr()) });
}

/// The code for what processes of the current scope do otherwise than those of the root scope;
/// `None` in the root scope.
#[inline]
pub(crate) fn confined() -> Option<&'static Confined> {
    current().confined
}

thread_local! {
    /// The scope of the process this thread runs; none between processes.
    static CURRENT: Cell<Option<ScopeRef>> = const { Cell::new(None) };
}

/// The scope of the process this thread runs. A thread that runs none (a scheduler between two
/// processes, a service thread) works for the root scope. With a process at hand, use its
/// `scope` field.
#[inline]
pub(crate) fn current() -> ScopeRef {
    match CURRENT.with(Cell::get) {
        Some(scope) => scope,
        None => crate::scheduler::runtime().root(),
    }
}

/// Bytes the scope of the process this thread runs may still take.
#[cold]
pub(crate) fn room() -> usize {
    current().room()
}

/// The scope of the process this thread runs, if it runs one.
#[inline]
pub(crate) fn running() -> Option<ScopeRef> {
    CURRENT.with(Cell::get)
}

/// Makes `scope` the current one until the guard is dropped, and its account the one this
/// thread counts in. Scheduler threads rest in the root scope, so entering it for a process of
/// the program itself is the comparison only.
#[inline]
pub(crate) fn enter(scope: ScopeRef) -> Entered {
    if CURRENT.with(Cell::get).is_some_and(|current| current.0 == scope.0) {
        return Entered(None);
    }
    Entered(Some(switch(scope)))
}

#[cold]
#[inline(never)]
fn switch(scope: ScopeRef) -> Outside {
    settle_signals();
    Outside {
        scope: CURRENT.with(|c| c.replace(Some(scope))),
        line: account::switch(scope.account.as_deref()),
        names: crate::atom::take_name_cache(),
        tables: crate::ets::swap_recent_tables(Default::default()),
        scratch: crate::bignum::swap_scratch(Default::default()),
        terms: crate::bif_ext::swap_scratch(crate::nif::heap::Heap::new()),
    }
}

/// Makes the root scope the current one of this thread for good: what a scheduler thread does
/// before its first process.
pub(crate) fn rest_in(root: ScopeRef) {
    CURRENT.with(|c| c.set(Some(root)));
}

/// What a thread left when it entered a scope. Its caches of names go with the scope whose names
/// they are: the one it enters starts with empty ones.
struct Outside {
    scope: Option<ScopeRef>,
    line: account::Outside,
    names: crate::atom::NameCache,
    tables: crate::ets::RecentTables,
    scratch: crate::bignum::Scratch,
    terms: crate::nif::heap::Heap,
}

pub(crate) struct Entered(Option<Outside>);

impl Drop for Entered {
    #[inline]
    fn drop(&mut self) {
        if let Some(outside) = self.0.take() {
            leave(outside);
        }
    }
}

/// Charges the scope this thread is in for the signals it queued since it entered or last settled,
/// less those it took out. (The root scope's are free memory, as `mailbox` keeps it.)
fn settle_signals() {
    let bytes = crate::mailbox::signal_bytes_queued();
    if running().is_some_and(|scope| scope.account.is_some()) {
        account::other(bytes);
    }
}

#[cold]
#[inline(never)]
fn leave(outside: Outside) {
    // Before the account: the last reference to a table may be the cache's.
    drop(crate::bignum::swap_scratch(outside.scratch));
    drop(crate::bif_ext::swap_scratch(outside.terms));
    drop(crate::ets::swap_recent_tables(outside.tables));
    crate::atom::put_name_cache(outside.names);
    settle_signals();
    CURRENT.with(|c| c.set(outside.scope));
    drop(outside.line);
}

/// Whether nothing else runs in this process: the test `name` is run again in one like that. For what
/// is counted for all of a process, and for what waits for schedulers that other tests keep busy.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn alone(name: &str) -> bool {
    alone_with(name, &[])
}

#[cfg(all(test, not(target_arch = "wasm32")))]
fn alone_with(name: &str, settings: &[(&str, &str)]) -> bool {
    const ALONE: &str = "BEAMRT_ALONE";
    if std::env::var_os(ALONE).is_some() {
        return true;
    }
    let mut command = std::process::Command::new(std::env::current_exe().unwrap());
    command.args(["--exact", name, "--nocapture"]).env(ALONE, "1").envs(settings.iter().copied());
    let out = command.output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    println!("{text}");
    assert!(out.status.success() && text.contains("1 passed"), "{}", String::from_utf8_lossy(&out.stderr));
    false
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod allocation_tests {
    use super::*;
    use std::hint::black_box;

    #[test]
    fn own_atoms_grow_only_their_scope_account() {
        let names: Vec<_> = (0..4096).map(|i| format!("accounted-foreign-atom-{i:04}")).collect();
        let scope = Scope::limited(0, 16 << 20);
        let _in = enter(ScopeRef::new(&scope));
        let owner = scope.account();
        let mut staged = Account::limited(u64::MAX);
        let (start_bytes, start_blocks, _) = owner.live_allocations();
        let (staged_bytes, staged_blocks, _) = staged.live_allocations();

        // Some entries already belong to the target when decoding starts.
        let first = crate::atom::try_intern(&names[0]).unwrap();
        for name in &names[1..6] {
            crate::atom::try_intern(name).unwrap();
        }
        {
            let _borrowed = account::switch(Some(&staged));
            let before = staged.live_allocations();
            assert_eq!(crate::atom::try_intern(&names[0]).unwrap(), first);
            assert_eq!(staged.live_allocations(), before);
            for name in &names[6..100] {
                crate::atom::try_intern(name).unwrap();
            }
        }
        let after_decode = staged.live_allocations();

        // A concurrently runnable receiver can grow its table again before the
        // loan is handed off. Those first two backing allocations have now died.
        for name in &names[100..] {
            crate::atom::try_intern(name).unwrap();
        }
        let before_transfer = owner.live_allocations();
        staged.transfer(|_| {});
        assert_eq!(owner.live_allocations(), before_transfer, "transfer registered addresses that had already been freed");
        assert_eq!((after_decode.0, after_decode.1), (staged_bytes, staged_blocks));
        assert_eq!(before_transfer.1 - start_blocks, names.len() + 2);
        assert!(before_transfer.0 - start_bytes >= names.iter().map(String::len).sum::<usize>() as i64);
        assert!(scope.close());
        scope.dissolve();
        assert_eq!(owner.used(), 0);
    }

    #[test]
    fn safe_crossing_can_use_existing_atoms_only() {
        use crate::dist::etf::{Decoder, EtfError};
        use crate::nif::heap::TermHeap;

        let encoded = |name: &str| {
            let mut bytes = vec![119, u8::try_from(name.len()).unwrap()]; // SMALL_ATOM_UTF8_EXT
            bytes.extend_from_slice(name.as_bytes());
            bytes
        };
        let existing = encoded("known-accounted-atom");
        let unknown = encoded("unknown-accounted-atom");
        let scope = Scope::limited(0, 16 << 20);
        let _in = enter(ScopeRef::new(&scope));
        let id = crate::atom::try_intern("known-accounted-atom").unwrap();
        let account = scope.account();
        let mut frag = crate::heap::HeapFrag::new();
        let mut heap = TermHeap::from_alloc(&mut frag);
        let before = account.live_allocations();
        let mut decoder = Decoder::new(&existing, &mut heap);
        decoder.safe = true;
        assert_eq!(decoder.term(0).unwrap(), crate::term::Eterm::from_atom(id).0);
        assert_eq!(account.live_allocations(), before);
        let mut decoder = Decoder::new(&unknown, &mut heap);
        decoder.safe = true;
        assert!(matches!(decoder.term(0), Err(EtfError::UnknownAtom(_))));
        assert!(crate::atom::lookup("unknown-accounted-atom").is_none());
        assert!(scope.close());
        scope.dissolve();
        assert_eq!(account.used(), 0);
    }

    #[test]
    fn cooperative_copy_refusal_and_capacity_settle_the_account() {
        use crate::heap::{self, HeapFrag};
        use crate::heap::copy::{CopyStep, TermCopy};

        let mut source = HeapFrag::new();
        let item = heap::make_tuple(&mut source, &[Eterm::TRUE; 8192]);
        let root = heap::make_list(&mut source, &[item; 32]);
        let words = heap::copy_words(root).unwrap();
        let mut unfolded = root;
        for _ in 0..16 {
            unfolded = heap::make_tuple(&mut source, &[unfolded, unfolded]);
        }

        for (term, fill, refuse) in [(root, false, false), (root, true, true), (unfolded, false, true)] {
            let scope = Scope::limited(0, 3 << 20);
            let _in = enter(ScopeRef::new(&scope));
            let (initial_bytes, initial_blocks, _) = scope.account().live_allocations();
            let filler = fill.then(|| heap::Block::new((2 << 20) / size_of::<u64>()));
            let mut cursor = unsafe { TermCopy::new(term, false) };
            let measured = loop {
                let step = cursor.count(&mut 4_000);
                if step != CopyStep::Pending {
                    break step;
                }
            };
            if term == unfolded {
                assert_eq!(measured, CopyStep::Refused);
            } else {
                assert_eq!(measured, CopyStep::Ready);
                assert_eq!(cursor.words(), words);
                let output = loop {
                    let step = cursor.step(&mut 4_000);
                    if step != CopyStep::Pending {
                        break step;
                    }
                };
                assert_eq!(output, if refuse { CopyStep::Refused } else { CopyStep::Ready });
            }
            while !cursor.abort_step(&mut 17, 64) {}
            drop(cursor);
            drop(filler);
            let (bytes, blocks, _) = scope.account().live_allocations();
            assert_eq!((bytes, blocks), (initial_bytes, initial_blocks));
            assert!(scope.close());
            scope.dissolve();
            assert_eq!(scope.account().used(), 0);
        }
    }

    #[test]
    fn repeated_allocations_and_reallocations_settle_in_their_scope() {
        let scope = Scope::limited(0, 8 << 20);
        let _in = enter(ScopeRef::new(&scope));
        let account = scope.account();
        let cycle = || {
            let mut bytes = vec![1u8; black_box(333)];
            bytes.resize(black_box(2048), 2);
            bytes.truncate(17);
            bytes.shrink_to_fit();
            drop(black_box(bytes));
        };
        // Warm the table, whose backing storage is itself charged.
        cycle();
        let before = account.used();
        for _ in 0..50_000 {
            cycle();
        }
        assert_eq!(account.used(), before);
        let allocation = black_box(vec![0u8; black_box(1 << 20)]);
        assert_eq!(account.used(), before + (1 << 20));
        drop(allocation);
        assert_eq!(account.used(), before);
        assert!(scope.close());
        scope.dissolve();
        assert_eq!(account.used(), 0);
    }

    #[test]
    fn tables_timers_and_binaries_leave_only_the_warmed_caches() {
        use crate::binary::RcBinary;
        use crate::ets;
        use crate::heap::OwnedTerm;
        use crate::nif::heap::{local_pid, small, Heap};

        let scope = Scope::limited(0, 8 << 20);
        let _in = enter(ScopeRef::new(&scope));
        let account = scope.account();
        let mut heap = Heap::new();
        let tuple = heap.tuple(&[small(1), small(2)]);
        let owner = local_pid(91);
        let cycle = || {
            let table = ets::new_table(crate::atom!("lists").0, Default::default(), owner).unwrap();
            table.insert(owner, &[tuple]).unwrap();
            ets::delete_table(&table, owner).unwrap();
            ets::pterm::put(small(1), small(2));
            assert!(ets::pterm::erase(small(1)));
            ets::pterm::reap(current());
            let msg = OwnedTerm::build(|f| crate::heap::make_tuple(f, &[Eterm::OK]));
            let timer = scheduler::send_after(60_000, Eterm::NIL, msg);
            assert!(scheduler::cancel_timer(timer).is_some());
            let before = account.live_allocations().0;
            let binary = RcBinary::from_vec(black_box(vec![3; 1024]));
            assert_eq!(account.live_allocations().0 - before, 1024 + size_of::<RcBinary>() as i64);
            // SAFETY: the constructor returned one reference, held only here.
            unsafe { RcBinary::dec(binary) };
        };
        for _ in 0..64 {
            cycle();
        }
        let (live, count, _) = account.live_allocations();
        for _ in 0..10_000 {
            cycle();
        }
        let (still, still_count, storage) = account.live_allocations();
        assert_eq!((still, still_count), (live, count));
        assert_eq!(account.used(), live + storage as i64);
        drop(heap);
        assert!(scope.close());
        scope.dissolve();
        assert_eq!(account.used(), 0);
    }

    #[test]
    fn a_failed_resize_preserves_the_charge_and_the_selection_unwinds() {
        let scope = Scope::limited(0, 8 << 20);
        let _in = enter(ScopeRef::new(&scope));
        let account = scope.account();
        let mut bytes = black_box(vec![0u8; 256]);
        let before = account.used();
        {
            let _trying = crate::fatal::TryAlloc::begin();
            crate::fatal::fail_next::arm(4096);
            assert!(bytes.try_reserve_exact(4096).is_err());
        }
        assert_eq!(account.used(), before);
        let result = std::panic::catch_unwind(|| account::allocations::shared(|| panic!("unwind")));
        assert!(result.is_err());
        drop(result);
        let before = account.used();
        drop(bytes);
        assert_eq!(account.used(), before - 256);
        assert!(scope.close());
        scope.dissolve();
        assert_eq!(account.used(), 0);
    }

    #[test]
    fn closing_one_scope_leaves_the_others_charging() {
        let owner = Scope::limited(0, 8 << 20);
        for _ in 0..256 {
            let other = Scope::limited(0, 8 << 20);
            let _in = enter(ScopeRef::new(&owner));
            {
                let _other = enter(ScopeRef::new(&other));
                assert!(other.close());
                other.dissolve();
                assert_eq!(other.account().used(), 0);
            }
            let before = owner.account().used();
            let v = black_box(vec![1u8; black_box(128)]);
            assert!(owner.account().used() >= before + 128);
            drop(v);
        }
        let _in = enter(ScopeRef::new(&owner));
        assert!(owner.close());
        owner.dissolve();
        assert_eq!(owner.account().used(), 0);
    }

    // A last line of defence only. Normal paths must release storage in its
    // own scope or transfer its charge, never rely on reuse of its address.
    #[test]
    fn a_foreign_free_cannot_discount_live_storage() {
        let a = Scope::limited(0, 8 << 20);
        let b = Scope::limited(0, 8 << 20);
        let allocation = {
            let _in = enter(ScopeRef::new(&a));
            black_box(vec![0u8; black_box(1 << 20)])
        };
        let before = a.account().used();
        {
            let _in = enter(ScopeRef::new(&b));
            let other = b.account().used();
            drop(allocation);
            assert_eq!(other, b.account().used());
            assert!(b.close());
            b.dissolve();
        }
        assert_eq!(before, a.account().used());
        let allocation = {
            let _in = enter(ScopeRef::new(&a));
            black_box(vec![0u8; black_box(1 << 20)])
        };
        let charged = a.account().used();
        assert!(charged >= before);
        let owner = a.clone();
        std::thread::spawn(move || {
            let _in = enter(ScopeRef::new(&owner));
            drop(allocation);
        }).join().unwrap();
        assert_eq!(a.account().used(), charged - (1 << 20));
        let _in = enter(ScopeRef::new(&a));
        assert!(a.close());
        a.dissolve();
        assert_eq!(a.account().used(), 0);
    }
}
