//! Memory accounts: what the processes of one [`Scope`](crate::scope::Scope) hold. Every heap
//! block, off-heap binary and process is counted in the account of the scope whose process
//! makes it, and taken off in the same account. For a limited scope FailStop also records
//! Rust allocations by address. A free outside their scope conservatively leaves the charge
//! until address reuse there or teardown (see [`allocations`]).
//!
//! An account is one or more lines of counters. A thread writes to one line, whose address it
//! keeps ([`LINE`], set when it enters a scope), so counting costs the same in every scope: the
//! root scope's account has a line per thread stripe ([`ROOT`]) and no limit, the account of
//! any other scope has a single line, which holds its limit.

use crate::pad::{stripe, CachePadded, STRIPES};
use std::cell::Cell;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
pub(crate) mod allocations;

/// Bytes of one kind, and how many of them there may be before the account is looked at as a whole
/// ([`Line::pass_mark`]).
struct Gauge {
    live: AtomicI64,
    mark: AtomicI64,
}

impl Gauge {
    const fn new(mark: i64) -> Self {
        Self { live: AtomicI64::new(0), mark: AtomicI64::new(mark) }
    }

    /// Adds `delta` bytes; whether the mark was passed.
    #[inline]
    fn grow(&self, delta: i64) -> bool {
        self.live.fetch_add(delta, Ordering::Relaxed) + delta > self.mark.load(Ordering::Relaxed)
    }

    /// Adds `delta` bytes that pass no mark: fewer than none, or as many as another account had.
    #[inline]
    fn shift(&self, delta: i64) {
        self.live.fetch_add(delta, Ordering::Relaxed);
    }

    #[inline]
    fn live(&self) -> i64 {
        self.live.load(Ordering::Relaxed)
    }
}

/// Counters of one kind of allocation. The live count is `calls - frees`.
pub(crate) struct Tally {
    bytes: Gauge,
    calls: AtomicU64,
    frees: AtomicU64,
}

/// Sums of [`Tally`]s.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct Totals {
    pub count: u64,
    pub bytes: u64,
    pub calls: u64,
    pub frees: u64,
}

impl Tally {
    pub(crate) const fn new(mark: i64) -> Self {
        Self { bytes: Gauge::new(mark), calls: AtomicU64::new(0), frees: AtomicU64::new(0) }
    }

    /// Counts an allocation; whether the mark was passed.
    #[inline]
    pub(crate) fn add(&self, bytes: i64) -> bool {
        self.calls.fetch_add(1, Ordering::Relaxed);
        self.bytes.grow(bytes)
    }

    #[inline]
    pub(crate) fn sub(&self, bytes: i64) {
        self.bytes.live.fetch_sub(bytes, Ordering::Relaxed);
        self.frees.fetch_add(1, Ordering::Relaxed);
    }

    /// Adds `delta` bytes to what is live, without a look at the mark.
    #[inline]
    pub(crate) fn shift(&self, delta: i64) {
        self.bytes.shift(delta);
    }

    pub(crate) fn totals<'a>(tallies: impl Iterator<Item = &'a Tally>) -> Totals {
        let (mut bytes, mut calls, mut frees) = (0i64, 0u64, 0u64);
        for tally in tallies {
            bytes += tally.bytes.live();
            calls += tally.calls.load(Ordering::Relaxed);
            frees += tally.frees.load(Ordering::Relaxed);
        }
        Totals { count: calls.saturating_sub(frees), bytes: bytes.max(0) as u64, calls, frees }
    }
}

/// One line of an account. The first 64 bytes are all that counting heap blocks and binaries
/// touches.
#[repr(C)]
pub(crate) struct Line {
    blocks: Tally,
    binaries: Tally,
    /// Bytes that are in neither: process records and stacks, and what only accounts with a
    /// limit are charged for (the runtime's own structures).
    other: Gauge,
    spawned: AtomicU64,
    ended: AtomicU64,
    /// The bytes the account may hold.
    limit: i64,
    /// The most bytes it was seen to hold.
    peak: AtomicI64,
    /// The limit was passed: the scope ends.
    over: AtomicBool,
}

const _: () = assert!(std::mem::offset_of!(Line, other) == 64);

/// The peak of an account with a limit is known to within this part of the limit.
const PEAK_STEPS: i64 = 64;

impl Line {
    const fn new(limit: i64) -> Self {
        // Without a limit there is nothing to look at, and no mark is ever passed.
        let mark = if limit == i64::MAX { i64::MAX } else { 0 };
        Self {
            blocks: Tally::new(mark),
            // A binary takes ownership of allocations made through FailStop.
            // Reuse the mark test to do that transfer only in limited accounts.
            binaries: Tally::new(if limit == i64::MAX { mark } else { i64::MIN }),
            other: Gauge::new(mark),
            spawned: AtomicU64::new(0),
            ended: AtomicU64::new(0),
            limit,
            peak: AtomicI64::new(0),
            over: AtomicBool::new(false),
        }
    }

    fn gauges(&self) -> [&Gauge; 3] {
        [&self.blocks.bytes, &self.binaries.bytes, &self.other]
    }

    /// Bytes held now.
    fn used(&self) -> i64 {
        self.gauges().iter().map(|gauge| gauge.live()).sum()
    }

    /// Bytes of one kind passed their mark. The marks are set anew so that, with all three
    /// reached, the account holds no more than its limit, nor much more than its peak.
    #[cold]
    #[inline(never)]
    fn pass_mark(&self) {
        let used = self.used();
        self.peak.fetch_max(used, Ordering::Relaxed);
        let room = (self.limit - used).clamp(0, self.limit / PEAK_STEPS);
        for gauge in [&self.blocks.bytes, &self.other] {
            gauge.mark.store(gauge.live() + room / 3, Ordering::Relaxed);
        }
        if used > self.limit {
            self.pass_limit();
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn pass_limit(&self) {
        self.over.store(true, Ordering::Release);
        let ctx = RUNNING.with(Cell::get);
        if !ctx.is_null() {
            // SAFETY: the process this thread runs (`preempt_at_limit`), in one of its calls.
            unsafe { (*ctx).reds_left = 0 };
        }
    }

    #[inline]
    fn block_new(&self, bytes: i64) {
        if self.blocks.add(bytes) {
            self.pass_mark();
        }
    }

    #[inline]
    fn binary_new<const N: usize>(&self, bytes: i64, adopted: [*mut u8; N]) {
        if self.binaries.add(bytes) {
            for ptr in adopted {
                allocations::freeing(ptr);
            }
            self.pass_mark();
        }
    }

    #[inline]
    fn binary_resized(&self, delta: i64) {
        if self.binaries.bytes.grow(delta) {
            self.pass_mark();
        }
    }

    /// Takes over what `made` counts.
    fn merge(&self, made: &Line) {
        for (tally, made) in [(&self.blocks, &made.blocks), (&self.binaries, &made.binaries)] {
            tally.shift(made.bytes.live());
            tally.calls.fetch_add(made.calls.load(Ordering::Relaxed), Ordering::Relaxed);
            tally.frees.fetch_add(made.frees.load(Ordering::Relaxed), Ordering::Relaxed);
        }
        self.other.shift(made.other.live());
        // What another scope lent is taken off before it is here. Whoever allocated meanwhile saw too little.
        if self.limit != i64::MAX {
            self.pass_mark();
        }
    }

    #[inline]
    pub(crate) fn add_other(&self, delta: i64) {
        if self.other.grow(delta) {
            self.pass_mark();
        }
    }
}

/// An account: the lines its memory is counted in.
pub(crate) struct Account<const LINES: usize = 1> {
    lines: [CachePadded<Line>; LINES],
    register: std::sync::Mutex<allocations::Register>,
}

/// The root scope's account. It is there before the runtime: what threads allocate outside
/// any scope is counted here too.
static ROOT: Account<STRIPES> = Account::new(i64::MAX);

/// The root scope's lines.
pub(crate) fn root() -> &'static [CachePadded<Line>] {
    &ROOT.lines
}

impl<const LINES: usize> Account<LINES> {
    const fn new(limit: i64) -> Self {
        let mut lines = [const { CachePadded::new(Line::new(0)) }; LINES];
        let mut i = 0;
        while i < LINES {
            lines[i].0 = Line::new(limit);
            i += 1;
        }
        Self { lines, register: std::sync::Mutex::new(allocations::Register::new()) }
    }

    pub(crate) fn lines(&self) -> &[CachePadded<Line>] {
        &self.lines
    }
}

impl Account {
    /// An account that may hold `limit` bytes.
    pub(crate) fn limited(limit: u64) -> Self {
        let account = Self::new(limit.min((i64::MAX - 1) as u64) as i64);
        // On Darwin std pins a pthread mutex in a Box on its first lock.
        // Initialize it before selecting this account in the global allocator.
        drop(account.register.lock().unwrap_or_else(|e| e.into_inner()));
        account
    }

    pub(crate) fn line(&self) -> &Line {
        &self.lines[0]
    }

    /// Bytes held now.
    pub(crate) fn used(&self) -> i64 {
        self.line().used()
    }

    /// Bytes held in neither heap blocks nor binaries.
    #[cfg(test)]
    pub(crate) fn other(&self) -> i64 {
        self.line().other.live()
    }

    /// The most bytes it held at any time, to within a part of the limit ([`PEAK_STEPS`]).
    pub(crate) fn peak(&self) -> i64 {
        self.line().peak.load(Ordering::Relaxed).max(self.used())
    }

    /// Bytes it may hold.
    pub(crate) fn limit(&self) -> usize {
        bytes_of(self.line().limit)
    }

    /// Bytes it may still take.
    pub(crate) fn room(&self) -> usize {
        bytes_of(self.line().limit - self.used())
    }

    /// Whether the account passed its limit at any time.
    pub(crate) fn is_over(&self) -> bool {
        self.line().over.load(Ordering::Acquire)
    }
}

#[cold]
#[inline(never)]
pub(crate) fn blocks(lines: &[CachePadded<Line>]) -> Totals {
    Tally::totals(lines.iter().map(|line| &line.blocks))
}

#[cold]
#[inline(never)]
pub(crate) fn binaries(lines: &[CachePadded<Line>]) -> Totals {
    Tally::totals(lines.iter().map(|line| &line.binaries))
}

/// Processes ever made in an account, and those of them that have not ended.
#[cold]
#[inline(never)]
pub(crate) fn processes(lines: &[CachePadded<Line>]) -> (u64, usize) {
    // `ended` first: a process that ends between the two sums is counted as alive.
    let ended: u64 = lines.iter().map(|line| line.ended.load(Ordering::SeqCst)).sum();
    let spawned: u64 = lines.iter().map(|line| line.spawned.load(Ordering::SeqCst)).sum();
    (spawned, spawned.saturating_sub(ended) as usize)
}

thread_local! {
    /// The process of a scope with a limit this thread runs, null if it runs none.
    static RUNNING: Cell<*mut crate::process::ProcessCtx> = const { Cell::new(std::ptr::null_mut()) };
    /// The line this thread counts in; none until it counts for the first time.
    static LINE: Cell<Option<NonNull<Line>>> = const { Cell::new(None) };
}

#[inline]
fn line() -> &'static Line {
    match LINE.with(Cell::get) {
        // SAFETY: a line of `ROOT`, or of the account of the scope this thread is in, which
        // outlives its stay (`scope::enter`). Callers here use it at once.
        Some(line) => unsafe { line.as_ref() },
        None => own_line(),
    }
}

#[cold]
#[inline(never)]
fn own_line() -> &'static Line {
    let line: &'static Line = &ROOT.lines[stripe()];
    LINE.with(|l| l.set(Some(NonNull::from(line))));
    line
}

/// The limit of the account that this thread charges: none for what is made for another scope, which
/// its sender pays.
pub(crate) fn limit() -> usize {
    bytes_of(line().limit)
}

/// Checks the account that the allocation will actually be posted to.
pub(crate) fn has_room(bytes: usize) -> bool {
    let line = line();
    if line.limit == i64::MAX || bytes <= bytes_of(line.limit.saturating_sub(line.used())) {
        return true;
    }
    line.pass_limit();
    false
}

/// `n` bytes, none if it is negative. A limit may be more than an address space has.
fn bytes_of(n: i64) -> usize {
    usize::try_from(n.max(0)).unwrap_or(usize::MAX)
}

pub(crate) struct Outside {
    line: Option<NonNull<Line>>,
    _allocations: allocations::Previous,
}

impl Drop for Outside {
    fn drop(&mut self) {
        LINE.with(|l| l.set(self.line));
    }
}

/// Restore both kinds of accounting together, also on unwind.
pub(crate) fn switch(account: Option<&Account>) -> Outside {
    let line = account.map(|account| NonNull::from(account.line()));
    Outside { line: LINE.with(|l| l.replace(line)), _allocations: allocations::select(account) }
}

/// Preempt this process at its next reduction if an allocation goes over
/// budget. The runner holds the process alive through the last destructor of
/// its turn. Restore the pointer also when the turn unwinds.
pub(crate) fn preempt_at_limit<T>(ctx: *mut crate::process::ProcessCtx, f: impl FnOnce() -> T) -> T {
    struct Restore(*mut crate::process::ProcessCtx);
    impl Drop for Restore {
        fn drop(&mut self) {
            RUNNING.with(|running| running.set(self.0));
        }
    }
    let _restore = Restore(RUNNING.with(|running| running.replace(ctx)));
    f()
}

/// Charges the process of [`preempt_at_limit`] reductions for work of a builtin's; those it has
/// left, less than none if the builtin goes on beyond its turn.
pub(crate) fn charge_running(reds: i64) -> i64 {
    let ctx = RUNNING.with(Cell::get);
    if ctx.is_null() {
        return 0;
    }
    // SAFETY: as in `Line::pass_limit`.
    unsafe {
        (*ctx).reds_left -= reds;
        (*ctx).reds_left
    }
}

/// A `heap::Block` of `bytes` came into use.
#[inline]
pub(crate) fn block_new(bytes: usize) {
    line().block_new(bytes as i64);
}

/// A `heap::Block` of `bytes` was released.
#[inline]
pub(crate) fn block_drop(bytes: usize) {
    line().blocks.sub(bytes as i64);
}

/// A live block shrank in place by `delta` bytes.
#[inline]
pub(crate) fn block_resized(delta: i64) {
    line().blocks.shift(delta);
}

/// A refc binary of `bytes` (header included) was created.
#[inline]
pub(crate) fn binary_new<const N: usize>(bytes: usize, adopted: [*mut u8; N]) {
    line().binary_new(bytes as i64, adopted);
}

/// A refc binary of `bytes` was freed.
#[inline]
pub(crate) fn binary_drop(bytes: usize) {
    line().binaries.sub(bytes as i64);
}

/// A refc binary's payload grew by `delta` bytes.
#[inline]
pub(crate) fn binary_resized(delta: i64) {
    line().binary_resized(delta);
}

/// Memory of another kind was taken (`delta > 0`) or given back.
#[inline]
pub(crate) fn other(delta: i64) {
    line().add_other(delta);
}

/// Charges `account` (the root scope's when `None`), whichever this thread counts in.
pub(crate) fn charge(account: Option<&Account>, delta: i64) {
    match account {
        Some(account) => account.line().add_other(delta),
        None => ROOT.lines[stripe()].add_other(delta),
    }
}

/// A process was made, with `bytes` outside its heap.
#[inline]
pub(crate) fn process_new(bytes: usize) {
    let line = line();
    line.spawned.fetch_add(1, Ordering::Relaxed);
    line.add_other(bytes as i64);
}

/// A process gave back its memory, `bytes` of it outside its heap.
#[inline]
pub(crate) fn process_ended(bytes: usize) {
    let line = line();
    line.other.shift(-(bytes as i64));
    line.ended.fetch_add(1, Ordering::Relaxed);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_allocation_and_its_free_restore_the_counts() {
        let tally = Tally::new(i64::MAX);
        tally.add(4096);
        tally.add(64);
        tally.shift(64);
        let during = Tally::totals([&tally].into_iter());
        assert_eq!((during.count, during.bytes), (2, 4224));
        tally.sub(128);
        tally.sub(4096);
        let after = Tally::totals([&tally].into_iter());
        assert_eq!(after, Totals { count: 0, bytes: 0, calls: 2, frees: 2 });
    }

    #[test]
    fn an_account_is_over_once_what_it_holds_passes_its_limit() {
        let account = Account::limited(1000);
        let before = switch(Some(&account));
        block_new(400);
        binary_new(400, []);
        other(200);
        assert_eq!((account.used(), account.is_over()), (1000, false));
        assert!((1000 - 1000 / PEAK_STEPS..=1000).contains(&account.peak()), "{}", account.peak());
        binary_resized(1);
        assert!(account.is_over());
        block_drop(400);
        binary_drop(401);
        other(-200);
        process_new(10);
        process_new(10);
        process_ended(10);
        drop(before);
        assert_eq!(account.used(), 10);
        assert_eq!(processes(account.lines()), (2, 1));
        assert_eq!(blocks(account.lines()), Totals { count: 0, bytes: 0, calls: 1, frees: 1 });
        assert!(account.is_over(), "going back under the limit does not undo it");
    }

    /// A loan is taken off before what was lent is there. What another thread allocates in between
    /// is looked at again.
    #[test]
    fn what_is_allocated_while_a_loan_arrives_counts_against_the_limit() {
        const MB: usize = 1 << 20;
        for (more, over) in [(6 * MB, false), (8 * MB, true)] {
            let receiver = Account::limited(9 * MB as u64);
            receiver.line().add_other(2 * MB as i64);
            let mut made = Account::limited(u64::MAX);
            {
                let _in = switch(Some(&made));
                block_new(8 * MB);
            }
            let _in = switch(Some(&receiver));
            made.transfer(|bytes| {
                other(-bytes);
                let meanwhile = || {
                    let _in = switch(Some(&receiver));
                    block_new(more);
                };
                allocations::shared(|| std::thread::scope(|threads| drop(threads.spawn(meanwhile))));
            });
            assert_eq!(receiver.used(), (2 * MB + more) as i64);
            assert_eq!(receiver.is_over(), over);
        }
    }

    #[test]
    fn a_thread_counts_in_the_root_account_again_after_a_scope() {
        let account = Account::limited(1 << 30);
        let ours = || root().iter().map(|line| &line.0 as *const Line).collect::<Vec<_>>();
        assert!(ours().contains(&(line() as *const Line)));
        let before = switch(Some(&account));
        assert!(std::ptr::eq(line(), account.line()));
        drop(before);
        assert!(ours().contains(&(line() as *const Line)));
    }
}
