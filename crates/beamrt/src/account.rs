//! Memory accounts: what the processes of one [`Scope`](crate::scope::Scope) hold. Every heap
//! block, off-heap binary and process is counted in the account of the scope whose process
//! makes it, and taken off in the same account. A scope with a limit has slabs and carriers of its
//! own for its small heap blocks and for binaries of a page to half a mebibyte, and is charged for
//! these instead (`heap::storage`).
//! FailStop also records its Rust allocations by address. A free outside their scope conservatively
//! leaves the charge until address reuse there or teardown (see [`allocations`]).
//!
//! An account is one or more lines of counters. A thread writes to one line, whose address it
//! keeps ([`LINE`], set when it enters a scope), so counting costs the same in every scope: the
//! root scope's account has a line per thread stripe ([`ROOT`]) and no limit, the account of
//! any other scope has a single line, which holds its limit.

use crate::pad::{stripe, CachePadded, STRIPES};
use std::cell::Cell;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, AtomicUsize, Ordering};
#[cfg(all(not(target_arch = "wasm32"), not(miri)))]
use crate::heap::storage::Storage;
pub(crate) mod allocations;

/// Counters of one kind of allocation. The live count is `calls - frees`.
pub(crate) struct Tally {
    bytes: AtomicI64,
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
    pub(crate) const fn new() -> Self {
        Self { bytes: AtomicI64::new(0), calls: AtomicU64::new(0), frees: AtomicU64::new(0) }
    }

    #[inline]
    pub(crate) fn add(&self, bytes: i64) {
        self.calls.fetch_add(1, Ordering::Relaxed);
        self.shift(bytes);
    }

    #[inline]
    pub(crate) fn sub(&self, bytes: i64) {
        self.shift(-bytes);
        self.frees.fetch_add(1, Ordering::Relaxed);
    }

    /// Adds `delta` bytes to what is live.
    #[inline]
    pub(crate) fn shift(&self, delta: i64) {
        self.bytes.fetch_add(delta, Ordering::Relaxed);
    }

    pub(crate) fn totals<'a>(tallies: impl Iterator<Item = &'a Tally>) -> Totals {
        let (mut bytes, mut calls, mut frees) = (0i64, 0u64, 0u64);
        for tally in tallies {
            bytes += tally.bytes.load(Ordering::Relaxed);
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
    /// What there is of these two kinds, for who asks. No limit is held against it.
    blocks: Tally,
    binaries: Tally,
    /// With a limit: all bytes the account holds. Everything that happens to them is one step
    /// here, by the bytes the account then holds more or less, so that whoever reads it at any
    /// time, on whatever thread, reads what was held at that time.
    /// Without: bytes of neither kind (process records and stacks).
    held: AtomicI64,
    limited: bool,
    /// The bytes the account may hold.
    limit: i64,
    /// The most bytes it held.
    peak: AtomicI64,
    spawned: AtomicU64,
    ended: AtomicU64,
    /// The limit was passed: the scope ends.
    over: AtomicBool,
    /// The scope was told to end.
    stopped: AtomicBool,
    /// Words that builtins went through and that have not been charged yet (`scope::meter`).
    pub(crate) unpolled: AtomicUsize,
    /// By how many bytes the containers are larger than the blocks and binaries in them.
    #[cfg(test)]
    slack: AtomicI64,
}

const _: () = assert!(std::mem::offset_of!(Line, limit) == 64);

impl Line {
    const fn new(limit: i64) -> Self {
        Self {
            blocks: Tally::new(),
            binaries: Tally::new(),
            held: AtomicI64::new(0),
            limited: limit != i64::MAX,
            limit,
            peak: AtomicI64::new(0),
            spawned: AtomicU64::new(0),
            ended: AtomicU64::new(0),
            over: AtomicBool::new(false),
            stopped: AtomicBool::new(false),
            unpolled: AtomicUsize::new(0),
            #[cfg(test)]
            slack: AtomicI64::new(0),
        }
    }

    /// The containers grew by `grown` bytes, or went. (See `heap::storage`.)
    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    pub(crate) fn post_container(&self, grown: i64) {
        self.post(grown);
        self.slacken(grown);
    }

    /// For tests, which tell apart what an account holds.
    #[inline]
    fn slacken(&self, _bytes: i64) {
        #[cfg(test)]
        self.slack.fetch_add(_bytes, Ordering::Relaxed);
    }

    /// The account holds `delta` bytes more, all that one event adds and takes together.
    #[inline]
    pub(crate) fn post(&self, delta: i64) {
        let held = self.held.fetch_add(delta, Ordering::Relaxed) + delta;
        if self.limited {
            #[cfg(all(test, not(target_arch = "wasm32")))]
            unasked::look(delta, held - self.limit);
            self.look(held);
        }
    }

    #[cold]
    #[inline(never)]
    fn look(&self, held: i64) {
        self.peak.fetch_max(held, Ordering::Relaxed);
        if held > self.limit {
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
            let slot = unsafe { &(*ctx).reds_left };
            slot.set(slot.get().min(0));
        }
    }

    /// Whoever holds the account is to end: what it does is of no use any more.
    pub(crate) fn is_ending(&self) -> bool {
        self.over.load(Ordering::Acquire) || self.stopped.load(Ordering::SeqCst)
    }

    /// The bytes the account may hold.
    pub(crate) fn limit(&self) -> usize {
        bytes_of(self.limit)
    }

    /// What lies in a container is held with the container (`heap::storage`).
    #[cold]
    #[inline(never)]
    fn post_block(&self, bytes: usize, sign: i64) {
        let bytes = sign * bytes as i64;
        match crate::heap::in_container(bytes.unsigned_abs() as usize / 8) {
            true => self.slacken(-bytes),
            false => self.post(bytes),
        }
    }

    /// A binary takes over allocations that are in the account's register already.
    #[cold]
    #[inline(never)]
    fn post_binary(&self, bytes: i64, adopted: &[*mut u8]) {
        self.post(bytes - adopted.iter().map(|&ptr| allocations::adopt(ptr)).sum::<i64>());
    }

    /// Takes over what `made` counts, by which this account holds `net` bytes more.
    fn merge(&self, made: &Line, net: i64) {
        for (tally, made) in [(&self.blocks, &made.blocks), (&self.binaries, &made.binaries)] {
            tally.shift(made.bytes.load(Ordering::Relaxed));
            tally.calls.fetch_add(made.calls.load(Ordering::Relaxed), Ordering::Relaxed);
            tally.frees.fetch_add(made.frees.load(Ordering::Relaxed), Ordering::Relaxed);
        }
        self.post(net);
    }
}

/// An account: the lines its memory is counted in.
pub(crate) struct Account<const LINES: usize = 1> {
    lines: [CachePadded<Line>; LINES],
    register: std::sync::Mutex<allocations::Register>,
    /// What the scope of the account keeps its blocks in. Accounts of no scope have none.
    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    storage: Option<Box<Storage>>,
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
        Self {
            lines,
            register: std::sync::Mutex::new(allocations::Register::new()),
            #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
            storage: None,
        }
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

    #[cfg(all(not(target_arch = "wasm32"), not(miri)))]
    #[inline]
    pub(crate) fn storage(&self) -> Option<&Storage> {
        self.storage.as_deref()
    }

    /// Bytes held now.
    pub(crate) fn used(&self) -> i64 {
        self.line().held.load(Ordering::Relaxed)
    }

    /// Bytes held by what is live, not by the room in containers.
    #[cfg(test)]
    fn live(&self) -> i64 {
        self.used() - self.line().slack.load(Ordering::Relaxed)
    }

    /// Bytes held besides those of heap blocks, binaries and the containers these lie in.
    #[cfg(test)]
    pub(crate) fn other(&self) -> i64 {
        let line = self.line();
        self.live() - line.blocks.bytes.load(Ordering::Relaxed) - line.binaries.bytes.load(Ordering::Relaxed)
    }

    /// The most bytes it held at any time.
    pub(crate) fn peak(&self) -> i64 {
        self.line().peak.load(Ordering::Relaxed)
    }

    /// Bytes it may hold.
    pub(crate) fn limit(&self) -> usize {
        self.line().limit()
    }

    /// Bytes it may still take.
    pub(crate) fn room(&self) -> usize {
        bytes_of(self.line().limit.saturating_sub(self.used()))
    }

    /// Whether the account passed its limit at any time.
    pub(crate) fn is_over(&self) -> bool {
        self.line().over.load(Ordering::Acquire)
    }

    /// Has the scope of the account end.
    pub(crate) fn stop(&self) {
        self.line().stopped.store(true, Ordering::SeqCst);
    }

    pub(crate) fn is_stopped(&self) -> bool {
        self.line().stopped.load(Ordering::SeqCst)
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
    /// The process this thread runs, null if it runs none.
    static RUNNING: Cell<*mut crate::process::ProcessCtx> = const { Cell::new(std::ptr::null_mut()) };
    /// The line this thread counts in; none until it counts for the first time.
    static LINE: Cell<Option<NonNull<Line>>> = const { Cell::new(None) };
}

/// The line this thread counts in: that of the scope it is in, or of what is made for another one, which
/// its sender pays.
#[inline]
pub(crate) fn line() -> &'static Line {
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

/// Checks the account that the allocation will actually be posted to.
pub(crate) fn has_room(bytes: usize) -> bool {
    let roomy = bytes <= room();
    if !roomy {
        line().pass_limit();
    }
    #[cfg(all(test, not(target_arch = "wasm32")))]
    unasked::asked(bytes, roomy);
    roomy
}

/// `bytes`, or half of those that are left in that account if they are fewer.
pub(crate) fn at_most_half(bytes: usize) -> usize {
    let bytes = bytes.min(room() / 2);
    #[cfg(all(test, not(target_arch = "wasm32")))]
    unasked::asked(bytes, true);
    bytes
}

/// The bytes that are left in that account.
pub(crate) fn room() -> usize {
    let line = line();
    if line.limited {
        bytes_of(line.limit.saturating_sub(line.held.load(Ordering::Relaxed)))
    } else {
        usize::MAX
    }
}

/// `n` bytes, none if it is negative. A limit may be more than an address space has.
fn bytes_of(n: i64) -> usize {
    usize::try_from(n.max(0)).unwrap_or(usize::MAX)
}

pub(crate) struct Outside {
    line: Option<NonNull<Line>>,
    _allocations: allocations::Previous,
    _pool: Option<crate::heap::PoolAside>,
}

impl Drop for Outside {
    fn drop(&mut self) {
        LINE.with(|l| l.set(self.line));
    }
}

/// Restore both kinds of accounting, and the thread's pool of blocks, together, also on unwind.
pub(crate) fn switch(account: Option<&Account>) -> Outside {
    let line = account.map(|account| NonNull::from(account.line()));
    Outside {
        line: LINE.with(|l| l.replace(line)),
        _allocations: allocations::select(account),
        _pool: account.map(|_| crate::heap::set_pool_aside()),
    }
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

/// A scheduler may publish its process before returning from the closure.
/// From publication on, only its next owner can touch the context.
#[inline]
pub(crate) fn leave_running() {
    RUNNING.with(|slot| slot.set(core::ptr::null_mut()));
}

/// Charges the process of [`preempt_at_limit`] reductions for work of a builtin's; those it has
/// left, less than none if the builtin goes on beyond its turn.
#[inline]
pub(crate) fn charge_running(current: Option<&crate::process::ProcessCtx>, reds: i64) -> i64 {
    // A caller holding the context already (also tests and embedders outside
    // a scheduler) neither aliases it via RUNNING nor needs a TLS lookup.
    let slot = if let Some(ctx) = current {
        &ctx.reds_left
    } else {
        let ctx = RUNNING.with(Cell::get);
        if ctx.is_null() {
            return 0;
        }
        // SAFETY: as in Line::pass_limit. Borrow just the Cell: the
        // caller can hold mutable references to other fields.
        unsafe { &(*ctx).reds_left }
    };
    let left = slot.get().saturating_sub(reds);
    slot.set(left);
    left
}

/// A `heap::Block` of `bytes` came into use.
#[inline]
pub(crate) fn block_new(bytes: usize) {
    let line = line();
    line.blocks.add(bytes as i64);
    if line.limited {
        line.post_block(bytes, 1);
    }
}

/// A `heap::Block` of `bytes` was released.
#[inline]
pub(crate) fn block_drop(bytes: usize) {
    line().blocks.sub(bytes as i64);
}

/// The memory of a released block is not put into a pool of small blocks. Those pools are closed in
/// a scope with a limit: this is where all its blocks come.
#[inline]
pub(crate) fn block_gone(bytes: usize) {
    let line = line();
    if line.limited {
        line.post_block(bytes, -1);
    }
}

/// A live block, which is in no container, shrank in place by `delta` bytes.
#[inline]
pub(crate) fn block_resized(delta: i64) {
    let line = line();
    line.blocks.shift(delta);
    if line.limited {
        line.post(delta);
    }
}

/// A refc binary of `bytes` (header included) was created, `contained` of which lie in a
/// container; `adopted` are the allocations it is made of.
#[inline]
pub(crate) fn binary_new<const N: usize>(bytes: usize, contained: usize, adopted: [*mut u8; N]) {
    let line = line();
    line.binaries.add(bytes as i64);
    if line.limited {
        line.slacken(-(contained as i64));
        line.post_binary((bytes - contained) as i64, &adopted);
    }
}

/// A refc binary of `bytes`, `contained` of them in a container, was freed.
#[inline]
pub(crate) fn binary_drop(bytes: usize, contained: usize) {
    let line = line();
    line.binaries.sub(bytes as i64);
    if line.limited {
        line.slacken(contained as i64);
        line.post(-((bytes - contained) as i64));
    }
}

/// A refc binary's payload grew by `delta` bytes, those outside a container by `loose`.
#[inline]
pub(crate) fn binary_resized(delta: i64, loose: i64) {
    let line = line();
    line.binaries.shift(delta);
    if line.limited {
        line.slacken(loose - delta);
        line.post(loose);
    }
}

/// Memory of another kind was taken (`delta > 0`) or given back.
#[inline]
pub(crate) fn other(delta: i64) {
    line().post(delta);
}

/// Charges `account` (the root scope's when `None`), whichever this thread counts in.
pub(crate) fn charge(account: Option<&Account>, delta: i64) {
    match account {
        Some(account) => account.line().post(delta),
        None => ROOT.lines[stripe()].post(delta),
    }
}

/// A process was made, with `bytes` outside its heap.
#[inline]
pub(crate) fn process_new(bytes: usize) {
    let line = line();
    line.spawned.fetch_add(1, Ordering::Relaxed);
    line.post(bytes as i64);
}

/// A process gave back its memory, `bytes` of it outside its heap.
#[inline]
pub(crate) fn process_ended(bytes: usize) {
    let line = line();
    line.post(-(bytes as i64));
    line.ended.fetch_add(1, Ordering::Relaxed);
}

/// Whether what this thread makes counts against a limit.
#[inline]
pub(crate) fn is_limited() -> bool {
    line().limited
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The storage of a scope goes with its last block, whoever frees it when.
    #[cfg(not(miri))]
    #[test]
    fn a_block_keeps_the_storage_it_lies_in() {
        use crate::binary::RcBinary;
        use crate::heap::Block;
        let account = Account::for_scope(1 << 20);
        let page = crate::sys::memory::binary_carriers().page();
        let inside = switch(Some(&account));
        let (small, medium, run) = (Block::new(4), Block::new(2584), RcBinary::from_vec(vec![1; page]));
        assert_eq!(account.storage().unwrap().census(), (1, 1));
        // Pages: one of the slab; of the carrier the first, six of the block or two, and one.
        let block = ((2584 + 2) * 8usize).div_ceil(page);
        let containers = ((1 + 1 + block + 1) * page) as i64;
        let held = || account.used() - account.registered();
        // The binary itself is not in the carrier.
        assert_eq!(held(), containers + size_of::<RcBinary>() as i64);
        // The last ones stay until the scope ends, and are charged.
        drop(small);
        // SAFETY: the one reference.
        unsafe { RcBinary::dec(run) };
        assert_eq!(account.storage().unwrap().census(), (1, 1));
        assert_eq!(held(), containers);
        account.discard();
        assert_eq!(account.storage().unwrap().census(), (0, 1));
        assert_eq!(held(), containers - page as i64);
        drop(inside);
        let there = std::sync::Arc::downgrade(&account);
        drop(account);
        assert_eq!(there.strong_count(), 1);
        // A thread outside any scope keeps it in its pool, as long as that has room and the thread lives.
        std::thread::spawn(move || drop(medium)).join().unwrap();
        assert_eq!(there.strong_count(), 0);
    }

    #[test]
    fn an_allocation_and_its_free_restore_the_counts() {
        let tally = Tally::new();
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
        binary_new(400, 0, []);
        other(200);
        assert_eq!((account.used(), account.is_over()), (1000, false));
        assert_eq!(account.peak(), 1000);
        binary_resized(1, 1);
        assert!(account.is_over());
        block_drop(400);
        block_gone(400);
        binary_drop(401, 0);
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

    /// What was lent never counts for the receiver, not for a moment: what another thread allocates
    /// while it arrives is looked at as at any time.
    #[test]
    fn what_is_allocated_while_a_loan_arrives_counts_against_the_limit() {
        const MB: usize = 1 << 20;
        for (more, over) in [(6 * MB, false), (8 * MB, true)] {
            let receiver = Account::limited(9 * MB as u64);
            receiver.line().post(2 * MB as i64);
            let mut made = Account::limited(u64::MAX);
            {
                let _in = switch(Some(&made));
                block_new(8 * MB);
            }
            let _in = switch(Some(&receiver));
            made.transfer(|bytes| {
                let meanwhile = || {
                    let _in = switch(Some(&receiver));
                    block_new(more);
                };
                allocations::shared(|| std::thread::scope(|threads| drop(threads.spawn(meanwhile))));
                -bytes
            });
            assert_eq!(receiver.used(), (2 * MB + more) as i64);
            assert_eq!(receiver.is_over(), over);
        }
    }

    /// Whoever sends to a scope looks at its account while it runs, and must not count what is
    /// freed meanwhile both as a block and as room in its container.
    #[cfg(not(miri))]
    #[test]
    fn nothing_is_counted_twice_while_another_thread_looks() {
        use crate::heap::Block;
        let account = Account::for_scope(1 << 20);
        let inside = switch(Some(&account));
        let block = Block::new(2584);
        other(account.room() as i64);
        assert_eq!(account.room(), 0);
        // (On Darwin the first lock of an account allocates, which is not for the full one to pay.)
        let mut empty = allocations::shared(|| Account::limited(u64::MAX));
        let (begun, running) = (AtomicBool::new(false), AtomicBool::new(true));
        let looks = allocations::shared(|| std::thread::scope(|threads| {
            let sender = threads.spawn(|| {
                let _in = switch(Some(&account));
                let mut looks = 0u64;
                while running.load(Ordering::Relaxed) {
                    empty.transfer(|bytes| {
                        assert_eq!(bytes, 0);
                        bytes
                    });
                    looks += 1;
                    begun.store(true, Ordering::Relaxed);
                }
                looks
            });
            while !begun.load(Ordering::Relaxed) {
                std::thread::yield_now();
            }
            let within = switch(Some(&account));
            drop(block);
            for _ in 0..300_000 {
                drop(Block::new(2584));
            }
            drop(within);
            running.store(false, Ordering::Relaxed);
            sender.join().unwrap()
        }));
        // Before anything else is allocated here.
        let (over, peak) = (account.is_over(), account.peak());
        drop(inside);
        println!("{looks} looks, peak {peak}");
        assert!(!over && peak <= 1 << 20);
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

/// What takes much at once and has not asked whether there is room ([`has_room`]).
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) mod unasked {
    use super::*;
    use std::collections::BTreeMap;
    use std::sync::Mutex;

    /// As much as an allocation may take more than it asked for, whether there is room for it or not.
    const FREE: usize = 64 << 10;
    /// More bytes beyond the limit are much, in whatever pieces they came and whatever holds them. (An
    /// integer has no more, in any form, and no output has before it goes on in chunks. The register of a scope of
    /// 32 MB takes 2 MB more when it grows.)
    const MUCH: i64 = 3 << 20;

    /// In the tests that ask what was found: to tell where it was takes long, and memory.
    pub(crate) static WATCHES: AtomicBool = AtomicBool::new(false);

    /// Where it was, with the most bytes.
    static FOUND: Mutex<BTreeMap<String, i64>> = Mutex::new(BTreeMap::new());

    thread_local! {
        /// The bytes this thread was told there is room for, and has not taken yet.
        static ASKED: Cell<usize> = const { Cell::new(0) };
    }

    /// What was found in this process so far.
    pub(crate) fn found() -> Vec<String> {
        FOUND.lock().unwrap().iter().map(|(place, most)| format!("{most} bytes: {place}")).collect()
    }

    pub(super) fn asked(bytes: usize, roomy: bool) {
        ASKED.set(if roomy { ASKED.get().max(bytes) } else { 0 });
    }

    /// What was asked for so far is for none of what follows.
    pub(crate) fn anew() {
        ASKED.set(0);
    }

    /// An allocation takes `bytes` more.
    pub(crate) fn taken(bytes: usize) {
        let asked = ASKED.get();
        if bytes > asked + FREE {
            tell(bytes as i64);
        }
        ASKED.set(asked.saturating_sub(bytes));
    }

    pub(super) fn look(delta: i64, beyond: i64) {
        if beyond > MUCH && beyond - delta <= MUCH {
            tell(delta);
        }
    }

    #[cold]
    #[inline(never)]
    fn tell(delta: i64) {
        if !WATCHES.load(Ordering::Relaxed) {
            return;
        }
        let _root = switch(None);
        let trace = std::backtrace::Backtrace::force_capture().to_string();
        // (The collector makes room, for which it needs some.)
        if trace.contains("beamrt::gc::collect") {
            return;
        }
        let names = trace.lines().filter_map(|line| Some(line.trim().split_once(": ")?.1));
        let own = |name: &&str| name.trim_start_matches(['<', '&']).trim_start_matches("mut ").starts_with("beamrt::");
        let asks = |name: &&str| !["account::", "fatal::", "unasked"].iter().any(|part| name.contains(part));
        let mut names = names.filter(own).filter(asks).take_while(|name| !name.contains("call_entry")).peekable();
        // (Nor do tests ask.)
        let tests = ["hostile::", "fuzz::", "promises::", "tests::"];
        if names.peek().is_none_or(|name| tests.iter().any(|part| name.contains(part))) {
            return;
        }
        let place: Vec<_> = names.take(8).collect();
        let mut found = FOUND.lock().unwrap();
        let most = found.entry(place.join(" < ")).or_default();
        *most = delta.max(*most);
    }
}
