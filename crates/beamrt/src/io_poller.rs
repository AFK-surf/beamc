//! Shared one-shot readiness for native sockets and NIF event descriptors.
//! The kernel wait and all delivery callbacks run outside the registration lock.
//! On Linux, idle scheduler threads may also poll readiness non-blockingly and run
//! delivery callbacks concurrently with `beamrt-io`; callers must not assume
//! per-fd single-threaded serialization across callbacks.

use crate::net::prim_inet::Driver;
use crate::pad::FastIdMap;
use std::collections::BTreeMap;
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::net::UnixStream;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
#[cfg(target_os = "linux")]
use std::sync::Arc;
use std::sync::{Mutex, OnceLock, Weak};
use crate::sys::clock::Instant;
use std::time::Duration;

#[derive(Clone, Copy)]
pub(crate) enum Interest {
    Read,
    Write,
    Error,
}

impl Interest {
    const ALL: [Self; 3] = [Self::Read, Self::Write, Self::Error];

    fn bit(self) -> u8 {
        1 << self as u8
    }
}

pub(crate) type Callback = Box<dyn FnOnce() + Send + 'static>;
pub(crate) type Watches = [Option<Callback>; 3];

enum Waiter {
    Inet(Weak<Driver>, Interest, u64),
    InetTimeout(Weak<Driver>, u64),
    Custom(Callback),
}

impl Waiter {
    fn deliver(self) {
        match self {
            Self::Inet(driver, interest, id) => {
                if let Some(driver) = driver.upgrade() {
                    driver.ready(interest, id);
                }
            }
            Self::InetTimeout(driver, id) => {
                if let Some(driver) = driver.upgrade() {
                    driver.timed_out(id);
                }
            }
            Self::Custom(callback) => callback(),
        }
    }
}

enum ReadyCallback {
    Inet(Weak<Driver>, Interest, u64),
    #[cfg(target_os = "linux")]
    InetPersistent(Arc<Driver>, Interest, u64),
    Custom(Callback),
}

impl ReadyCallback {
    fn from_waiter(w: Waiter) -> Self {
        match w {
            Waiter::Inet(driver, interest, id) => Self::Inet(driver, interest, id),
            Waiter::InetTimeout(_, _) => unreachable!("timer waiter in fd entry table"),
            Waiter::Custom(callback) => Self::Custom(callback),
        }
    }

    fn deliver(self) {
        match self {
            Self::Inet(driver, interest, id) => {
                if let Some(driver) = driver.upgrade() {
                    driver.ready(interest, id);
                }
            }
            #[cfg(target_os = "linux")]
            Self::InetPersistent(driver, interest, id) => {
                driver.ready_persistent(interest, id);
            }
            Self::Custom(callback) => callback(),
        }
    }
}

type Waiters = [Option<Waiter>; 3];

#[derive(Default)]
struct Entry {
    token: u64,
    watches: Waiters,
    /// On Linux, whether `fd` is currently registered in the epoll instance (even when disarmed
    /// after an `EPOLLONESHOT` delivery), so the next `arm` uses `EPOLL_CTL_MOD` instead of
    /// `EPOLL_CTL_DEL` + `EPOLL_CTL_ADD`.
    #[cfg(target_os = "linux")]
    registered: bool,
    /// On Linux, bitmask of interests (`Interest::Read.bit()`, `Interest::Write.bit()`) that
    /// requested persistent level-triggered delivery (no `EPOLLONESHOT`).
    #[cfg(target_os = "linux")]
    persistent_mask: u8,
    /// On Linux, whether the kernel epitem is currently armed without `EPOLLONESHOT` (true iff
    /// `mask() != 0` and every armed interest in `mask()` is also set in `persistent_mask`).
    #[cfg(target_os = "linux")]
    armed_persistent: bool,
    #[cfg(all(test, target_os = "linux"))]
    wakeups: usize,
}

impl Entry {
    fn mask(&self) -> u8 {
        Interest::ALL
            .into_iter()
            .filter(|i| self.watches[*i as usize].is_some())
            .fold(0, |mask, i| mask | i.bit())
    }
}

const STATE_SHARD_SHIFT: usize = 6;
const STATE_SHARDS: usize = 1 << STATE_SHARD_SHIFT;
const DIRECT_FD_LIMIT: usize = 4096;

struct EntryTable<const SHIFT: usize = 0> {
    direct: Vec<Option<Entry>>,
    overflow: FastIdMap<RawFd, Entry>,
}

impl<const SHIFT: usize> Default for EntryTable<SHIFT> {
    fn default() -> Self {
        Self {
            direct: Vec::new(),
            overflow: FastIdMap::default(),
        }
    }
}

impl<const SHIFT: usize> EntryTable<SHIFT> {
    #[inline]
    fn direct_idx(fd: RawFd) -> Option<usize> {
        usize::try_from(fd)
            .ok()
            .filter(|&i| i < DIRECT_FD_LIMIT)
            .map(|i| i >> SHIFT)
    }

    #[inline]
    fn get(&self, fd: &RawFd) -> Option<&Entry> {
        if let Some(i) = Self::direct_idx(*fd) {
            self.direct.get(i).and_then(Option::as_ref)
        } else {
            self.overflow.get(fd)
        }
    }

    #[inline]
    fn get_mut(&mut self, fd: &RawFd) -> Option<&mut Entry> {
        if let Some(i) = Self::direct_idx(*fd) {
            self.direct.get_mut(i).and_then(Option::as_mut)
        } else {
            self.overflow.get_mut(fd)
        }
    }

    #[inline]
    fn get_or_insert_default(&mut self, fd: RawFd) -> &mut Entry {
        if let Some(i) = Self::direct_idx(fd) {
            if i >= self.direct.len() {
                self.direct.resize_with(i + 1, || None);
            }
            self.direct[i].get_or_insert_with(Entry::default)
        } else {
            self.overflow.entry(fd).or_default()
        }
    }

    #[inline]
    fn remove(&mut self, fd: &RawFd) -> Option<Entry> {
        if let Some(i) = Self::direct_idx(*fd) {
            self.direct.get_mut(i).and_then(Option::take)
        } else {
            self.overflow.remove(fd)
        }
    }

    #[cfg(test)]
    fn contains_key(&self, fd: &RawFd) -> bool {
        self.get(fd).is_some()
    }

    #[cfg(test)]
    fn values(&self) -> impl Iterator<Item = &Entry> {
        self.direct
            .iter()
            .filter_map(Option::as_ref)
            .chain(self.overflow.values())
    }
}

#[cfg(test)]
impl<const SHIFT: usize> std::ops::Index<&RawFd> for EntryTable<SHIFT> {
    type Output = Entry;
    fn index(&self, fd: &RawFd) -> &Self::Output {
        self.get(fd).expect("missing EntryTable fd")
    }
}

#[derive(Default)]
struct State {
    entries: EntryTable<STATE_SHARD_SHIFT>,
    /// Number of entries in `entries` with `mask() != 0`, maintained in O(1) so `stats()`
    /// and `may_deliver()` never linearly scan disarmed persistent entries.
    active_entries: usize,
    serial: u32,
}

type TimerKey = (Instant, u64);

pub(crate) struct Poller {
    queue: OwnedFd,
    /// Per-fd sharded registration state (`fd & (STATE_SHARDS - 1)`), eliminating cross-fd
    /// mutex serialization during concurrent `arm_waiters` / `stop` / `ready_batch` calls in
    /// integrated mode (where all schedulers share one kernel queue).
    state_shards: Box<[crate::pad::CachePadded<Mutex<State>>]>,
    timers: Mutex<BTreeMap<TimerKey, Waiter>>,
    wake_reader: UnixStream,
    wake_writer: UnixStream,
    /// True for shards owned by `POLLERS` (counted in `PENDING_WORK`); false for
    /// isolated `Poller::new_unspawned()` instances in unit tests.
    tracked: bool,
    /// True when this poller runs in Go-`netpoll` integrated mode (zero dedicated
    /// `beamrt-io` threads; idle schedulers claim `netpoll_claimed` and block here).
    integrated: bool,
    /// Ensures at most one idle scheduler thread blocks in `poll_blocking()` on this
    /// poller at a time (per-instance so unit tests stay isolated).
    netpoll_claimed: AtomicBool,
    /// Monotonic epoch for `next_timer_ns`.
    epoch: Instant,
    /// Earliest armed timer deadline as nanoseconds since `epoch`, or `u64::MAX` when
    /// `timers` is empty. Lets `poll_nonblocking()` detect due inet timers in 1 relaxed load.
    next_timer_ns: std::sync::atomic::AtomicU64,
    /// Serializes non-blocking scheduler-side `epoll_wait(0)` / `kevent(0)` peeks on this shard
    /// so concurrent schedulers never herd on the same kernel queue fd.
    nonblock_polling: AtomicBool,
    /// Set by `signal_wake()` before writing to `wake_writer`, cleared right before
    /// `expire_timers()`. Lets `poll_nonblocking()` avoid stealing `WAKE_TOKEN` from a
    /// sleeping poller thread while a wake is pending.
    wake_pending: AtomicBool,
}

const WAKE_TOKEN: u64 = u64::MAX;
static POLLERS: OnceLock<Result<Box<[Poller]>, io::Error>> = OnceLock::new();
/// Set by `scheduler::start()` when scheduler threads are running and `BEAMRT_IO_POLLERS`
/// does not explicitly request legacy dedicated `beamrt-io` threads.
static INTEGRATED_ENABLED: AtomicBool = AtomicBool::new(false);
/// Cross-shard count of active watched interests (per-fd Read/Write/Error bits), armed timers,
/// and in-flight deliveries across all live `POLLERS` shards. Cache-line padded to avoid false
/// sharing with `POLLERS`. Gives `may_deliver()` a single-atomic, lock-free cross-shard check.
pub(crate) static PENDING_WORK: crate::pad::CachePadded<AtomicUsize> =
    crate::pad::CachePadded::new(AtomicUsize::new(0));

struct DeliverGuard<'a>(&'a Poller);

impl Drop for DeliverGuard<'_> {
    fn drop(&mut self) {
        self.0.track_dec();
    }
}

/// Parses `BEAMRT_IO_POLLERS`:
/// - `1..=8`: legacy dedicated `beamrt-io-*` thread mode with `N` shards (for ABBA/tuning).
/// - unset or `0`: Go-`netpoll` integrated mode (0 dedicated `beamrt-io` threads, single
///   shared kernel queue polled directly by idle/busy schedulers).
fn explicit_poller_count() -> Option<usize> {
    std::env::var("BEAMRT_IO_POLLERS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .map(|n| n.clamp(1, 8))
}

/// Called by `scheduler::start()` before spawning scheduler threads to opt into Go-`netpoll`
/// integrated polling when `BEAMRT_IO_POLLERS` is unset or `0`.
///
/// Eagerly initializes the single shared kernel queue fd (with 0 dedicated OS threads) so an
/// idle scheduler can immediately claim `netpoll_claimed` before any external thread opens the
/// first socket or inet timer.
pub(crate) fn enable_integrated_mode() {
    if explicit_poller_count().is_none() {
        INTEGRATED_ENABLED.store(true, Ordering::SeqCst);
        let _ = pollers();
    }
}

#[cfg(test)]
#[inline]
pub(crate) fn is_integrated() -> bool {
    POLLERS
        .get()
        .and_then(|r| r.as_ref().ok())
        .is_some_and(|shards| shards[0].integrated)
}

#[inline]
pub(crate) fn needs_busy_poll() -> bool {
    let Some(Ok(shards)) = POLLERS.get() else {
        return false;
    };
    let p = &shards[0];
    p.integrated && !p.netpoll_claimed.load(Ordering::Relaxed) && may_deliver()
}

/// Attempts to claim the sole blocking netpoller role for an idle scheduler.
/// Returns `false` if not in integrated mode, if `POLLERS` failed to initialize,
/// or if another scheduler is already netpolling.
#[inline]
pub(crate) fn try_claim_netpoller() -> bool {
    let Some(Ok(shards)) = POLLERS.get() else {
        return false;
    };
    let p = &shards[0];
    if !p.integrated {
        return false;
    }
    p.netpoll_claimed
        .compare_exchange(false, true, Ordering::SeqCst, Ordering::Relaxed)
        .is_ok()
}

#[inline]
pub(crate) fn release_netpoller() {
    if let Some(Ok(shards)) = POLLERS.get() {
        shards[0].netpoll_claimed.store(false, Ordering::SeqCst);
    }
}

/// Interrupts a scheduler parked inside `poll_blocking()` by writing `WAKE_TOKEN`.
#[inline]
pub(crate) fn break_netpoll() {
    if let Some(Ok(shards)) = POLLERS.get() {
        shards[0].signal_wake();
    }
}

/// Blocks the calling idle scheduler directly in `epoll_wait` / `kevent` (up to `max_wait`,
/// clamped by the earliest `io_poller` timer). Invokes `on_wake` immediately after the kernel
/// wait returns (and after draining any `WAKE_TOKEN` while still holding `netpoll_claimed`)
/// and BEFORE delivering ready events so woken Erlang processes enqueue onto this awake
/// scheduler's local queue with zero `futex` hops.
pub(crate) fn poll_blocking(max_wait: Option<Duration>, on_wake: impl FnOnce()) {
    let Some(Ok(shards)) = POLLERS.get() else {
        on_wake();
        return;
    };
    let poller = &shards[0];
    platform::poll_blocking(poller, poller.queue.as_raw_fd(), max_wait, on_wake);
}

fn poller_count() -> usize {
    if let Some(n) = explicit_poller_count() {
        return n;
    }
    let schedulers = std::env::var("BEAMRT_SCHEDULERS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or_else(|| {
            crate::sys::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        });
    schedulers.clamp(1, 4)
}

impl Poller {
    fn new_with_tracking(tracked: bool, integrated: bool) -> io::Result<Self> {
        let (wake_reader, wake_writer) = UnixStream::pair()?;
        wake_reader.set_nonblocking(true)?;
        wake_writer.set_nonblocking(true)?;
        Ok(Poller {
            queue: platform::open()?,
            state_shards: (0..STATE_SHARDS)
                .map(|_| crate::pad::CachePadded::new(Mutex::new(State::default())))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            timers: Mutex::new(BTreeMap::new()),
            wake_reader,
            wake_writer,
            tracked,
            integrated,
            netpoll_claimed: AtomicBool::new(false),
            epoch: Instant::now(),
            next_timer_ns: std::sync::atomic::AtomicU64::new(u64::MAX),
            nonblock_polling: AtomicBool::new(false),
            wake_pending: AtomicBool::new(false),
        })
    }

    #[cfg(test)]
    fn new_unspawned() -> io::Result<Self> {
        Self::new_with_tracking(false, false)
    }

    #[cfg(test)]
    fn new_unspawned_integrated() -> io::Result<Self> {
        let poller = Self::new_with_tracking(false, true)?;
        let q = poller.queue.as_raw_fd();
        let wake_fd = poller.wake_reader.as_raw_fd();
        #[cfg(target_os = "linux")]
        platform::arm_fd(q, wake_fd, false, Interest::Read.bit(), WAKE_TOKEN, true)?;
        #[cfg(not(target_os = "linux"))]
        platform::update(q, wake_fd, 0, Interest::Read.bit(), WAKE_TOKEN)?;
        Ok(poller)
    }

    #[inline]
    fn now_ns(&self) -> u64 {
        self.epoch
            .elapsed()
            .as_nanos()
            .min(u64::MAX as u128 - 1) as u64
    }

    #[inline]
    fn deadline_ns(&self, at: Instant) -> u64 {
        at.saturating_duration_since(self.epoch)
            .as_nanos()
            .min(u64::MAX as u128 - 1) as u64
    }

    #[inline]
    fn sync_next_timer_ns(&self, timers: &BTreeMap<TimerKey, Waiter>) {
        let ns = timers
            .first_key_value()
            .map_or(u64::MAX, |((at, _), _)| self.deadline_ns(*at));
        self.next_timer_ns.store(ns, Ordering::Release);
    }

    #[inline]
    fn has_due_timer(&self) -> bool {
        let next = self.next_timer_ns.load(Ordering::Relaxed);
        next != u64::MAX && self.now_ns() >= next
    }

    #[inline]
    fn track_inc(&self) {
        if self.tracked {
            PENDING_WORK.fetch_add(1, Ordering::Release);
        }
    }

    #[inline]
    fn track_dec(&self) {
        if self.tracked {
            PENDING_WORK.fetch_sub(1, Ordering::Release);
        }
    }

    #[inline]
    fn track_add(&self, n: usize) {
        if self.tracked && n > 0 {
            PENDING_WORK.fetch_add(n, Ordering::Release);
        }
    }

    #[inline]
    fn track_sub(&self, n: usize) {
        if self.tracked && n > 0 {
            PENDING_WORK.fetch_sub(n, Ordering::Release);
        }
    }

    #[inline]
    fn shard(&self, fd: RawFd) -> &Mutex<State> {
        &self.state_shards[(fd.max(0) as usize) & (STATE_SHARDS - 1)]
    }

    #[inline]
    fn begin_deliver(&self) -> DeliverGuard<'_> {
        self.track_inc();
        DeliverGuard(self)
    }
}

fn pollers() -> io::Result<&'static [Poller]> {
    let result = POLLERS.get_or_init(|| {
        let integrated = INTEGRATED_ENABLED.load(Ordering::SeqCst)
            && explicit_poller_count().is_none();
        let count = if integrated { 1 } else { poller_count() };
        let mut shards = Vec::with_capacity(count);
        for _ in 0..count {
            let poller = Poller::new_with_tracking(true, integrated)?;
            #[cfg(target_os = "linux")]
            if integrated {
                // Level-triggered WAKE_TOKEN in integrated mode: non-blocking schedulers
                // never drain `wake_reader` and never disarm it, so the sole blocking
                // netpoller always observes and owns draining `WAKE_TOKEN`.
                platform::arm_fd(
                    poller.queue.as_raw_fd(),
                    poller.wake_reader.as_raw_fd(),
                    false,
                    Interest::Read.bit(),
                    WAKE_TOKEN,
                    true,
                )?;
            } else {
                platform::update(
                    poller.queue.as_raw_fd(),
                    poller.wake_reader.as_raw_fd(),
                    0,
                    Interest::Read.bit(),
                    WAKE_TOKEN,
                )?;
            }
            #[cfg(not(target_os = "linux"))]
            platform::update(
                poller.queue.as_raw_fd(),
                poller.wake_reader.as_raw_fd(),
                0,
                Interest::Read.bit(),
                WAKE_TOKEN,
            )?;
            shards.push(poller);
        }
        let shards = shards.into_boxed_slice();
        if !integrated {
            for idx in 0..count {
                let name = if count == 1 {
                    "beamrt-io".to_string()
                } else {
                    format!("beamrt-io-{idx}")
                };
                crate::sys::thread::Builder::new().name(name).spawn(move || {
                    if let Ok(shards) = POLLERS.wait() {
                        let poller = &shards[idx];
                        platform::run(poller, poller.queue.as_raw_fd());
                    }
                })?;
            }
        }
        Ok(shards)
    });
    result.as_deref().map_err(|err| {
        err.raw_os_error().map_or_else(
            || io::Error::new(err.kind(), err.to_string()),
            io::Error::from_raw_os_error,
        )
    })
}

/// Returns the dedicated timer poller shard (shard 0). Always use `for_fd(fd)` for fd I/O.
pub(crate) fn timer_poller() -> io::Result<&'static Poller> {
    Ok(&pollers()?[0])
}

pub(crate) fn for_fd(fd: RawFd) -> io::Result<&'static Poller> {
    let shards = pollers()?;
    let idx = (fd.max(0) as usize) % shards.len();
    Ok(&shards[idx])
}

pub(crate) struct PollStats {
    pub backend: &'static str,
    pub max_fds: Option<u64>,
    pub watched_fds: Option<usize>,
}

pub(crate) fn stats() -> PollStats {
    let mut limit = std::mem::MaybeUninit::<libc::rlimit>::uninit();
    // getrlimit initializes both words on success.
    let max_fds = unsafe {
        (libc::getrlimit(libc::RLIMIT_NOFILE, limit.as_mut_ptr()) == 0).then(|| {
            limit
                .assume_init()
                .rlim_cur
                .min(libc::c_int::MAX as u64 + 1)
        })
    };
    let watched_fds = POLLERS.get().and_then(|shards| {
        let shards = shards.as_ref().ok()?;
        let total: usize = shards
            .iter()
            .flat_map(|poller| poller.state_shards.iter())
            .map(|shard| {
                shard
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .active_entries
            })
            .sum();
        Some(total)
    });
    PollStats {
        backend: platform::NAME,
        max_fds,
        watched_fds,
    }
}

pub(crate) fn may_deliver() -> bool {
    PENDING_WORK.load(Ordering::Acquire) > 0
}

/// Non-blocking scheduler-side I/O poll on the shard matching `sched_id`.
///
/// Called by an already-awake scheduler that has no local or stealable runnable processes
/// before it spins or parks: ready socket events are delivered directly on the scheduler
/// thread (`local == true`), pushing woken processes onto the scheduler's own local queue
/// without an intermediate `beamrt-io -> futex_wake(sched)` hop.
///
/// Lock-free fast-path bailouts:
/// - Returns `false` immediately (0 syscalls) when `PENDING_WORK == 0`, when `POLLERS` has
///   not been initialized yet, or when another scheduler is already peeking the same shard.
///
/// Note on level-triggered (`InetPersistent`) watches: because `beamrt-io` also waits on
/// the same epoll fd, a duplicate LT notification may occasionally return `true` even when
/// `Driver::ready_persistent` drops it as already delivered; the caller simply re-checks
/// its run queue once, which is benign and preserves lock-free wakeup safety.
pub(crate) fn poll_nonblocking(sched_id: usize) -> bool {
    if !may_deliver() {
        return false;
    }
    let Some(Ok(shards)) = POLLERS.get() else {
        return false;
    };
    let poller = &shards[sched_id % shards.len()];
    let blocking_waiter_present = !poller.integrated || poller.netpoll_claimed.load(Ordering::Acquire);
    if blocking_waiter_present && poller.wake_pending.load(Ordering::Acquire) {
        return false;
    }
    if poller.nonblock_polling.swap(true, Ordering::Acquire) {
        return false;
    }
    struct Guard<'a>(&'a AtomicBool);
    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            self.0.store(false, Ordering::Release);
        }
    }
    let _guard = Guard(&poller.nonblock_polling);
    platform::poll_nonblocking(poller, poller.queue.as_raw_fd())
}

pub(crate) struct Timer {
    poller: &'static Poller,
    key: TimerKey,
}

impl Drop for Timer {
    fn drop(&mut self) {
        let mut timers = self
            .poller
            .timers
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let callback = timers.remove(&self.key);
        if callback.is_some() {
            self.poller.track_dec();
            self.poller.sync_next_timer_ns(&timers);
        }
        drop(timers);
        drop(callback);
    }
}

impl Poller {
    pub(crate) fn timeout_inet(
        &'static self,
        delay: Duration,
        driver: Weak<Driver>,
        id: u64,
    ) -> Timer {
        let key = (Instant::now() + delay, crate::scheduler::new_ref_id());
        let mut timers = self.timers.lock().unwrap_or_else(|e| e.into_inner());
        let wake = timers
            .first_key_value()
            .is_none_or(|(earliest, _)| key < *earliest);
        timers.insert(key, Waiter::InetTimeout(driver, id));
        self.sync_next_timer_ns(&timers);
        self.track_inc();
        drop(timers);
        if wake {
            self.signal_wake();
        }
        if self.tracked
            && self.integrated
            && !self.netpoll_claimed.load(Ordering::SeqCst)
            && !crate::scheduler::on_normal_scheduler()
        {
            crate::scheduler::wake_for_netpoll();
        }
        Timer { poller: self, key }
    }

    fn signal_wake(&self) {
        self.wake_pending.store(true, Ordering::Release);
        // A full wake buffer already has a notification waiting.
        let mut stream = &self.wake_writer;
        loop {
            match stream.write(&[0]) {
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                _ => break,
            }
        }
    }

    /// Drains all buffered bytes from `wake_reader` and re-arms `WAKE_TOKEN` when the
    /// wake descriptor uses one-shot semantics (legacy Linux `EPOLLONESHOT` and kqueue).
    /// In integrated mode this is called ONLY by the thread holding `netpoll_claimed`.
    fn drain_wake(&self) {
        let mut stream = &self.wake_reader;
        let mut buf = [0u8; 512];
        loop {
            match stream.read(&mut buf) {
                Ok(n) if n > 0 => continue,
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                _ => break,
            }
        }
        #[cfg(target_os = "linux")]
        if self.integrated {
            // Integrated Linux registers `WAKE_TOKEN` level-triggered (persistent),
            // so draining `wake_reader` is sufficient without an extra `epoll_ctl`.
            return;
        }
        let read = Interest::Read.bit();
        let _ = platform::update(
            self.queue.as_raw_fd(),
            stream.as_raw_fd(),
            read,
            read,
            WAKE_TOKEN,
        );
    }

    // Reuse the lock taken for expiration to inspect the next deadline. A timer
    // registered after this snapshot still wakes the poller if it is earliest.
    fn expire_timers(&self) -> Option<Duration> {
        self.expire_timers_with_status(false).0
    }

    /// Pops all timers expired at or before `now` WITHOUT running their callbacks yet,
    /// returning `(next_deadline, expired_waiters, deliver_guard)`. Used by `poll_blocking`
    /// so the waking scheduler can invoke `on_wake()` (clearing `sleeping` and releasing
    /// `netpoll_claimed`) strictly BEFORE delivering callbacks.
    fn take_expired_timers(&self) -> (Option<Instant>, Vec<Waiter>, Option<DeliverGuard<'_>>) {
        let mut timers = self.timers.lock().unwrap_or_else(|e| e.into_inner());
        let now = Instant::now();
        let mut expired = Vec::new();
        let mut deliver_guard = None;
        while timers.first_key_value().is_some_and(|((at, _), _)| *at <= now) {
            if deliver_guard.is_none() {
                deliver_guard = Some(self.begin_deliver());
            }
            let (_, waiter) = timers.pop_first().expect("checked earliest timer");
            self.track_dec();
            expired.push(waiter);
        }
        self.sync_next_timer_ns(&timers);
        let next = timers.first_key_value().map(|((at, _), _)| *at);
        (next, expired, deliver_guard)
    }

    // Returns `(next_deadline, delivered_any)`. When `clear_wake_if_empty` is true
    // on Linux and no future timers remain, clears `wake_pending` while still holding
    // `self.timers` so a concurrent `timeout_inet()` inserting a new timer after lock
    // release will always store `wake_pending = true` strictly afterwards.
    fn expire_timers_with_status(&self, clear_wake_if_empty: bool) -> (Option<Duration>, bool) {
        let now = Instant::now();
        let mut timers = self.timers.lock().unwrap_or_else(|e| e.into_inner());
        let mut deliver_guard = None;
        while timers.first_key_value().is_some_and(|((at, _), _)| *at <= now) {
            if deliver_guard.is_none() {
                deliver_guard = Some(self.begin_deliver());
            }
            let (_, waiter) = timers.pop_first().expect("checked earliest timer");
            self.track_dec();
            drop(timers);
            waiter.deliver();
            timers = self.timers.lock().unwrap_or_else(|e| e.into_inner());
        }
        self.sync_next_timer_ns(&timers);
        let delivered_any = deliver_guard.is_some();
        drop(deliver_guard);
        let next = timers
            .first_key_value()
            .map(|((at, _), _)| at.saturating_duration_since(Instant::now()));
        if clear_wake_if_empty && next.is_none() {
            self.wake_pending.store(false, Ordering::Release);
        }
        (next, delivered_any)
    }

    /// Arms one or more interests as a single registration, replacing matches.
    /// The caller must keep the descriptor open until `stop` returns.
    pub(crate) fn arm(&self, fd: RawFd, watches: Watches) -> io::Result<()> {
        self.arm_waiters(fd, watches.map(|watch| watch.map(Waiter::Custom)), 0)
    }

    fn arm_waiters(
        &self,
        fd: RawFd,
        mut watches: Waiters,
        #[allow(unused_variables)] persistent_bits: u8,
    ) -> io::Result<()> {
        let mut state = self.shard(fd).lock().unwrap_or_else(|e| e.into_inner());
        let previous = state.entries.get(&fd);
        let old = previous.map_or(0, Entry::mask);
        #[cfg(target_os = "linux")]
        let was_registered = previous.is_some_and(|entry| entry.registered);
        #[cfg(target_os = "linux")]
        let next_persistent_mask = {
            let prev = previous.map_or(0, |entry| entry.persistent_mask);
            let mut next = prev;
            for i in Interest::ALL {
                if watches[i as usize].is_some() {
                    if persistent_bits & i.bit() != 0 {
                        next |= i.bit();
                    } else {
                        next &= !i.bit();
                    }
                }
            }
            next
        };
        #[cfg(any(target_os = "macos", target_os = "openbsd"))]
        let previous_token = previous.map_or(0, |entry| entry.token);
        let new = Interest::ALL
            .into_iter()
            .filter(|i| watches[*i as usize].is_some())
            .fold(old, |mask, i| mask | i.bit());
        if new == 0 {
            return Ok(());
        }
        let token = state.token(fd);
        #[cfg(target_os = "linux")]
        let use_persistent = (new & !next_persistent_mask) == 0;
        #[cfg(target_os = "linux")]
        let update = platform::arm_fd(
            self.queue.as_raw_fd(),
            fd,
            was_registered,
            new,
            token,
            use_persistent,
        );
        #[cfg(not(target_os = "linux"))]
        let update = platform::update(self.queue.as_raw_fd(), fd, old, new, token);
        // Multiple kqueue filters can be installed by the same syscall.
        // A rejected filter does not roll back its successful siblings.
        #[cfg(any(target_os = "macos", target_os = "openbsd"))]
        if update.is_err() {
            let _ = platform::update(self.queue.as_raw_fd(), fd, new, old, previous_token);
        }
        update?;
        if old == 0 {
            state.active_entries += 1;
        }
        let added_interests = (new & !old).count_ones() as usize;
        self.track_add(added_interests);
        let entry = state.entries.get_or_insert_default(fd);
        entry.token = token;
        #[cfg(target_os = "linux")]
        {
            entry.registered = true;
            entry.persistent_mask = next_persistent_mask;
            entry.armed_persistent = use_persistent;
        }
        for (slot, new) in entry.watches.iter_mut().zip(&mut watches) {
            if new.is_some() {
                std::mem::swap(slot, new);
            }
        }
        drop(state);
        if self.tracked
            && self.integrated
            && !self.netpoll_claimed.load(Ordering::SeqCst)
            && !crate::scheduler::on_normal_scheduler()
        {
            crate::scheduler::wake_for_netpoll();
        }
        Ok(())
    }

    pub(crate) fn watch(
        &self,
        fd: RawFd,
        interest: Interest,
        callback: Callback,
    ) -> io::Result<()> {
        self.watch_one(fd, interest, Waiter::Custom(callback), 0)
    }

    pub(crate) fn watch_inet(
        &self,
        fd: RawFd,
        interest: Interest,
        driver: Weak<Driver>,
        id: u64,
    ) -> io::Result<()> {
        self.watch_one(fd, interest, Waiter::Inet(driver, interest, id), 0)
    }

    pub(crate) fn watch_inet_persistent(
        &self,
        fd: RawFd,
        interest: Interest,
        driver: Weak<Driver>,
        id: u64,
    ) -> io::Result<()> {
        self.watch_one(
            fd,
            interest,
            Waiter::Inet(driver, interest, id),
            interest.bit(),
        )
    }

    fn watch_one(
        &self,
        fd: RawFd,
        interest: Interest,
        waiter: Waiter,
        persistent_bits: u8,
    ) -> io::Result<()> {
        let mut watches = Waiters::default();
        watches[interest as usize] = Some(waiter);
        self.arm_waiters(fd, watches, persistent_bits)
    }

    pub(crate) fn cancel(&self, fd: RawFd, interest: Interest) -> bool {
        self.remove(fd, interest.bit(), None) & interest.bit() != 0
    }

    pub(crate) fn stop(&self, fd: RawFd) {
        self.remove(fd, u8::MAX, None);
    }

    /// Single-event ready dispatch (used by kqueue and tests): zero heap allocations
    /// using stack-backed `[Option<...>; 3]` arrays, releasing `Poller::state` before
    /// running callbacks or dropping any `Arc<Driver>` / `Waiter`.
    #[cfg(any(not(target_os = "linux"), test))]
    fn ready(&self, token: u64, mask: u8) {
        if token == WAKE_TOKEN {
            self.drain_wake();
            return;
        }
        let _deliver_guard = self.begin_deliver();
        let mut ready: [Option<ReadyCallback>; 3] = [None, None, None];
        let mut ready_len = 0usize;
        let mut dropped: [Option<Waiter>; 3] = [None, None, None];
        let mut dropped_len = 0usize;
        {
            let fd = token as RawFd;
            let mut state = self.shard(fd).lock().unwrap_or_else(|e| e.into_inner());
            self.remove_locked(
                &mut state,
                fd,
                mask,
                Some(token),
                &mut |cb| {
                    ready[ready_len] = Some(cb);
                    ready_len += 1;
                },
                &mut |w| {
                    dropped[dropped_len] = Some(w);
                    dropped_len += 1;
                },
            );
        }
        drop(dropped);
        for cb in ready.into_iter().take(ready_len).flatten() {
            cb.deliver();
        }
    }

    /// Resolves a batch of `(token, mask)` ready events, locking only the per-fd shard for
    /// each event (at most one shard lock held at a time) and strictly releasing every shard
    /// lock BEFORE invoking any callback or dropping any `Arc<Driver>` / `Waiter`.
    #[cfg(target_os = "linux")]
    fn ready_batch(&self, batch: &[(u64, u8)]) {
        if batch.is_empty() {
            return;
        }
        let _deliver_guard = self.begin_deliver();
        let mut ready: Vec<ReadyCallback> = Vec::with_capacity(batch.len());
        let mut dropped: Vec<Waiter> = Vec::new();
        for &(token, mask) in batch {
            if token == WAKE_TOKEN {
                continue;
            }
            let fd = token as RawFd;
            let mut state = self.shard(fd).lock().unwrap_or_else(|e| e.into_inner());
            self.remove_locked(
                &mut state,
                fd,
                mask,
                Some(token),
                &mut |cb| ready.push(cb),
                &mut |w| dropped.push(w),
            );
        }
        // All shard locks are released: safe to drop discarded waiters and deliver callbacks
        // (including dropping `Arc<Driver>` handles).
        drop(dropped);
        for callback in ready {
            callback.deliver();
        }
    }

    fn remove(&self, fd: RawFd, mask: u8, fired: Option<u64>) -> u8 {
        let mut ready: [Option<ReadyCallback>; 3] = [None, None, None];
        let mut ready_len = 0usize;
        let mut dropped: [Option<Waiter>; 3] = [None, None, None];
        let mut dropped_len = 0usize;
        let removed = {
            let mut state = self.shard(fd).lock().unwrap_or_else(|e| e.into_inner());
            self.remove_locked(
                &mut state,
                fd,
                mask,
                fired,
                &mut |cb| {
                    ready[ready_len] = Some(cb);
                    ready_len += 1;
                },
                &mut |w| {
                    dropped[dropped_len] = Some(w);
                    dropped_len += 1;
                },
            )
        };
        // Drop any removed waiters strictly outside the shard lock.
        drop(ready);
        drop(dropped);
        removed
    }

    #[cfg(all(test, target_os = "linux"))]
    pub(crate) fn has_entry(&self, fd: RawFd) -> bool {
        self.shard(fd)
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entries
            .contains_key(&fd)
    }

    #[cfg(all(test, target_os = "linux"))]
    pub(crate) fn entry_snapshot(&self, fd: RawFd) -> Option<(u8, bool)> {
        self.shard(fd)
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entries
            .get(&fd)
            .map(|e| (e.mask(), e.armed_persistent))
    }

    #[cfg(all(test, target_os = "linux"))]
    pub(crate) fn entry_wakeups(&self, fd: RawFd) -> usize {
        self.shard(fd)
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entries
            .get(&fd)
            .map_or(0, |e| e.wakeups)
    }

    fn remove_locked(
        &self,
        state: &mut State,
        fd: RawFd,
        mask: u8,
        fired: Option<u64>,
        on_ready: &mut impl FnMut(ReadyCallback),
        on_drop: &mut impl FnMut(Waiter),
    ) -> u8 {
        #[cfg(all(test, target_os = "linux"))]
        if fired.is_some() {
            if let Some(entry) = state.entries.get_mut(&fd) {
                entry.wakeups = entry.wakeups.saturating_add(1);
            }
        }
        let Some(entry) = state.entries.get(&fd) else {
            return 0;
        };
        if fired.is_some_and(|token| token != entry.token) {
            return 0;
        }
        let before = entry.mask();
        let removed = before & mask;
        let remaining = before & !mask;
        // On Linux, `stop(fd)` (mask == u8::MAX) must still unlink a disarmed persistent epitem
        // even when `before == 0`, so closing a socket never leaks an entry or epitem.
        if removed == 0 && fired.is_none() {
            #[cfg(target_os = "linux")]
            if mask == u8::MAX {
                let _ = platform::del_fd(self.queue.as_raw_fd(), fd);
                if let Some(old) = state.entries.remove(&fd) {
                    for w in old.watches.into_iter().flatten() {
                        on_drop(w);
                    }
                }
            }
            return 0;
        }
        // On Linux, persistent level-triggered watches (Read and/or Write) stay armed in epoll
        // across deliveries: upgrade the live `Weak<Driver>` to `Arc<Driver>` in-lock (avoiding
        // `Weak::clone` + `Weak::drop` refcount traffic), and push to `on_ready` so `Arc<Driver>`
        // is delivered and dropped strictly AFTER `Poller::state` is released.
        #[cfg(target_os = "linux")]
        if fired.is_some() && entry.armed_persistent && removed != 0 {
            let mut delivered = 0u8;
            let mut dead_driver = false;
            for interest in Interest::ALL {
                if removed & interest.bit() != 0 {
                    if let Some(Waiter::Inet(driver, _, id)) = &entry.watches[interest as usize] {
                        if let Some(strong) = driver.upgrade() {
                            on_ready(ReadyCallback::InetPersistent(strong, interest, *id));
                            delivered |= interest.bit();
                        } else {
                            dead_driver = true;
                        }
                    }
                }
            }
            if dead_driver && delivered == 0 {
                // Stale persistent entry for a dropped `Driver`: unlink immediately under the
                // same lock while token is already verified to match.
                let _ = platform::del_fd(self.queue.as_raw_fd(), fd);
                if let Some(old) = state.entries.remove(&fd) {
                    if before != 0 {
                        state.active_entries -= 1;
                        self.track_sub(before.count_ones() as usize);
                    }
                    for w in old.watches.into_iter().flatten() {
                        on_drop(w);
                    }
                }
                return 0;
            }
            if delivered != 0 {
                return delivered;
            }
        }
        // On Linux with EPOLLONESHOT, a fired event with no remaining interests is already
        // disarmed by the kernel: keep the epitem registered so the next `arm` uses a fast
        // in-place `EPOLL_CTL_MOD` instead of `EPOLL_CTL_DEL` + `EPOLL_CTL_ADD`.
        #[cfg(target_os = "linux")]
        if fired.is_some() && remaining == 0 {
            if before != 0 {
                state.active_entries -= 1;
                self.track_sub(before.count_ones() as usize);
            }
            if let Some(entry) = state.entries.get_mut(&fd) {
                entry.persistent_mask = 0;
                entry.armed_persistent = false;
                for interest in Interest::ALL {
                    if removed & interest.bit() != 0 {
                        if let Some(w) = entry.watches[interest as usize].take() {
                            on_ready(ReadyCallback::from_waiter(w));
                        }
                    }
                }
            }
            return removed;
        }
        #[cfg(target_os = "linux")]
        let next_persistent_mask = entry.persistent_mask & !removed;
        #[cfg(target_os = "linux")]
        let use_persistent = remaining != 0 && (remaining & !next_persistent_mask) == 0;
        let token = state.token(fd);
        // A failing update means the registration is no longer usable,
        // e.g. a borrowed event descriptor was closed without STOP.
        #[cfg(target_os = "linux")]
        let updated = if remaining == 0 {
            platform::del_fd(self.queue.as_raw_fd(), fd)
        } else {
            platform::arm_fd(
                self.queue.as_raw_fd(),
                fd,
                true,
                remaining,
                token,
                use_persistent,
            )
        };
        #[cfg(not(target_os = "linux"))]
        let updated = platform::update(self.queue.as_raw_fd(), fd, before, remaining, token);
        if remaining == 0 || updated.is_err() {
            if before != 0 {
                state.active_entries -= 1;
                self.track_sub(before.count_ones() as usize);
            }
            #[cfg(any(target_os = "macos", target_os = "openbsd"))]
            if updated.is_err() && remaining != 0 {
                let _ = platform::update(self.queue.as_raw_fd(), fd, remaining, 0, token);
            }
            let mut entry = state.entries.remove(&fd).unwrap_or_default();
            for interest in Interest::ALL {
                if let Some(w) = entry.watches[interest as usize].take() {
                    if fired.is_some() && (removed & interest.bit() != 0) {
                        on_ready(ReadyCallback::from_waiter(w));
                    } else {
                        on_drop(w);
                    }
                }
            }
            return removed;
        }
        self.track_sub(removed.count_ones() as usize);
        if let Some(entry) = state.entries.get_mut(&fd) {
            entry.token = token;
            #[cfg(target_os = "linux")]
            {
                entry.persistent_mask = next_persistent_mask;
                entry.armed_persistent = use_persistent;
            }
            for interest in Interest::ALL {
                if removed & interest.bit() != 0 {
                    if let Some(w) = entry.watches[interest as usize].take() {
                        if fired.is_some() {
                            on_ready(ReadyCallback::from_waiter(w));
                        } else {
                            on_drop(w);
                        }
                    }
                }
            }
        }
        removed
    }
}

impl State {
    fn token(&mut self, fd: RawFd) -> u64 {
        self.serial = self.serial.wrapping_add(1);
        (u64::from(self.serial) << 32) | u64::from(fd as u32)
    }
}

fn owned(fd: RawFd) -> io::Result<OwnedFd> {
    if fd < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: the successful descriptor-creating syscall transfers ownership.
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

#[cfg(target_os = "linux")]
mod platform {
    use super::*;

    pub(super) const NAME: &str = "epoll";

    pub(super) fn open() -> io::Result<OwnedFd> {
        owned(unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) })
    }

    pub(super) fn arm_fd(
        q: RawFd,
        fd: RawFd,
        registered: bool,
        new: u8,
        token: u64,
        persistent: bool,
    ) -> io::Result<()> {
        let mut flags = if persistent { 0 } else { libc::EPOLLONESHOT };
        if new & Interest::Read.bit() != 0 {
            flags |= libc::EPOLLIN | libc::EPOLLRDHUP;
        }
        if new & Interest::Write.bit() != 0 {
            flags |= libc::EPOLLOUT;
        }
        let mut event = libc::epoll_event {
            events: flags as u32,
            u64: token,
        };
        let op = if registered {
            libc::EPOLL_CTL_MOD
        } else {
            libc::EPOLL_CTL_ADD
        };
        let rc = unsafe { libc::epoll_ctl(q, op, fd, &mut event) };
        if rc == 0 {
            return Ok(());
        }
        let err = io::Error::last_os_error();
        // Guard against fd reuse without an intervening `stop(fd)`: if the kernel dropped the
        // old epitem when the previous fd was closed, `EPOLL_CTL_MOD` returns `ENOENT`, so fall
        // back seamlessly to `EPOLL_CTL_ADD` (and vice versa for `EEXIST`).
        let fallback = match (op, err.raw_os_error()) {
            (libc::EPOLL_CTL_MOD, Some(libc::ENOENT)) => Some(libc::EPOLL_CTL_ADD),
            (libc::EPOLL_CTL_ADD, Some(libc::EEXIST)) => Some(libc::EPOLL_CTL_MOD),
            _ => None,
        };
        if let Some(op2) = fallback {
            if unsafe { libc::epoll_ctl(q, op2, fd, &mut event) } == 0 {
                return Ok(());
            }
            return Err(io::Error::last_os_error());
        }
        Err(err)
    }

    pub(super) fn del_fd(q: RawFd, fd: RawFd) -> io::Result<()> {
        let mut event = libc::epoll_event { events: 0, u64: 0 };
        let rc = unsafe { libc::epoll_ctl(q, libc::EPOLL_CTL_DEL, fd, &mut event) };
        if rc == 0 {
            Ok(())
        } else {
            let err = io::Error::last_os_error();
            if matches!(err.raw_os_error(), Some(libc::ENOENT | libc::EBADF)) {
                Ok(())
            } else {
                Err(err)
            }
        }
    }

    pub(super) fn update(q: RawFd, fd: RawFd, old: u8, new: u8, token: u64) -> io::Result<()> {
        if new == 0 {
            del_fd(q, fd)
        } else {
            arm_fd(q, fd, old != 0, new, token, false)
        }
    }

    pub(super) fn poll_nonblocking(poller: &Poller, q: RawFd) -> bool {
        let mut delivered_work = false;
        if poller.has_due_timer() && poller.expire_timers_with_status(false).1 {
            delivered_work = true;
        }
        let mut events = [libc::epoll_event { events: 0, u64: 0 }; 32];
        let n = unsafe { libc::epoll_wait(q, events.as_mut_ptr(), events.len() as i32, 0) };
        if n <= 0 {
            return delivered_work;
        }
        let mut saw_wake = false;
        let mut batch = [(0u64, 0u8); 32];
        let mut batch_len = 0usize;
        for event in &events[..n as usize] {
            if event.u64 == WAKE_TOKEN {
                if poller.integrated {
                    // Single-ownership invariant: in integrated mode only the blocking
                    // netpoller holding `netpoll_claimed` drains `WAKE_TOKEN`. Because
                    // `WAKE_TOKEN` is registered level-triggered in integrated mode,
                    // skipping it leaves the unread wake byte intact for the netpoller.
                    continue;
                }
                saw_wake = true;
                poller.drain_wake();
                continue;
            }
            let flags = event.events as i32;
            let terminal = libc::EPOLLHUP | libc::EPOLLERR;
            let mut mask = 0;
            if flags & (libc::EPOLLIN | libc::EPOLLRDHUP | terminal) != 0 {
                mask |= Interest::Read.bit();
            }
            if flags & (libc::EPOLLOUT | terminal) != 0 {
                mask |= Interest::Write.bit();
            }
            if flags & terminal != 0 {
                mask |= Interest::Error.bit();
            }
            delivered_work = true;
            batch[batch_len] = (event.u64, mask);
            batch_len += 1;
        }
        if batch_len > 0 {
            poller.ready_batch(&batch[..batch_len]);
        }
        if saw_wake {
            let (next_timer, expired_any) = poller.expire_timers_with_status(true);
            if expired_any {
                delivered_work = true;
            }
            if next_timer.is_some() {
                // Legacy dedicated-poller concurrency fallback: `poll_nonblocking` was
                // already inside `epoll_wait(0)` when `signal_wake()` fired and dequeued
                // `EPOLLONESHOT` `WAKE_TOKEN` while a future timer remains armed.
                poller.signal_wake();
            }
        } else if poller.has_due_timer() && poller.expire_timers_with_status(false).1 {
            delivered_work = true;
        }
        delivered_work
    }

    pub(super) fn poll_blocking(
        poller: &Poller,
        q: RawFd,
        max_wait: Option<Duration>,
        on_wake: impl FnOnce(),
    ) {
        let mut events = [libc::epoll_event { events: 0, u64: 0 }; 64];
        poller.wake_pending.store(false, Ordering::Release);
        let (timer_deadline, expired, guard) = poller.take_expired_timers();
        if !expired.is_empty() {
            on_wake();
            for waiter in expired {
                waiter.deliver();
            }
            drop(guard);
            return;
        }
        let timer_wait = timer_deadline.map(|at| at.saturating_duration_since(Instant::now()));
        let wait = match (max_wait, timer_wait) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        let timeout = wait.map_or(-1, |d| {
            if d.is_zero() {
                0
            } else {
                d.as_nanos().div_ceil(1_000_000).min(i32::MAX as u128) as i32
            }
        });
        let n = unsafe { libc::epoll_wait(q, events.as_mut_ptr(), events.len() as i32, timeout) };
        let mut saw_wake = false;
        if n > 0 {
            for event in &events[..n as usize] {
                if event.u64 == WAKE_TOKEN {
                    saw_wake = true;
                    break;
                }
            }
            if saw_wake {
                // Drain `WAKE_TOKEN` strictly BEFORE `on_wake()` releases `netpoll_claimed`
                // so a stale blocking poller can never drain a subsequent netpoller's wake.
                poller.drain_wake();
                poller.wake_pending.store(false, Ordering::Release);
            }
        }
        // Mark this scheduler awake and release `netpoll_claimed` BEFORE delivering events so
        // the first woken Erlang process enqueues onto our local queue with zero `futex` hops.
        on_wake();
        if n > 0 {
            let mut batch = [(0u64, 0u8); 64];
            let mut batch_len = 0usize;
            for event in &events[..n as usize] {
                if event.u64 == WAKE_TOKEN {
                    continue;
                }
                let flags = event.events as i32;
                let terminal = libc::EPOLLHUP | libc::EPOLLERR;
                let mut mask = 0;
                if flags & (libc::EPOLLIN | libc::EPOLLRDHUP | terminal) != 0 {
                    mask |= Interest::Read.bit();
                }
                if flags & (libc::EPOLLOUT | terminal) != 0 {
                    mask |= Interest::Write.bit();
                }
                if flags & terminal != 0 {
                    mask |= Interest::Error.bit();
                }
                batch[batch_len] = (event.u64, mask);
                batch_len += 1;
            }
            if batch_len > 0 {
                poller.ready_batch(&batch[..batch_len]);
            }
        }
        if saw_wake || timer_wait.is_some() || poller.has_due_timer() {
            let _ = poller.expire_timers();
        }
    }

    pub(super) fn run(poller: &Poller, q: RawFd) {
        let mut events = [libc::epoll_event { events: 0, u64: 0 }; 64];
        loop {
            poller.wake_pending.store(false, Ordering::Release);
            let timeout = poller.expire_timers().map_or(-1, |d| {
                d.as_nanos().div_ceil(1_000_000).min(i32::MAX as u128) as i32
            });
            let n =
                unsafe { libc::epoll_wait(q, events.as_mut_ptr(), events.len() as i32, timeout) };
            if n < 0 {
                if io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return;
            }
            let mut batch = [(0u64, 0u8); 64];
            let mut batch_len = 0usize;
            for event in &events[..n as usize] {
                if event.u64 == WAKE_TOKEN {
                    poller.drain_wake();
                    continue;
                }
                let flags = event.events as i32;
                let terminal = libc::EPOLLHUP | libc::EPOLLERR;
                let mut mask = 0;
                if flags & (libc::EPOLLIN | libc::EPOLLRDHUP | terminal) != 0 {
                    mask |= Interest::Read.bit();
                }
                if flags & (libc::EPOLLOUT | terminal) != 0 {
                    mask |= Interest::Write.bit();
                }
                if flags & terminal != 0 {
                    mask |= Interest::Error.bit();
                }
                batch[batch_len] = (event.u64, mask);
                batch_len += 1;
            }
            if batch_len > 0 {
                poller.ready_batch(&batch[..batch_len]);
            }
        }
    }
}

#[cfg(any(target_os = "macos", target_os = "openbsd"))]
mod platform {
    use super::*;

    pub(super) const NAME: &str = "kqueue";

    pub(super) fn open() -> io::Result<OwnedFd> {
        let q = owned(unsafe { libc::kqueue() })?;
        if unsafe { libc::fcntl(q.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) } < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(q)
    }

    fn filter(interest: Interest) -> i16 {
        match interest {
            Interest::Read => libc::EVFILT_READ,
            Interest::Write => libc::EVFILT_WRITE,
            Interest::Error => libc::EVFILT_EXCEPT,
        }
    }

    pub(super) fn update(q: RawFd, fd: RawFd, old: u8, new: u8, token: u64) -> io::Result<()> {
        // EV_ADD updates the opaque token on an existing filter. EV_DELETE
        // removes it synchronously before the caller is allowed to close fd.
        let mut events: [libc::kevent; 3] = unsafe { std::mem::zeroed() };
        let mut n = 0;
        for interest in Interest::ALL {
            let bit = interest.bit();
            if (old | new) & bit == 0 {
                continue;
            }
            let add = new & bit != 0;
            events[n] = libc::kevent {
                ident: fd as usize,
                filter: filter(interest),
                flags: (if add {
                    libc::EV_ADD | libc::EV_ENABLE | libc::EV_DISPATCH
                } else {
                    libc::EV_DELETE
                }) | libc::EV_RECEIPT,
                fflags: 0,
                data: 0,
                udata: token as usize as *mut core::ffi::c_void,
            };
            n += 1;
        }
        let mut results: [libc::kevent; 3] = unsafe { std::mem::zeroed() };
        let count = unsafe {
            libc::kevent(
                q,
                events.as_ptr(),
                n as i32,
                results.as_mut_ptr(),
                n as i32,
                std::ptr::null(),
            )
        };
        if count < 0 {
            return Err(io::Error::last_os_error());
        }
        if let Some(err) = results[..count as usize]
            .iter()
            .map(|e| e.data)
            .find(|e| *e != 0)
        {
            return Err(io::Error::from_raw_os_error(err as i32));
        }
        Ok(())
    }

    pub(super) fn poll_nonblocking(poller: &Poller, q: RawFd) -> bool {
        let mut delivered_work = false;
        if poller.has_due_timer() && poller.expire_timers_with_status(false).1 {
            delivered_work = true;
        }
        let mut events: [libc::kevent; 32] = unsafe { std::mem::zeroed() };
        let zero = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        let n = unsafe {
            libc::kevent(
                q,
                std::ptr::null(),
                0,
                events.as_mut_ptr(),
                events.len() as i32,
                &zero,
            )
        };
        if n <= 0 {
            return delivered_work;
        }
        let mut saw_wake = false;
        for event in &events[..n as usize] {
            let kind = event.filter;
            if let Some(interest) = Interest::ALL.into_iter().find(|i| filter(*i) == kind) {
                let token = event.udata as usize as u64;
                if token == WAKE_TOKEN {
                    if poller.integrated {
                        // Single-ownership invariant: re-arm the one-shot kqueue filter
                        // WITHOUT reading `wake_reader` so the unread wake byte remains
                        // intact for the blocking netpoller.
                        let read = Interest::Read.bit();
                        let _ = update(
                            q,
                            poller.wake_reader.as_raw_fd(),
                            read,
                            read,
                            WAKE_TOKEN,
                        );
                        continue;
                    }
                    saw_wake = true;
                    poller.drain_wake();
                    continue;
                }
                delivered_work = true;
                poller.ready(token, interest.bit());
            }
        }
        if saw_wake {
            let (next_timer, expired_any) = poller.expire_timers_with_status(true);
            if expired_any {
                delivered_work = true;
            }
            if next_timer.is_some() {
                poller.signal_wake();
            }
        } else if poller.has_due_timer() && poller.expire_timers_with_status(false).1 {
            delivered_work = true;
        }
        delivered_work
    }

    pub(super) fn poll_blocking(
        poller: &Poller,
        q: RawFd,
        max_wait: Option<Duration>,
        on_wake: impl FnOnce(),
    ) {
        let mut events: [libc::kevent; 64] = unsafe { std::mem::zeroed() };
        poller.wake_pending.store(false, Ordering::Release);
        let (timer_deadline, expired, guard) = poller.take_expired_timers();
        if !expired.is_empty() {
            on_wake();
            for waiter in expired {
                waiter.deliver();
            }
            drop(guard);
            return;
        }
        let timer_wait = timer_deadline.map(|at| at.saturating_duration_since(Instant::now()));
        let wait = match (max_wait, timer_wait) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        let timeout = wait.map(|d| libc::timespec {
            tv_sec: d.as_secs() as libc::time_t,
            tv_nsec: d.subsec_nanos().into(),
        });
        let n = unsafe {
            libc::kevent(
                q,
                std::ptr::null(),
                0,
                events.as_mut_ptr(),
                events.len() as i32,
                timeout.as_ref().map_or(std::ptr::null(), |t| t),
            )
        };
        let mut saw_wake = false;
        if n > 0 {
            for event in &events[..n as usize] {
                let token = event.udata as usize as u64;
                if token == WAKE_TOKEN {
                    saw_wake = true;
                    break;
                }
            }
            if saw_wake {
                poller.drain_wake();
                poller.wake_pending.store(false, Ordering::Release);
            }
        }
        on_wake();
        if n > 0 {
            for event in &events[..n as usize] {
                let kind = event.filter;
                if let Some(interest) = Interest::ALL.into_iter().find(|i| filter(*i) == kind) {
                    let token = event.udata as usize as u64;
                    if token == WAKE_TOKEN {
                        continue;
                    }
                    poller.ready(token, interest.bit());
                }
            }
        }
        if saw_wake || timer_wait.is_some() || poller.has_due_timer() {
            let _ = poller.expire_timers();
        }
    }

    pub(super) fn run(poller: &Poller, q: RawFd) {
        let mut events: [libc::kevent; 64] = unsafe { std::mem::zeroed() };
        loop {
            poller.wake_pending.store(false, Ordering::Release);
            let timeout = poller.expire_timers().map(|d| libc::timespec {
                tv_sec: d.as_secs() as libc::time_t,
                tv_nsec: d.subsec_nanos().into(),
            });
            let n = unsafe {
                libc::kevent(
                    q,
                    std::ptr::null(),
                    0,
                    events.as_mut_ptr(),
                    events.len() as i32,
                    timeout.as_ref().map_or(std::ptr::null(), |t| t),
                )
            };
            if n < 0 {
                if io::Error::last_os_error().kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return;
            }
            for event in &events[..n as usize] {
                let kind = event.filter;
                if let Some(interest) = Interest::ALL.into_iter().find(|i| filter(*i) == kind) {
                    poller.ready(event.udata as usize as u64, interest.bit());
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cancelled_generation_cannot_deliver_rearmed_watch() {
        let poller = timer_poller().unwrap();
        let (rx, _tx) = UnixStream::pair().unwrap();
        let fd = rx.as_raw_fd();
        let (sent, delivered) = std::sync::mpsc::channel();
        let first = sent.clone();
        poller
            .watch(fd, Interest::Read, Box::new(move || first.send(1).unwrap()))
            .unwrap();
        let old = poller.shard(fd).lock().unwrap().entries[&fd].token;
        assert!(poller.cancel(fd, Interest::Read));
        poller
            .watch(fd, Interest::Read, Box::new(move || sent.send(2).unwrap()))
            .unwrap();
        let new = poller.shard(fd).lock().unwrap().entries[&fd].token;
        poller.ready(old, Interest::Read.bit());
        assert!(delivered.try_recv().is_err());
        poller.ready(new, Interest::Read.bit());
        assert_eq!(delivered.try_recv().unwrap(), 2);
        assert!(!poller.cancel(fd, Interest::Read));
        poller.stop(fd);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_persistent_oneshot_rearms_stops_and_handles_fd_reuse() {
        let poller = timer_poller().unwrap();
        let (rx, mut tx) = UnixStream::pair().unwrap();
        let fd = rx.as_raw_fd();
        let (sent, delivered) = std::sync::mpsc::channel();
        let first = sent.clone();
        poller
            .watch(fd, Interest::Read, Box::new(move || first.send(1).unwrap()))
            .unwrap();
        tx.write_all(&[42]).unwrap();
        assert_eq!(delivered.recv_timeout(Duration::from_secs(2)).unwrap(), 1);
        // After delivery, the epitem stays registered with mask == 0 so re-arm uses EPOLL_CTL_MOD.
        let snapshot = {
            let state = poller.shard(fd).lock().unwrap_or_else(|e| e.into_inner());
            let entry = state.entries.get(&fd).map(|e| (e.registered, e.mask()));
            let active = state.active_entries;
            let counted = state.entries.values().filter(|e| e.mask() != 0).count();
            (entry, active, counted)
        };
        let (registered, mask) = snapshot.0.expect("persistent entry kept");
        assert!(registered);
        assert_eq!(mask, 0);
        assert_eq!(snapshot.1, snapshot.2);
        // Re-arm via EPOLL_CTL_MOD and receive a second readiness event.
        let second = sent.clone();
        poller
            .watch(fd, Interest::Read, Box::new(move || second.send(2).unwrap()))
            .unwrap();
        assert_eq!(delivered.recv_timeout(Duration::from_secs(2)).unwrap(), 2);

        // Simulate kernel dropping the old epitem (e.g. close + fd reuse without stop()):
        // arm_fd must fall back from EPOLL_CTL_MOD (ENOENT) to EPOLL_CTL_ADD seamlessly.
        let mut ev = libc::epoll_event { events: 0, u64: 0 };
        assert_eq!(
            unsafe { libc::epoll_ctl(poller.queue.as_raw_fd(), libc::EPOLL_CTL_DEL, fd, &mut ev) },
            0
        );
        let third = sent.clone();
        poller
            .watch(fd, Interest::Read, Box::new(move || third.send(3).unwrap()))
            .unwrap();
        assert_eq!(delivered.recv_timeout(Duration::from_secs(2)).unwrap(), 3);

        // stop(fd) on a disarmed persistent entry must remove it cleanly.
        poller.stop(fd);
        let still_present = poller
            .shard(fd)
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entries
            .contains_key(&fd);
        assert!(!still_present);
        drop(rx);
        drop(tx);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_persistent_level_triggered_read_stays_armed_and_handles_write_transition() {
        // Use a dedicated unspawned poller so no background epoll_wait thread can race
        // with EPOLLOUT readiness on the empty UnixStream pair while checking transitions.
        let poller = Poller::new_unspawned().unwrap();
        let (rx, _tx) = UnixStream::pair().unwrap();
        let fd = rx.as_raw_fd();
        let driver = std::sync::Arc::new(crate::net::prim_inet::Driver::new(
            crate::Eterm::NIL,
            crate::Eterm::NIL,
            crate::net::prim_inet::Protocol::Tcp,
        ));

        // Arm persistent read-only watch: epoll must be armed without EPOLLONESHOT.
        poller
            .watch_inet_persistent(fd, Interest::Read, std::sync::Arc::downgrade(&driver), 7)
            .unwrap();
        let snap1 = {
            let state = poller.shard(fd).lock().unwrap();
            state
                .entries
                .get(&fd)
                .map(|e| (e.persistent_mask, e.armed_persistent, e.mask(), e.token))
        };
        let (persistent_mask, armed_persistent, mask, token) = snap1.expect("entry registered");
        assert_eq!(persistent_mask, Interest::Read.bit());
        assert!(armed_persistent);
        assert_eq!(mask, Interest::Read.bit());

        // Firing Read while armed_persistent must upgrade InetPersistent and keep the watch armed.
        let mut ready = Vec::new();
        let mut dropped = Vec::new();
        let removed = {
            let mut state = poller.shard(fd).lock().unwrap();
            poller.remove_locked(
                &mut state,
                fd,
                Interest::Read.bit(),
                Some(token),
                &mut |cb| ready.push(cb),
                &mut |w| dropped.push(w),
            )
        };
        assert_eq!(removed, Interest::Read.bit());
        assert!(matches!(
            ready.as_slice(),
            [ReadyCallback::InetPersistent(_, Interest::Read, 7)]
        ));
        drop(ready);
        drop(dropped);
        let snap2 = {
            let state = poller.shard(fd).lock().unwrap();
            state
                .entries
                .get(&fd)
                .map(|e| (e.persistent_mask, e.armed_persistent, e.mask()))
        };
        let (persistent_mask, armed_persistent, mask) = snap2.expect("persistent entry stays");
        assert_eq!(persistent_mask, Interest::Read.bit());
        assert!(armed_persistent);
        assert_eq!(mask, Interest::Read.bit());

        // Adding persistent Write keeps the kernel registration persistent (armed_persistent = true)
        // with zero EPOLLONESHOT downgrade for full-duplex sockets.
        poller
            .watch_inet_persistent(fd, Interest::Write, std::sync::Arc::downgrade(&driver), 8)
            .unwrap();
        let (persistent_mask, armed_persistent, mask, duplex_token) = {
            let state = poller.shard(fd).lock().unwrap();
            state
                .entries
                .get(&fd)
                .map(|e| (e.persistent_mask, e.armed_persistent, e.mask(), e.token))
                .expect("duplex persistent entry")
        };
        assert_eq!(persistent_mask, Interest::Read.bit() | Interest::Write.bit());
        assert!(armed_persistent);
        assert_eq!(mask, Interest::Read.bit() | Interest::Write.bit());

        // Firing Read | Write together must upgrade both InetPersistent waiters and keep both armed.
        let mut ready = Vec::new();
        let mut dropped = Vec::new();
        let removed = {
            let mut state = poller.shard(fd).lock().unwrap();
            poller.remove_locked(
                &mut state,
                fd,
                Interest::Read.bit() | Interest::Write.bit(),
                Some(duplex_token),
                &mut |cb| ready.push(cb),
                &mut |w| dropped.push(w),
            )
        };
        assert_eq!(removed, Interest::Read.bit() | Interest::Write.bit());
        assert!(matches!(
            ready.as_slice(),
            [
                ReadyCallback::InetPersistent(_, Interest::Read, 7),
                ReadyCallback::InetPersistent(_, Interest::Write, 8),
            ]
        ));
        drop(ready);
        drop(dropped);
        let (still_armed, same_token) = {
            let state = poller.shard(fd).lock().unwrap();
            let e = state.entries.get(&fd).expect("duplex entry stays");
            (e.armed_persistent, e.token == duplex_token)
        };
        assert!(still_armed);
        assert!(same_token);

        // Cancelling persistent Write restores read-only persistent mode.
        assert!(poller.cancel(fd, Interest::Write));
        let (persistent_mask, armed_persistent, mask) = {
            let state = poller.shard(fd).lock().unwrap();
            state
                .entries
                .get(&fd)
                .map(|e| (e.persistent_mask, e.armed_persistent, e.mask()))
                .expect("read-only persistent entry")
        };
        assert_eq!(persistent_mask, Interest::Read.bit());
        assert!(armed_persistent);
        assert_eq!(mask, Interest::Read.bit());

        // Adding one-shot Write (e.g. connect/sendfile) switches the kernel registration to
        // EPOLLONESHOT (armed_persistent = false), while preserving persistent Read intent so
        // cancelling Write returns to persistent mode.
        poller
            .watch_inet(fd, Interest::Write, std::sync::Arc::downgrade(&driver), 9)
            .unwrap();
        let snap3 = {
            let state = poller.shard(fd).lock().unwrap();
            state
                .entries
                .get(&fd)
                .map(|e| (e.persistent_mask, e.armed_persistent, e.mask()))
        };
        let (persistent_mask, armed_persistent, mask) = snap3.expect("write transition entry");
        assert_eq!(persistent_mask, Interest::Read.bit());
        assert!(!armed_persistent);
        assert_eq!(mask, Interest::Read.bit() | Interest::Write.bit());

        assert!(poller.cancel(fd, Interest::Write));
        let snap4 = {
            let state = poller.shard(fd).lock().unwrap();
            state
                .entries
                .get(&fd)
                .map(|e| (e.persistent_mask, e.armed_persistent, e.mask()))
        };
        let (persistent_mask, armed_persistent, mask) = snap4.expect("restored persistent entry");
        assert_eq!(persistent_mask, Interest::Read.bit());
        assert!(armed_persistent);
        assert_eq!(mask, Interest::Read.bit());

        // Cancelling Read must disarm and remove the entry cleanly.
        assert!(poller.cancel(fd, Interest::Read));
        let still_present = poller.shard(fd).lock().unwrap().entries.contains_key(&fd);
        assert!(!still_present);
        drop(rx);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_stop_if_token_ignores_stale_token_after_fd_reuse() {
        let poller = Poller::new_unspawned().unwrap();
        let (rx, _tx) = UnixStream::pair().unwrap();
        let fd = rx.as_raw_fd();
        let driver1 = std::sync::Arc::new(crate::net::prim_inet::Driver::new(
            crate::Eterm::NIL,
            crate::Eterm::NIL,
            crate::net::prim_inet::Protocol::Tcp,
        ));
        let driver2 = std::sync::Arc::new(crate::net::prim_inet::Driver::new(
            crate::Eterm::NIL,
            crate::Eterm::NIL,
            crate::net::prim_inet::Protocol::Tcp,
        ));

        poller
            .watch_inet_persistent(fd, Interest::Read, std::sync::Arc::downgrade(&driver1), 1)
            .unwrap();
        let stale_token = poller.shard(fd).lock().unwrap().entries[&fd].token;
        poller.stop(fd);

        // Simulate fd reuse by registering a newer watch with a fresh token on the same fd.
        poller
            .watch_inet_persistent(fd, Interest::Read, std::sync::Arc::downgrade(&driver2), 2)
            .unwrap();
        let live_token = poller.shard(fd).lock().unwrap().entries[&fd].token;
        assert_ne!(stale_token, live_token);

        // Drop driver1 and fire stale_token: must NOT remove driver2's newer registration.
        drop(driver1);
        poller.ready_batch(&[(stale_token, Interest::Read.bit())]);
        let snap1 = {
            let state = poller.shard(fd).lock().unwrap();
            state
                .entries
                .get(&fd)
                .map(|e| (e.token, e.armed_persistent))
        };
        let (token, armed_persistent) = snap1.expect("live entry must survive stale token");
        assert_eq!(token, live_token);
        assert!(armed_persistent);

        // Drop driver2 and fire live_token: dead persistent driver unlinks entry and keeps active_entries consistent.
        drop(driver2);
        poller.ready_batch(&[(live_token, Interest::Read.bit())]);
        let (present, active, counted) = {
            let state = poller.shard(fd).lock().unwrap();
            (
                state.entries.contains_key(&fd),
                state.active_entries,
                state.entries.values().filter(|e| e.mask() != 0).count(),
            )
        };
        assert!(!present);
        assert_eq!(active, counted);
        drop(rx);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn poll_nonblocking_delivers_ready_fd_synchronously_and_handles_empty_queue() {
        let poller = Poller::new_unspawned().unwrap();
        let (mut tx, rx) = UnixStream::pair().unwrap();
        rx.set_nonblocking(true).unwrap();
        let fd = rx.as_raw_fd();

        let caller_tid = std::thread::current().id();
        let fired_on = std::sync::Arc::new(Mutex::new(None));
        let fired_on_cb = std::sync::Arc::clone(&fired_on);
        poller
            .watch(
                fd,
                Interest::Read,
                Box::new(move || {
                    *fired_on_cb.lock().unwrap() = Some(std::thread::current().id());
                }),
            )
            .unwrap();

        // Nothing readable yet: non-blocking poll returns false without blocking.
        assert!(!platform::poll_nonblocking(&poller, poller.queue.as_raw_fd()));
        assert!(fired_on.lock().unwrap().is_none());

        // Write a byte and poll non-blocking: callback must fire synchronously on caller thread.
        tx.write_all(b"x").unwrap();
        assert!(platform::poll_nonblocking(&poller, poller.queue.as_raw_fd()));
        assert_eq!(*fired_on.lock().unwrap(), Some(caller_tid));

        // One-shot watch is consumed; subsequent non-blocking poll returns false.
        assert!(!platform::poll_nonblocking(&poller, poller.queue.as_raw_fd()));
        poller.stop(fd);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn poll_nonblocking_never_starves_timer_poller_wake_token() {
        // Ensure timer_poller() (shard 0) is started and enters blocking epoll_wait(-1).
        let poller = timer_poller().unwrap();
        std::thread::sleep(Duration::from_millis(20));

        let fired = std::sync::Arc::new(AtomicBool::new(false));
        let fired_cb = std::sync::Arc::clone(&fired);
        let key = (
            Instant::now() + Duration::from_millis(20),
            crate::scheduler::new_ref_id(),
        );
        {
            let mut timers = poller.timers.lock().unwrap_or_else(|e| e.into_inner());
            let wake = timers
                .first_key_value()
                .is_none_or(|(earliest, _)| key < *earliest);
            timers.insert(
                key,
                Waiter::Custom(Box::new(move || {
                    fired_cb.store(true, Ordering::Release);
                })),
            );
            poller.track_inc();
            drop(timers);
            if wake {
                poller.signal_wake();
            }
        }

        // Aggressively hammer poll_nonblocking(0) while the 20 ms timer is pending:
        // must never steal WAKE_TOKEN and leave beamrt-io-0 stuck in epoll_wait(-1).
        let deadline = Instant::now() + Duration::from_millis(500);
        while !fired.load(Ordering::Acquire) && Instant::now() < deadline {
            let _ = poll_nonblocking(0);
            std::thread::yield_now();
        }
        assert!(
            fired.load(Ordering::Acquire),
            "20 ms timer on timer_poller() must fire within 500 ms even under continuous poll_nonblocking(0)"
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn poll_nonblocking_resignals_wake_token_when_future_timer_pending() {
        let poller = Poller::new_unspawned().unwrap();
        let q = poller.queue.as_raw_fd();
        let wake_fd = poller.wake_reader.as_raw_fd();
        platform::update(q, wake_fd, 0, Interest::Read.bit(), WAKE_TOKEN).unwrap();

        // Insert a future timer and signal wake, then simulate the concurrency race where
        // `poll_nonblocking` passed the fast-path `wake_pending` check before `signal_wake()`.
        let future_key = (
            Instant::now() + Duration::from_secs(60),
            crate::scheduler::new_ref_id(),
        );
        poller
            .timers
            .lock()
            .unwrap()
            .insert(future_key, Waiter::Custom(Box::new(|| {})));
        poller.signal_wake();
        poller.wake_pending.store(false, Ordering::Release);

        // `poll_nonblocking` dequeues WAKE_TOKEN, sees the future timer, and must re-signal
        // both `wake_pending` and `wake_reader` so `beamrt-io` cannot stall in epoll_wait(-1).
        assert!(
            !platform::poll_nonblocking(&poller, q),
            "future timer was not expired so poll_nonblocking should return false"
        );
        assert!(
            poller.wake_pending.load(Ordering::Acquire),
            "re-signal fallback must restore wake_pending = true"
        );
        let mut pfd = libc::pollfd {
            fd: wake_fd,
            events: libc::POLLIN,
            revents: 0,
        };
        let ready = unsafe { libc::poll(&mut pfd, 1, 0) };
        assert_eq!(ready, 1, "wake_reader must remain readable after re-signal");
        assert_ne!(pfd.revents & libc::POLLIN, 0);

        // Verify P3-1 & P3-3: if the only timer has already expired when WAKE_TOKEN is
        // dequeued, `poll_nonblocking` delivers it, returns true, and clears `wake_pending`.
        poller.timers.lock().unwrap().remove(&future_key);
        let expired_fired = std::sync::Arc::new(AtomicBool::new(false));
        let expired_cb = std::sync::Arc::clone(&expired_fired);
        let past_key = (
            Instant::now().checked_sub(Duration::from_millis(1)).unwrap_or_else(Instant::now),
            crate::scheduler::new_ref_id(),
        );
        poller.timers.lock().unwrap().insert(
            past_key,
            Waiter::Custom(Box::new(move || {
                expired_cb.store(true, Ordering::Release);
            })),
        );
        assert!(
            platform::poll_nonblocking(&poller, q),
            "delivering an expired timer on WAKE_TOKEN must return true"
        );
        assert!(expired_fired.load(Ordering::Acquire));
        assert!(
            !poller.wake_pending.load(Ordering::Acquire),
            "wake_pending must be cleared once no future timers remain"
        );
    }

    #[test]
    fn poll_blocking_invokes_on_wake_before_callback_and_breaks_on_signal_wake() {
        let poller = std::sync::Arc::new(Poller::new_unspawned().unwrap());
        let q = poller.queue.as_raw_fd();
        let wake_fd = poller.wake_reader.as_raw_fd();
        platform::update(q, wake_fd, 0, Interest::Read.bit(), WAKE_TOKEN).unwrap();

        // 1. Ready fd: `on_wake` must run strictly BEFORE the watcher callback so that
        //    the waking scheduler clears `sleeping` before `enqueue()` runs on its thread.
        let (rx, mut tx) = UnixStream::pair().unwrap();
        let rx_fd = rx.as_raw_fd();
        let seq = std::sync::Arc::new(std::sync::Mutex::new(Vec::<&'static str>::new()));
        let seq_cb = std::sync::Arc::clone(&seq);
        poller
            .watch(
                rx_fd,
                Interest::Read,
                Box::new(move || {
                    seq_cb.lock().unwrap().push("callback");
                }),
            )
            .unwrap();
        tx.write_all(b"x").unwrap();

        let seq_wake = std::sync::Arc::clone(&seq);
        platform::poll_blocking(
            &poller,
            q,
            Some(Duration::from_millis(200)),
            move || {
                seq_wake.lock().unwrap().push("on_wake");
            },
        );
        assert_eq!(
            *seq.lock().unwrap(),
            vec!["on_wake", "callback"],
            "poll_blocking must invoke on_wake before delivering socket callbacks"
        );
        poller.stop(rx_fd);

        // 2. Blocking wake break: signaling wake from another thread unblocks `poll_blocking`
        //    promptly and still invokes `on_wake`.
        let poller2 = std::sync::Arc::clone(&poller);
        let t = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(15));
            poller2.signal_wake();
        });
        let woke = std::sync::Arc::new(AtomicBool::new(false));
        let woke_cb = std::sync::Arc::clone(&woke);
        let t0 = Instant::now();
        platform::poll_blocking(&poller, q, Some(Duration::from_secs(2)), move || {
            woke_cb.store(true, Ordering::Release);
        });
        t.join().unwrap();
        assert!(woke.load(Ordering::Acquire));
        assert!(
            t0.elapsed() < Duration::from_secs(1),
            "signal_wake must break poll_blocking well before the 2s timeout"
        );
    }

    #[test]
    fn integrated_poll_nonblocking_fires_due_timer_even_without_wake_token() {
        let poller = Poller::new_unspawned_integrated().unwrap();
        let q = poller.queue.as_raw_fd();
        // Empty poller with no due timer returns false.
        assert!(!platform::poll_nonblocking(&poller, q));

        let fired = std::sync::Arc::new(AtomicBool::new(false));
        let fired_cb = std::sync::Arc::clone(&fired);
        let key = (
            Instant::now()
                .checked_sub(Duration::from_millis(1))
                .unwrap_or_else(Instant::now),
            crate::scheduler::new_ref_id(),
        );
        {
            let mut timers = poller.timers.lock().unwrap();
            timers.insert(
                key,
                Waiter::Custom(Box::new(move || {
                    fired_cb.store(true, Ordering::Release);
                })),
            );
            poller.sync_next_timer_ns(&timers);
        }
        // With no WAKE_TOKEN pending (simulating continuous busy-scheduler polling),
        // a due timer must fire immediately in `poll_nonblocking`.
        assert!(
            platform::poll_nonblocking(&poller, q),
            "due timer must fire in poll_nonblocking even when epoll_wait/kevent returns 0"
        );
        assert!(fired.load(Ordering::Acquire));
        assert_eq!(
            poller.next_timer_ns.load(Ordering::Acquire),
            u64::MAX,
            "next_timer_ns must reset to u64::MAX after last timer fires"
        );
    }

    #[test]
    fn integrated_poll_nonblocking_never_drains_wake_and_blocking_drains_before_on_wake() {
        let poller = Poller::new_unspawned_integrated().unwrap();
        let q = poller.queue.as_raw_fd();
        let wake_fd = poller.wake_reader.as_raw_fd();
        let is_readable = || {
            let mut pfd = libc::pollfd {
                fd: wake_fd,
                events: libc::POLLIN,
                revents: 0,
            };
            unsafe { libc::poll(&mut pfd, 1, 0) == 1 && (pfd.revents & libc::POLLIN) != 0 }
        };

        poller.signal_wake();
        assert!(is_readable());
        // Non-blocking scheduler poll must NOT consume the wake byte in integrated mode.
        assert!(!platform::poll_nonblocking(&poller, q));
        assert!(
            is_readable(),
            "poll_nonblocking must leave WAKE_TOKEN unread for the blocking netpoller"
        );

        // Blocking netpoller must drain WAKE_TOKEN strictly BEFORE invoking `on_wake()`.
        let readable_in_on_wake = std::sync::Arc::new(AtomicBool::new(true));
        let flag = std::sync::Arc::clone(&readable_in_on_wake);
        platform::poll_blocking(&poller, q, Some(Duration::from_millis(200)), move || {
            flag.store(is_readable(), Ordering::Release);
        });
        assert!(
            !readable_in_on_wake.load(Ordering::Acquire),
            "poll_blocking must drain WAKE_TOKEN before on_wake() releases netpoll_claimed"
        );
    }

    #[test]
    fn entry_table_direct_and_overflow_fds_and_batch_ready() {
        let mut table: EntryTable<0> = EntryTable::default();
        for &fd in &[0, 7, 4095, 4096, 5000, -1] {
            let e = table.get_or_insert_default(fd);
            e.token = (fd as i64 as u64).wrapping_add(100);
            assert!(table.contains_key(&fd));
            assert_eq!(table.get(&fd).unwrap().token, (fd as i64 as u64).wrapping_add(100));
        }
        assert_eq!(table.values().count(), 6);
        assert!(table.remove(&7).is_some());
        assert!(!table.contains_key(&7));
        assert!(table.remove(&4096).is_some());
        assert!(!table.contains_key(&4096));
        // Reuse removed direct slot cleanly.
        table.get_or_insert_default(7).token = 999;
        assert_eq!(table.get(&7).unwrap().token, 999);

        // Verify `ready_batch` delivers multiple ready sockets in one lock acquisition and
        // strictly drops `Poller::state` BEFORE running callbacks (re-acquiring `has_entry`
        // inside the callback would deadlock if `Poller::state` were still held).
        #[cfg(target_os = "linux")]
        {
            let poller = std::sync::Arc::new(Poller::new_unspawned().unwrap());
            let (a_r, mut a_w) = UnixStream::pair().unwrap();
            let (b_r, mut b_w) = UnixStream::pair().unwrap();
            a_r.set_nonblocking(true).unwrap();
            b_r.set_nonblocking(true).unwrap();
            let fd_a = a_r.as_raw_fd();
            let fd_b = b_r.as_raw_fd();
            let hits = std::sync::Arc::new(AtomicUsize::new(0));
            for fd in [fd_a, fd_b] {
                let p = std::sync::Arc::clone(&poller);
                let h = std::sync::Arc::clone(&hits);
                poller
                    .watch(
                        fd,
                        Interest::Read,
                        Box::new(move || {
                            let _ = p.has_entry(fd);
                            h.fetch_add(1, Ordering::SeqCst);
                        }),
                    )
                    .unwrap();
            }
            a_w.write_all(b"x").unwrap();
            b_w.write_all(b"y").unwrap();
            assert!(platform::poll_nonblocking(&poller, poller.queue.as_raw_fd()));
            assert_eq!(hits.load(Ordering::SeqCst), 2);
            poller.stop(fd_a);
            poller.stop(fd_b);
        }
    }
}
