//! Socket readiness and socket timers of the bare reactor, for the `inet` driver.
//!
//! The host watches the sockets (`socket_watch`) and reports readiness between steps with
//! `beamrt_wasm_socket_ready`. The reports wait here until the next step, whose scheduler loop
//! runs them ([`run`]), so the driver works inside `step` only, like the rest of the runtime.

use crate::net::prim_inet::{self, Driver};
use std::collections::{BTreeMap, VecDeque};
use std::io;
use std::sync::{Mutex, MutexGuard, Weak};
use std::time::Duration;

#[derive(Clone, Copy)]
pub(crate) enum Interest {
    Read,
    Write,
}

impl Interest {
    const ALL: [Self; 2] = [Self::Read, Self::Write];

    /// Its bit in the masks shared with the host.
    fn bit(self) -> i32 {
        match self {
            Self::Read => beamc_wasm_abi::SOCKET_READABLE,
            Self::Write => beamc_wasm_abi::SOCKET_WRITABLE,
        }
    }
}

/// The driver to tell, and the id of its registration (or of its timeout).
type Waiter = (Weak<Driver>, u64);

struct State {
    watches: BTreeMap<i32, [Option<Waiter>; 2]>,
    /// Readiness the host reported since the last step, in its order.
    ready: VecDeque<(i32, i32)>,
    timers: BTreeMap<(u64, u64), Waiter>,
    next_timer: u64,
}

static STATE: Mutex<State> = Mutex::new(State {
    watches: BTreeMap::new(),
    ready: VecDeque::new(),
    timers: BTreeMap::new(),
    next_timer: 0,
});

/// Never held while a driver runs: it arms and cancels from its callbacks.
fn state() -> MutexGuard<'static, State> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

#[link(wasm_import_module = "beamrt_host")]
extern "C" {
    #[link_name = "socket_watch"]
    fn host_watch(fd: i32, events: i32);
}

fn mask(waiters: &[Option<Waiter>; 2]) -> i32 {
    Interest::ALL
        .into_iter()
        .filter(|i| waiters[*i as usize].is_some())
        .fold(0, |mask, i| mask | i.bit())
}

/// The one poller: its state is [`STATE`].
pub(crate) struct Poller;

pub(crate) fn timer_poller() -> io::Result<&'static Poller> {
    Ok(&Poller)
}

impl Poller {
    pub(crate) fn watch_inet(&self, fd: i32, interest: Interest, driver: Weak<Driver>, id: u64) {
        let mask = {
            let mut state = state();
            let waiters = state.watches.entry(fd).or_default();
            waiters[interest as usize] = Some((driver, id));
            mask(waiters)
        };
        unsafe { host_watch(fd, mask) };
    }

    pub(crate) fn cancel(&self, fd: i32, interest: Interest) -> bool {
        let mask = {
            let mut state = state();
            let Some(waiters) = state.watches.get_mut(&fd) else {
                return false;
            };
            if waiters[interest as usize].take().is_none() {
                return false;
            }
            let mask = mask(waiters);
            if mask == 0 {
                state.watches.remove(&fd);
            }
            mask
        };
        unsafe { host_watch(fd, mask) };
        true
    }

    /// Forgets the socket, which is about to close.
    pub(crate) fn stop(&self, fd: i32) {
        let mut state = state();
        let watched = state.watches.remove(&fd).is_some();
        state.ready.retain(|(ready, _)| *ready != fd);
        drop(state);
        if watched {
            unsafe { host_watch(fd, 0) };
        }
    }

    pub(crate) fn timeout_inet(&self, after: Duration, driver: Weak<Driver>, id: u64) -> Timer {
        let now = crate::scheduler::runtime().now_ms();
        let deadline = now.saturating_add(u64::try_from(after.as_millis()).unwrap_or(u64::MAX));
        let mut state = state();
        state.next_timer += 1;
        let key = (deadline, state.next_timer);
        state.timers.insert(key, (driver, id));
        Timer(key)
    }
}

/// A pending timeout, cancelled on drop.
pub(crate) struct Timer((u64, u64));

impl Drop for Timer {
    fn drop(&mut self) {
        // The waiter is dropped after the lock: a driver's last reference could go with it.
        let waiter = state().timers.remove(&self.0);
        drop(waiter);
    }
}

/// The host reports `events` for `fd`; bits the runtime does not watch are ignored.
pub(crate) fn host_ready(fd: i32, events: i32) {
    state().ready.push_back((fd, events));
}

/// Runs what is due: reported readiness in the host's order, then expired timeouts, then the
/// ports that end after a close.
pub(crate) fn run(now: u64) {
    loop {
        let mut due: [Option<(Interest, Waiter)>; 2] = [None, None];
        {
            let mut state = state();
            let Some((fd, events)) = state.ready.pop_front() else {
                break;
            };
            let Some(waiters) = state.watches.get_mut(&fd) else {
                continue;
            };
            // A report uses up the watches it names: the driver arms again what it needs.
            for interest in Interest::ALL {
                if events & interest.bit() != 0 {
                    due[interest as usize] =
                        waiters[interest as usize].take().map(|waiter| (interest, waiter));
                }
            }
            if mask(waiters) == 0 {
                state.watches.remove(&fd);
            }
        }
        for (interest, (driver, id)) in due.into_iter().flatten() {
            if let Some(driver) = driver.upgrade() {
                driver.ready(interest, id);
            }
        }
    }
    loop {
        let (driver, id) = {
            let mut state = state();
            match state.timers.first_entry() {
                Some(timer) if timer.key().0 <= now => timer.remove(),
                _ => break,
            }
        };
        if let Some(driver) = driver.upgrade() {
            driver.timed_out(id);
        }
    }
    prim_inet::run_port_exits();
}

/// When the first socket timeout is due.
pub(crate) fn next_deadline() -> Option<u64> {
    state().timers.first_key_value().map(|((deadline, _), _)| *deadline)
}
