//! Shared one-shot readiness for native sockets and NIF event descriptors.
//! The kernel wait and all delivery callbacks run outside the registration lock.

use std::collections::{BTreeMap, HashMap};
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::net::UnixStream;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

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

#[derive(Default)]
struct Entry {
    token: u64,
    watches: Watches,
}

impl Entry {
    fn mask(&self) -> u8 {
        Interest::ALL
            .into_iter()
            .filter(|i| self.watches[*i as usize].is_some())
            .fold(0, |mask, i| mask | i.bit())
    }
}

#[derive(Default)]
struct State {
    entries: HashMap<RawFd, Entry>,
    serial: u32,
}

type TimerKey = (Instant, u64);

pub(crate) struct Poller {
    queue: OwnedFd,
    state: Mutex<State>,
    timers: Mutex<BTreeMap<TimerKey, Callback>>,
    wake_reader: UnixStream,
    wake_writer: UnixStream,
    delivering: AtomicBool,
}

const WAKE_TOKEN: u64 = u64::MAX;
static POLLER: OnceLock<Result<Poller, io::Error>> = OnceLock::new();

pub(crate) fn shared() -> io::Result<&'static Poller> {
    let result = POLLER.get_or_init(|| {
        let (wake_reader, wake_writer) = UnixStream::pair()?;
        wake_reader.set_nonblocking(true)?;
        wake_writer.set_nonblocking(true)?;
        let poller = Poller {
            queue: platform::open()?,
            state: Mutex::new(State::default()),
            timers: Mutex::new(BTreeMap::new()),
            wake_reader,
            wake_writer,
            delivering: AtomicBool::new(false),
        };
        platform::update(
            poller.queue.as_raw_fd(),
            poller.wake_reader.as_raw_fd(),
            0,
            Interest::Read.bit(),
            WAKE_TOKEN,
        )?;
        std::thread::Builder::new()
            .name("beamrt-io".into())
            .spawn(|| {
                if let Ok(poller) = POLLER.wait() {
                    platform::run(poller, poller.queue.as_raw_fd());
                }
            })?;
        Ok(poller)
    });
    result.as_ref().map_err(|err| {
        err.raw_os_error().map_or_else(
            || io::Error::new(err.kind(), err.to_string()),
            io::Error::from_raw_os_error,
        )
    })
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
    let watched_fds = POLLER.get().and_then(|poller| {
        let state = poller
            .as_ref()
            .ok()?
            .state
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        Some(state.entries.len())
    });
    PollStats {
        backend: platform::NAME,
        max_fds,
        watched_fds,
    }
}

pub(crate) fn may_deliver() -> bool {
    let Some(Ok(poller)) = POLLER.get() else {
        return false;
    };
    let state = poller.state.lock().unwrap_or_else(|e| e.into_inner());
    !state.entries.is_empty()
        || poller.next_timeout().is_some()
        || poller.delivering.load(Ordering::Acquire)
}

pub(crate) struct Timer {
    poller: &'static Poller,
    key: TimerKey,
}

impl Drop for Timer {
    fn drop(&mut self) {
        let callback = self
            .poller
            .timers
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&self.key);
        drop(callback);
    }
}

impl Poller {
    pub(crate) fn timeout(&'static self, delay: Duration, callback: Callback) -> Timer {
        let key = (Instant::now() + delay, crate::scheduler::new_ref_id());
        let mut timers = self.timers.lock().unwrap_or_else(|e| e.into_inner());
        let wake = timers
            .first_key_value()
            .is_none_or(|(earliest, _)| key < *earliest);
        timers.insert(key, callback);
        drop(timers);
        if wake {
            // A full wake buffer already has a notification waiting.
            let mut stream = &self.wake_writer;
            loop {
                match stream.write(&[0]) {
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    _ => break,
                }
            }
        }
        Timer { poller: self, key }
    }

    fn next_timeout(&self) -> Option<Duration> {
        let timers = self.timers.lock().unwrap_or_else(|e| e.into_inner());
        timers
            .first_key_value()
            .map(|((at, _), _)| at.saturating_duration_since(Instant::now()))
    }

    fn expire_timers(&self) {
        let now = Instant::now();
        self.delivering.store(true, Ordering::Release);
        loop {
            let callback = {
                let mut timers = self.timers.lock().unwrap_or_else(|e| e.into_inner());
                if timers
                    .first_key_value()
                    .is_none_or(|((at, _), _)| *at > now)
                {
                    break;
                }
                timers.pop_first()
            };
            if let Some((_, callback)) = callback {
                callback();
            }
        }
        self.delivering.store(false, Ordering::Release);
    }

    /// Arms one or more interests as a single registration, replacing matches.
    /// The caller must keep the descriptor open until `stop` returns.
    pub(crate) fn arm(&self, fd: RawFd, mut watches: Watches) -> io::Result<()> {
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let previous = state.entries.get(&fd);
        let old = previous.map_or(0, Entry::mask);
        #[cfg(target_os = "macos")]
        let previous_token = previous.map_or(0, |entry| entry.token);
        let new = Interest::ALL
            .into_iter()
            .filter(|i| watches[*i as usize].is_some())
            .fold(old, |mask, i| mask | i.bit());
        if new == 0 {
            return Ok(());
        }
        let token = state.token(fd);
        let update = platform::update(self.queue.as_raw_fd(), fd, old, new, token);
        // Multiple kqueue filters can be installed by the same syscall.
        // A rejected filter does not roll back its successful siblings.
        #[cfg(target_os = "macos")]
        if update.is_err() {
            let _ = platform::update(self.queue.as_raw_fd(), fd, new, old, previous_token);
        }
        update?;
        let entry = state.entries.entry(fd).or_default();
        entry.token = token;
        for (slot, new) in entry.watches.iter_mut().zip(&mut watches) {
            if new.is_some() {
                std::mem::swap(slot, new);
            }
        }
        Ok(())
    }

    pub(crate) fn watch(
        &self,
        fd: RawFd,
        interest: Interest,
        callback: Callback,
    ) -> io::Result<()> {
        let mut watches = Watches::default();
        watches[interest as usize] = Some(callback);
        self.arm(fd, watches)
    }

    pub(crate) fn cancel(&self, fd: RawFd, interest: Interest) -> bool {
        self.remove(fd, interest.bit(), None).0 & interest.bit() != 0
    }

    pub(crate) fn stop(&self, fd: RawFd) {
        self.remove(fd, u8::MAX, None);
    }

    fn ready(&self, token: u64, mask: u8) {
        if token == WAKE_TOKEN {
            let mut stream = &self.wake_reader;
            let mut buf = [0u8; 512];
            loop {
                match stream.read(&mut buf) {
                    Ok(n) if n > 0 => continue,
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    _ => break,
                }
            }
            let read = Interest::Read.bit();
            let _ = platform::update(
                self.queue.as_raw_fd(),
                stream.as_raw_fd(),
                read,
                read,
                WAKE_TOKEN,
            );
            return;
        }
        self.delivering.store(true, Ordering::Release);
        let (_, ready) = self.remove(token as RawFd, mask, Some(token));
        for callback in ready.into_iter().flatten() {
            callback();
        }
        self.delivering.store(false, Ordering::Release);
    }

    fn remove(&self, fd: RawFd, mask: u8, fired: Option<u64>) -> (u8, Watches) {
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let Some(entry) = state.entries.get(&fd) else {
            return (0, Watches::default());
        };
        if fired.is_some_and(|token| token != entry.token) {
            return (0, Watches::default());
        }
        let before = entry.mask();
        let removed = before & mask;
        let remaining = before & !mask;
        if removed == 0 && fired.is_none() {
            return (0, Watches::default());
        }
        let token = state.token(fd);
        // A failing update means the registration is no longer usable,
        // e.g. a borrowed event descriptor was closed without STOP.
        let updated = platform::update(self.queue.as_raw_fd(), fd, before, remaining, token);
        if remaining == 0 || updated.is_err() {
            #[cfg(target_os = "macos")]
            if updated.is_err() && remaining != 0 {
                let _ = platform::update(self.queue.as_raw_fd(), fd, remaining, 0, token);
            }
            let entry = state.entries.remove(&fd).unwrap_or_default();
            drop(state);
            let mut watches = entry.watches;
            if fired.is_some() {
                for interest in Interest::ALL {
                    if removed & interest.bit() == 0 {
                        watches[interest as usize] = None;
                    }
                }
            }
            return (removed, watches);
        }
        let mut watches = Watches::default();
        if let Some(entry) = state.entries.get_mut(&fd) {
            entry.token = token;
            for interest in Interest::ALL {
                if removed & interest.bit() != 0 {
                    watches[interest as usize] = entry.watches[interest as usize].take();
                }
            }
        }
        (removed, watches)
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

    pub(super) fn update(q: RawFd, fd: RawFd, old: u8, new: u8, token: u64) -> io::Result<()> {
        let op = match (old, new) {
            (_, 0) => libc::EPOLL_CTL_DEL,
            (0, _) => libc::EPOLL_CTL_ADD,
            _ => libc::EPOLL_CTL_MOD,
        };
        let mut flags = libc::EPOLLONESHOT;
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
        let rc = unsafe { libc::epoll_ctl(q, op, fd, &mut event) };
        if rc == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    pub(super) fn run(poller: &Poller, q: RawFd) {
        let mut events = [libc::epoll_event { events: 0, u64: 0 }; 64];
        loop {
            poller.expire_timers();
            let timeout = poller.next_timeout().map_or(-1, |d| {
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
            for event in &events[..n as usize] {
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
                poller.ready(event.u64, mask);
            }
        }
    }
}

#[cfg(target_os = "macos")]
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

    pub(super) fn run(poller: &Poller, q: RawFd) {
        let mut events: [libc::kevent; 64] = unsafe { std::mem::zeroed() };
        loop {
            poller.expire_timers();
            let timeout = poller.next_timeout().map(|d| libc::timespec {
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
        let poller = shared().unwrap();
        let (rx, _tx) = UnixStream::pair().unwrap();
        let fd = rx.as_raw_fd();
        let (sent, delivered) = std::sync::mpsc::channel();
        let first = sent.clone();
        poller
            .watch(fd, Interest::Read, Box::new(move || first.send(1).unwrap()))
            .unwrap();
        let old = poller.state.lock().unwrap().entries[&fd].token;
        assert!(poller.cancel(fd, Interest::Read));
        poller
            .watch(fd, Interest::Read, Box::new(move || sent.send(2).unwrap()))
            .unwrap();
        let new = poller.state.lock().unwrap().entries[&fd].token;
        poller.ready(old, Interest::Read.bit());
        assert!(delivered.try_recv().is_err());
        poller.ready(new, Interest::Read.bit());
        assert_eq!(delivered.try_recv().unwrap(), 2);
        assert!(!poller.cancel(fd, Interest::Read));
    }
}
