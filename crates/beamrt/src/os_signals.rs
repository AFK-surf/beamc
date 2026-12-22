//! POSIX signal dispositions and delivery to OTP's erl_signal_server.
//! The handler performs only lock-free atomics and a nonblocking write.

use crate::sys::signal;
use crate::bif::{BifResult, Exc};
use crate::process::Process;
use crate::term::Eterm;
use std::cell::Cell;
use std::io::{self, PipeReader, PipeWriter, Read};
use std::os::fd::AsRawFd;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};
use std::sync::Mutex;

const SIGNALS: &[(&str, i32)] = &[
    ("sighup", signal::SIGHUP),
    ("sigquit", signal::SIGQUIT),
    ("sigabrt", signal::SIGABRT),
    ("sigalrm", signal::SIGALRM),
    ("sigterm", signal::SIGTERM),
    ("sigusr1", signal::SIGUSR1),
    ("sigusr2", signal::SIGUSR2),
    ("sigchld", signal::SIGCHLD),
    ("sigstop", signal::SIGSTOP),
    ("sigtstp", signal::SIGTSTP),
    ("sigcont", signal::SIGCONT),
    ("sigwinch", signal::SIGWINCH),
    #[cfg(any(target_os = "macos", target_os = "openbsd"))]
    ("siginfo", signal::SIGINFO),
];

thread_local! {
    static SCHEDULER_MASK: Cell<Option<signal::sigset_t>> = const { Cell::new(None) };
}

fn change_mask(how: i32, set: Option<&signal::sigset_t>) -> io::Result<signal::sigset_t> {
    let mut old = core::mem::MaybeUninit::uninit();
    // pthread_sigmask returns the error number directly and initializes old on success.
    let set = set.map_or(core::ptr::null(), core::ptr::from_ref);
    let error = unsafe { signal::pthread_sigmask(how, set, old.as_mut_ptr()) };
    if error == 0 {
        Ok(unsafe { old.assume_init() })
    } else {
        Err(io::Error::from_raw_os_error(error))
    }
}

/// Block managed asynchronous signals before this thread can enter an Erlang stack.
/// The entry thread waits on its OS stack and keeps the process's inherited mask.
pub(crate) fn block_on_scheduler() -> io::Result<()> {
    let mut set: signal::sigset_t = unsafe { core::mem::zeroed() };
    unsafe {
        signal::sigemptyset(&mut set);
        for &(_, signal) in SIGNALS {
            signal::sigaddset(&mut set, signal);
        }
    }
    let inherited = change_mask(signal::SIG_BLOCK, Some(&set))?;
    // Remember only the signals this runtime blocked, so children keep any blocks set by the host.
    unsafe {
        for &(_, signal) in SIGNALS {
            if signal::sigismember(&inherited, signal) == 1 {
                signal::sigdelset(&mut set, signal);
            }
        }
    }
    SCHEDULER_MASK.set(Some(set));
    Ok(())
}

/// External ports inherit the host mask rather than the scheduler's additional blocks.
pub(crate) fn child_mask() -> io::Result<Option<signal::sigset_t>> {
    let Some(blocked) = SCHEDULER_MASK.get() else {
        return Ok(None);
    };
    let mut mask = change_mask(signal::SIG_SETMASK, None)?;
    for &(_, signal) in SIGNALS {
        // Both sets are initialized, and all signal numbers come from SIGNALS.
        unsafe {
            if signal::sigismember(&blocked, signal) == 1 {
                signal::sigdelset(&mut mask, signal);
            }
        }
    }
    Ok(Some(mask))
}

pub(crate) fn set_child_mask(mask: &signal::sigset_t) -> io::Result<()> {
    change_mask(signal::SIG_SETMASK, Some(mask)).map(|_| ())
}

static RELAY: Mutex<Option<PipeWriter>> = Mutex::new(None);
pub(crate) static RELAY_FD: AtomicI32 = AtomicI32::new(-1);
pub(crate) static PENDING: AtomicU64 = AtomicU64::new(0);

#[cfg(target_os = "linux")]
unsafe fn errno() -> *mut i32 {
    signal::errno()
}

#[cfg(target_os = "macos")]
unsafe fn errno() -> *mut i32 {
    signal::errno()
}

#[cfg(target_os = "openbsd")]
unsafe fn errno() -> *mut i32 {
    signal::errno()
}

extern "C" fn handle(signum: i32) {
    let fd = RELAY_FD.load(Ordering::Acquire);
    if fd < 0 || !(1..64).contains(&signum) {
        return;
    }
    let bit = 1u64 << signum;
    if PENDING.fetch_or(bit, Ordering::Release) & bit == 0 {
        let byte = 0u8;
        // Write is async-signal-safe. A full pipe already has a wakeup queued.
        unsafe {
            let errno = errno();
            let saved = *errno;
            while libc::write(fd, (&byte as *const u8).cast(), 1) < 0 && *errno == libc::EINTR {}
            *errno = saved;
        }
    }
}

fn forward(mut pipe: PipeReader) {
    let mut wakeups = [0; 128];
    loop {
        match pipe.read(&mut wakeups) {
            Ok(0) => return,
            Ok(_) => {
                let mask = PENDING.swap(0, Ordering::AcqRel);
                for &(atom, signum) in SIGNALS {
                    if mask & (1u64 << signum) != 0 {
                        crate::scheduler::send_external(
                            crate::atom!("erl_signal_server"),
                            |heap| {
                                crate::heap::make_tuple(
                                    heap,
                                    &[crate::atom!("notify"), crate::atom::atom(atom)],
                                )
                            },
                        );
                    }
                }
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(_) => return,
        }
    }
}

fn start_relay() -> io::Result<()> {
    let mut relay = RELAY.lock().unwrap_or_else(|e| e.into_inner());
    if relay.is_some() {
        return Ok(());
    }
    let (read, write) = io::pipe()?;
    let fd = write.as_raw_fd();
    unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        if flags == -1 || libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) == -1 {
            return Err(io::Error::last_os_error());
        }
    }
    let blocked = SCHEDULER_MASK.get();
    crate::sys::thread::Builder::new()
        .name("beamrt-signals".into())
        .spawn(move || {
            if let Some(blocked) = blocked {
                change_mask(signal::SIG_UNBLOCK, Some(&blocked)).expect("restore signal relay mask");
            }
            forward(read);
        })?;
    *relay = Some(write);
    RELAY_FD.store(fd, Ordering::Release);
    Ok(())
}

/// Signals routed to `erl_signal_server` by default when booting OTP, matching ERTS.
const OTP_DEFAULT_HANDLED: &[i32] = &[signal::SIGTERM, signal::SIGQUIT, signal::SIGUSR1];

fn install_disposition(signal: i32, disposition: signal::sighandler_t) -> io::Result<()> {
    // OTP accepts sigstop, whose disposition POSIX fixes.
    if signal == signal::SIGSTOP {
        return Ok(());
    }
    let mut action: signal::sigaction = unsafe { core::mem::zeroed() };
    action.sa_sigaction = disposition;
    action.sa_flags = signal::SA_RESTART;
    unsafe {
        signal::sigemptyset(&mut action.sa_mask);
        if signal::sigaction(signal, &action, core::ptr::null_mut()) != 0 {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

/// Installs ERTS's default `erl_signal_server` signal handlers for OTP-booted executables.
pub(crate) fn install_otp_defaults() -> io::Result<()> {
    start_relay()?;
    let handler = handle as *const () as signal::sighandler_t;
    for &signal in OTP_DEFAULT_HANDLED {
        install_disposition(signal, handler)?;
    }
    Ok(())
}

pub fn set_signal(_: &mut Process, args: &[Eterm]) -> BifResult {
    let name = crate::atom::name(args[0].atom_id())
        .filter(|_| args[0].is_atom())
        .ok_or_else(Exc::badarg)?;
    let &(_, signal) = SIGNALS
        .iter()
        .find(|(atom, _)| *atom == name)
        .ok_or_else(Exc::badarg)?;
    let disposition = if args[1] == crate::atom!("ignore") {
        signal::SIG_IGN
    } else if args[1] == crate::atom!("default") {
        signal::SIG_DFL
    } else if args[1] == crate::atom!("handle") {
        start_relay().map_err(|_| Exc::system_limit())?;
        handle as *const () as signal::sighandler_t
    } else {
        return Err(Exc::badarg());
    };
    install_disposition(signal, disposition).map_err(|_| Exc::badarg())?;
    Ok(Eterm::OK)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The Wasm targets accept the same names (`os_signal_names`).
    #[test]
    fn the_signal_names_are_the_shared_ones() {
        let names: Vec<&str> =
            SIGNALS.iter().map(|(name, _)| *name).filter(|name| *name != "siginfo").collect();
        assert_eq!(names, crate::os_signal_names::OTP_SIGNALS);
    }

    fn stack_thread_mask_is_safe() -> bool {
        let mut mask = core::mem::MaybeUninit::uninit();
        unsafe {
            assert_eq!(
                signal::pthread_sigmask(signal::SIG_BLOCK, core::ptr::null(), mask.as_mut_ptr()),
                0
            );
            let mask = mask.assume_init();
            SIGNALS.iter().all(|&(_, signal)| {
                // SIGSTOP cannot be blocked.
                signal == signal::SIGSTOP || signal::sigismember(&mask, signal) == 1
            })
        }
    }

    #[test]
    fn normal_and_dirty_schedulers_block_managed_signals() {
        let result = crate::scheduler::spawn_and_wait(
            |proc| {
                assert!(stack_thread_mask_is_safe());
                for io in [false, true] {
                    assert_eq!(
                        proc.run_dirty(io, |_| u64::from(stack_thread_mask_is_safe())),
                        1
                    );
                }
            },
            crate::scheduler::SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }
}
