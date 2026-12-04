//! POSIX signal dispositions and delivery to OTP's erl_signal_server.
//! The handler performs only lock-free atomics and a nonblocking write.

use crate::bif::{BifResult, Exc};
use crate::process::Process;
use crate::term::Eterm;
use std::io::{self, PipeReader, PipeWriter, Read};
use std::os::fd::AsRawFd;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};
use std::sync::Mutex;

const SIGNALS: &[(&str, i32)] = &[
    ("sighup", libc::SIGHUP),
    ("sigquit", libc::SIGQUIT),
    ("sigabrt", libc::SIGABRT),
    ("sigalrm", libc::SIGALRM),
    ("sigterm", libc::SIGTERM),
    ("sigusr1", libc::SIGUSR1),
    ("sigusr2", libc::SIGUSR2),
    ("sigchld", libc::SIGCHLD),
    ("sigstop", libc::SIGSTOP),
    ("sigtstp", libc::SIGTSTP),
    ("sigcont", libc::SIGCONT),
    ("sigwinch", libc::SIGWINCH),
    #[cfg(any(target_os = "macos", target_os = "openbsd"))]
    ("siginfo", libc::SIGINFO),
];

static RELAY: Mutex<Option<PipeWriter>> = Mutex::new(None);
static RELAY_FD: AtomicI32 = AtomicI32::new(-1);
static PENDING: AtomicU64 = AtomicU64::new(0);

#[cfg(target_os = "linux")]
unsafe fn errno() -> *mut i32 {
    libc::__errno_location()
}

#[cfg(target_os = "macos")]
unsafe fn errno() -> *mut i32 {
    libc::__error()
}

#[cfg(target_os = "openbsd")]
unsafe fn errno() -> *mut i32 {
    libc::__errno()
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
    std::thread::Builder::new()
        .name("beamrt-signals".into())
        .spawn(move || forward(read))?;
    *relay = Some(write);
    RELAY_FD.store(fd, Ordering::Release);
    Ok(())
}

/// Signals routed to `erl_signal_server` by default when booting OTP, matching ERTS.
const OTP_DEFAULT_HANDLED: &[i32] = &[libc::SIGTERM, libc::SIGQUIT, libc::SIGUSR1];

fn install_disposition(signal: i32, disposition: libc::sighandler_t) -> io::Result<()> {
    // OTP accepts sigstop, whose disposition POSIX fixes.
    if signal == libc::SIGSTOP {
        return Ok(());
    }
    let mut action: libc::sigaction = unsafe { core::mem::zeroed() };
    action.sa_sigaction = disposition;
    action.sa_flags = libc::SA_RESTART;
    unsafe {
        libc::sigemptyset(&mut action.sa_mask);
        if libc::sigaction(signal, &action, core::ptr::null_mut()) != 0 {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

/// Installs ERTS's default `erl_signal_server` signal handlers for OTP-booted executables.
pub(crate) fn install_otp_defaults() -> io::Result<()> {
    start_relay()?;
    let handler = handle as *const () as libc::sighandler_t;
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
        libc::SIG_IGN
    } else if args[1] == crate::atom!("default") {
        libc::SIG_DFL
    } else if args[1] == crate::atom!("handle") {
        start_relay().map_err(|_| Exc::system_limit())?;
        handle as *const () as libc::sighandler_t
    } else {
        return Err(Exc::badarg());
    };
    install_disposition(signal, disposition).map_err(|_| Exc::badarg())?;
    Ok(Eterm::OK)
}
