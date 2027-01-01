pub(crate) mod fd;
pub(crate) mod memory;
pub mod nif;

/// In place of the host's in tests of the builtins that only Wasm has.
#[cfg(test)]
pub(crate) mod random {
    pub(crate) const CHUNK: usize = 65_536;

    pub(crate) fn fill(out: &mut [u8]) -> Result<(), i32> {
        use std::io::Read;
        let read = std::fs::File::open("/dev/urandom").and_then(|mut file| file.read_exact(out));
        read.map_err(|e| e.raw_os_error().unwrap_or(-1))
    }
}

pub(crate) mod clock {
    pub(crate) use std::time::Instant;
    use std::time::{SystemTime, UNIX_EPOCH};

    pub(crate) fn system_time_ns() -> i128 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos() as i128)
    }

    pub(crate) fn process_cpu_ms() -> i64 {
        let ts = read(libc::CLOCK_PROCESS_CPUTIME_ID);
        ts.tv_sec * 1000 + ts.tv_nsec / 1_000_000
    }

    /// Nanoseconds of processor time this thread has had.
    pub(crate) fn thread_cpu_ns() -> u64 {
        let ts = read(libc::CLOCK_THREAD_CPUTIME_ID);
        ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64
    }

    fn read(clock: libc::clockid_t) -> libc::timespec {
        let mut ts = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: the out-pointer refers to a writable timespec, which a failed call leaves as it is.
        unsafe { libc::clock_gettime(clock, &mut ts) };
        ts
    }
}

pub(crate) mod thread {
    pub(crate) use std::thread::{
        available_parallelism, current, park, park_timeout, sleep, yield_now, Builder, Thread,
    };
}

pub(crate) mod signal {
    #[cfg(target_os = "openbsd")]
    pub(crate) use libc::__errno as errno;
    #[cfg(target_os = "linux")]
    pub(crate) use libc::__errno_location as errno;
    #[cfg(target_os = "macos")]
    pub(crate) use libc::__error as errno;
    #[cfg(any(target_os = "macos", target_os = "openbsd"))]
    pub(crate) use libc::SIGINFO;
    pub(crate) use libc::{
        pthread_sigmask, sigaction, sigaddset, sigdelset, sigemptyset, sighandler_t, sigismember,
        signal, sigset_t, SA_RESTART, SIGABRT, SIGALRM, SIGCHLD, SIGCONT, SIGHUP, SIGPIPE, SIGQUIT,
        SIGSTOP, SIGTERM, SIGTSTP, SIGUSR1, SIGUSR2, SIGWINCH, SIG_BLOCK, SIG_DFL, SIG_IGN,
        SIG_SETMASK, SIG_UNBLOCK,
    };
}

pub(crate) mod tty {
    pub(crate) use libc::{isatty, wchar_t, STDERR_FILENO, STDIN_FILENO, STDOUT_FILENO};

    pub(crate) fn is_open(fd: i32) -> bool {
        (unsafe { libc::fcntl(fd, libc::F_GETFD) }) != -1
    }

    pub(crate) fn window_size(fd: i32) -> Option<(u16, u16)> {
        let mut size: libc::winsize = unsafe { core::mem::zeroed() };
        let result = unsafe { libc::ioctl(fd, libc::TIOCGWINSZ as _, &mut size) };
        (result == 0).then_some((size.ws_col, size.ws_row))
    }
}
