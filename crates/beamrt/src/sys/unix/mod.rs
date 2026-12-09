pub(crate) mod fd;
pub(crate) mod memory;
pub mod nif;

pub(crate) mod clock {
    pub(crate) use std::time::Instant;
    use std::time::{SystemTime, UNIX_EPOCH};

    pub(crate) fn system_time_ns() -> i128 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos() as i128)
    }

    pub(crate) fn process_cpu_ms() -> i64 {
        let mut ts = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: the out-pointer refers to a writable timespec.
        if unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut ts) } != 0 {
            return 0;
        }
        ts.tv_sec * 1000 + ts.tv_nsec / 1_000_000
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
