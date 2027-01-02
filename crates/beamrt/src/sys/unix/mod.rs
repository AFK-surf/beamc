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
        available_parallelism, current, park, park_timeout, sleep, yield_now, Builder, JoinHandle, Thread,
    };

    /// Kernel identifiers only. No pthread pointer survives the call on its
    /// own thread. The scheduler validates the ticket before using a sample.
    #[derive(Clone, Copy)]
    pub(crate) struct Probe {
        #[cfg(target_os = "linux")]
        tid: libc::pid_t,
        #[cfg(target_os = "linux")]
        clock: Option<libc::clockid_t>,
        #[cfg(target_os = "macos")]
        port: libc::mach_port_t,
    }

    impl Probe {
        pub(crate) fn current() -> Self {
            #[cfg(target_os = "linux")]
            {
                let mut id = 0;
                // SAFETY: this pthread is alive and id is writable.
                let ok = unsafe { libc::pthread_getcpuclockid(libc::pthread_self(), &mut id) };
                Self { tid: unsafe { libc::gettid() }, clock: (ok == 0).then_some(id) }
            }
            #[cfg(target_os = "macos")]
            {
                // Borrow the current pthread's Mach port name, without acquiring a send right.
                Self { port: unsafe { libc::pthread_mach_thread_np(libc::pthread_self()) } }
            }
            #[cfg(not(any(target_os = "linux", target_os = "macos")))]
            Self {}
        }

        // The slow state query is needed only for a suspected stall with
        // an unchanged ticket. Mach supplies both fields in the same call.
        pub(crate) fn sample(self) -> Option<Sample> {
            #[cfg(target_os = "linux")]
            {
                let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
                if unsafe { libc::clock_gettime(self.clock?, &mut ts) } != 0 {
                    return None;
                }
                let cpu_ns = ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64;
                Some(Sample { cpu_ns, tid: self.tid })
            }
            #[cfg(target_os = "macos")]
            {
                let mut info = std::mem::MaybeUninit::<libc::thread_basic_info>::uninit();
                let mut count = libc::THREAD_BASIC_INFO_COUNT;
                // SAFETY: count describes the buffer in integer_t units.
                let ret = unsafe {
                    libc::thread_info(self.port, libc::THREAD_BASIC_INFO as _, info.as_mut_ptr().cast(), &mut count)
                };
                if ret != libc::KERN_SUCCESS || count != libc::THREAD_BASIC_INFO_COUNT {
                    return None;
                }
                let info = unsafe { info.assume_init() };
                let ns = |t: libc::time_value_t| t.seconds as u64 * 1_000_000_000 + t.microseconds as u64 * 1000;
                Some(Sample {
                    cpu_ns: ns(info.user_time) + ns(info.system_time),
                    state: match info.run_state {
                        _ if info.suspend_count != 0 => State::Stopped,
                        libc::TH_STATE_RUNNING => State::Running,
                        libc::TH_STATE_WAITING | libc::TH_STATE_UNINTERRUPTIBLE => State::Blocked,
                        _ => State::Stopped,
                    },
                })
            }
            #[cfg(not(any(target_os = "linux", target_os = "macos")))]
            None
        }
    }

    #[derive(Clone, Copy)]
    pub(crate) struct Sample {
        pub(crate) cpu_ns: u64,
        #[cfg(target_os = "linux")]
        tid: libc::pid_t,
        #[cfg(target_os = "macos")]
        state: State,
    }

    #[derive(Clone, Copy)]
    pub(crate) enum State {
        Running,
        Blocked,
        Stopped,
        Unknown,
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn linux_state(stat: &[u8]) -> State {
        // comm can contain ')' and non-UTF8 bytes. State follows the last ')'.
        match stat.rsplit(|&b| b == b')').next() {
            Some([b' ', b'R', b' ', ..]) => State::Running,
            Some([b' ', b'S' | b'D', b' ', ..]) => State::Blocked,
            _ => State::Stopped,
        }
    }

    impl Sample {
        pub(crate) fn state(self) -> State {
            #[cfg(target_os = "linux")]
            {
                std::fs::read(format!("/proc/self/task/{}/stat", self.tid))
                    .map_or(State::Unknown, |stat| linux_state(&stat))
            }
            #[cfg(target_os = "macos")]
            { self.state }
            #[cfg(not(any(target_os = "linux", target_os = "macos")))]
            { State::Unknown }
        }
    }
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
