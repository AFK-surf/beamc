//! The signals `os:set_signal/2` accepts on every target, as OTP 29 does on Linux
//! (`erts_set_signal`, `erts/emulator/sys/unix/sys.c`). macOS and OpenBSD also accept
//! `siginfo`, which the native table adds.

pub(crate) const OTP_SIGNALS: &[&str] = &[
    "sighup", "sigquit", "sigabrt", "sigalrm", "sigterm", "sigusr1", "sigusr2", "sigchld",
    "sigstop", "sigtstp", "sigcont", "sigwinch",
];
