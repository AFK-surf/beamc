pub(crate) mod clock;
#[cfg(not(target_os = "wasi"))]
pub(crate) mod env;
pub(crate) mod errno;
pub(crate) mod fd;
pub(crate) mod memory;
pub mod nif;
pub(crate) mod random;

pub(crate) mod tty {
    pub(crate) use super::fd::{STDERR_FILENO, STDIN_FILENO, STDOUT_FILENO};
    #[allow(non_camel_case_types)]
    pub(crate) type wchar_t = i32;

    pub(crate) unsafe fn isatty(_fd: i32) -> i32 {
        0
    }

    pub(crate) fn is_open(fd: i32) -> bool {
        matches!(fd, STDOUT_FILENO | STDERR_FILENO)
    }

    pub(crate) fn window_size(_fd: i32) -> Option<(u16, u16)> {
        None
    }
}
