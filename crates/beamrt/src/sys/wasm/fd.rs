use std::io;

use super::errno::{EIO, ENOTSUP};

pub(crate) const STDIN_FILENO: i32 = 0;
pub(crate) const STDOUT_FILENO: i32 = 1;
pub(crate) const STDERR_FILENO: i32 = 2;

#[cfg(not(target_os = "wasi"))]
#[link(wasm_import_module = "beamrt_host")]
extern "C" {
    #[link_name = "write"]
    fn host_write(fd: i32, bytes: *const u8, len: usize) -> i32;
}

#[cfg(target_os = "wasi")]
pub(crate) fn write_all_tty(fd: i32, data: &[u8]) -> io::Result<()> {
    use io::Write;
    fn write(mut out: impl Write, data: &[u8]) -> io::Result<()> {
        out.write_all(data)?;
        out.flush()
    }
    match fd {
        STDOUT_FILENO => write(io::stdout().lock(), data),
        STDERR_FILENO => write(io::stderr().lock(), data),
        _ => Err(io::Error::from_raw_os_error(ENOTSUP)),
    }
}

#[cfg(not(target_os = "wasi"))]
pub(crate) fn write_all_tty(fd: i32, mut data: &[u8]) -> io::Result<()> {
    if !matches!(fd, STDOUT_FILENO | STDERR_FILENO) {
        return Err(io::Error::from_raw_os_error(ENOTSUP));
    }
    while !data.is_empty() {
        let len = data.len().min(i32::MAX as usize);
        // The slice stays live through the synchronous host call.
        let written = unsafe { host_write(fd, data.as_ptr(), len) };
        if written < 0 {
            return Err(io::Error::from_raw_os_error(
                written.checked_neg().unwrap_or(EIO),
            ));
        }
        if written == 0 || written as usize > len {
            return Err(io::Error::from_raw_os_error(EIO));
        }
        data = &data[written as usize..];
    }
    Ok(())
}

pub fn ignore_sigpipe() {}

pub fn write_fd_all(fd: i32, data: &[u8]) -> Result<(), i32> {
    write_all_tty(fd, data).map_err(|e| e.raw_os_error().unwrap_or(EIO))
}

pub(crate) fn write_stdout(data: &[u8]) {
    let _ = write_fd_all(STDOUT_FILENO, data);
}
