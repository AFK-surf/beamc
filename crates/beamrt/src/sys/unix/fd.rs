use libc::{fcntl, F_GETFL, F_SETFL, O_NONBLOCK};
pub(crate) use libc::{nfds_t, poll, pollfd, read, write, EAGAIN, EINTR, POLLIN, POLLOUT};

/// Writes all of `data` to `fd` (blocking; retries `EINTR`, waits out `EAGAIN` with
/// poll(2) in case the descriptor was left non-blocking by someone else).
pub(crate) fn write_all(fd: i32, mut data: &[u8]) -> Result<(), i32> {
    while !data.is_empty() {
        let w = unsafe { write(fd, data.as_ptr().cast(), data.len()) };
        if w > 0 {
            data = &data[w as usize..];
            continue;
        }
        let e = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
        if w < 0 && e == EINTR {
            continue;
        }
        if w < 0 && e == EAGAIN {
            let mut p = pollfd {
                fd,
                events: POLLOUT,
                revents: 0,
            };
            unsafe { poll(&mut p, 1, 100) };
            continue;
        }
        return Err(e);
    }
    Ok(())
}
pub(crate) fn set_nonblocking(fd: i32) {
    unsafe {
        let fl = fcntl(fd, F_GETFL);
        fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    }
}

pub(crate) fn write_all_tty(fd: i32, mut data: &[u8]) -> std::io::Result<()> {
    while !data.is_empty() {
        let written = unsafe { libc::write(fd, data.as_ptr().cast(), data.len()) };
        if written < 0 {
            let err = std::io::Error::last_os_error();
            if err.kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            if err.kind() == std::io::ErrorKind::WouldBlock {
                // `write_nif` runs on a dirty-IO thread; wait for writability if
                // stdout/stderr is `O_NONBLOCK` instead of crashing `standard_error`.
                let mut pfd = libc::pollfd {
                    fd,
                    events: libc::POLLOUT,
                    revents: 0,
                };
                let rc = unsafe { libc::poll(&mut pfd, 1, -1) };
                if rc < 0 {
                    let poll_err = std::io::Error::last_os_error();
                    if poll_err.kind() == std::io::ErrorKind::Interrupted {
                        continue;
                    }
                    return Err(poll_err);
                }
                continue;
            }
            return Err(err);
        }
        if written == 0 {
            return Err(std::io::Error::from_raw_os_error(libc::EIO));
        }
        data = &data[written as usize..];
    }
    Ok(())
}

pub fn ignore_sigpipe() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| unsafe {
        crate::sys::signal::signal(crate::sys::signal::SIGPIPE, crate::sys::signal::SIG_IGN);
    });
}

pub fn write_fd_all(fd: i32, data: &[u8]) -> Result<(), i32> {
    ignore_sigpipe();
    write_all(fd, data)
}

pub(crate) fn write_stdout(bytes: &[u8]) {
    use std::io::Write;
    let _ = std::io::stdout().flush();
    let _ = write_fd_all(1, bytes);
}
