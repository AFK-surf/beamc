use std::io;
use std::os::fd::RawFd;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(crate) static ACTIVE_JOBS: AtomicUsize = AtomicUsize::new(0);

pub(super) fn may_deliver() -> bool {
    ACTIVE_JOBS.load(Ordering::SeqCst) != 0
}

pub(super) struct Pending;

impl Pending {
    pub fn new() -> Self {
        ACTIVE_JOBS.fetch_add(1, Ordering::SeqCst);
        Self
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        ACTIVE_JOBS.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Limit work submitted by one transfer before returning it to the poller.
pub(super) const CHUNK_SIZE: u64 = 1024 * 1024;

pub(super) struct Step {
    pub bytes: u64,
    pub result: io::Result<Status>,
}

pub(super) enum Status {
    Continue,
    Eof,
}

#[cfg(target_os = "linux")]
pub(super) fn send(socket: RawFd, file: RawFd, mut offset: i64, count: u64) -> Step {
    // SAFETY: both descriptors are owned through the call, and an explicit
    // offset keeps the caller's file position unchanged.
    let sent = unsafe { libc::sendfile(socket, file, &mut offset, count as usize) };
    if sent < 0 {
        return incomplete(0, io::Error::last_os_error());
    }
    Step {
        bytes: sent as u64,
        result: Ok(if sent == 0 {
            Status::Eof
        } else {
            Status::Continue
        }),
    }
}

#[cfg(target_os = "macos")]
pub(super) fn send(socket: RawFd, file: RawFd, offset: i64, count: u64) -> Step {
    let mut sent = count as libc::off_t;
    // SAFETY: both descriptors and the in/out length are live. No headers or
    // trailers are passed. Darwin reports partial bytes even on EAGAIN.
    let rc = unsafe { libc::sendfile(file, socket, offset, &mut sent, std::ptr::null_mut(), 0) };
    if rc < 0 {
        return incomplete(sent.max(0) as u64, io::Error::last_os_error());
    }
    Step {
        bytes: sent as u64,
        result: Ok(if sent as u64 == count {
            Status::Continue
        } else {
            Status::Eof
        }),
    }
}

fn incomplete(bytes: u64, error: io::Error) -> Step {
    match error.kind() {
        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted => Step {
            bytes,
            result: Ok(Status::Continue),
        },
        _ => Step {
            bytes: 0,
            result: Err(error),
        },
    }
}

pub(super) fn error_reason(error: &io::Error, sent: u64) -> &'static str {
    // Returning enotsup after sending bytes would make file:sendfile/5
    // fall back and start again at the original offset.
    match error.raw_os_error() {
        Some(libc::EINVAL | libc::ENOSYS | libc::ENOTSUP) if sent == 0 => "enotsup",
        Some(libc::EINVAL | libc::ENOSYS | libc::ENOTSUP) => "eio",
        _ => super::errno(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsupported_after_a_short_write_cannot_restart_the_transfer() {
        let error = io::Error::from_raw_os_error(libc::ENOTSUP);
        assert_eq!(error_reason(&error, 0), "enotsup");
        assert_eq!(error_reason(&error, 1), "eio");
    }
}
