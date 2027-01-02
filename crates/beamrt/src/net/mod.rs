//! OS socket primitives shared by the preloaded socket NIF and inet driver.

use crate::io_poller::{self, Callback, Interest};
use std::io;
use std::mem::{offset_of, size_of};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};

mod inet_ifreq;
mod inet_iodata;
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) mod inet_sendfile;
pub(crate) mod prim_inet;
pub(crate) mod prim_net;
pub(crate) mod prim_socket;

/// OpenBSD `<netinet/in.h>` defines `IP_RECVTTL = 31` (supported by `ip_ctloutput` for both
/// `getsockopt` and `setsockopt`), but `libc 0.2.191` does not export it on OpenBSD.
#[cfg(target_os = "openbsd")]
pub(super) const OPENBSD_IP_RECVTTL: libc::c_int = 31;

#[cfg(target_os = "linux")]
use libc::{IPV6_ADD_MEMBERSHIP as IPV6_JOIN_GROUP, IPV6_DROP_MEMBERSHIP as IPV6_LEAVE_GROUP};
#[cfg(not(target_os = "linux"))]
use libc::{IPV6_JOIN_GROUP, IPV6_LEAVE_GROUP};

enum Descriptor {
    Owned(OwnedFd),
    Borrowed(RawFd),
}

pub(crate) struct SocketFd {
    fd: Descriptor,
    poller: std::sync::OnceLock<&'static io_poller::Poller>,
}

impl SocketFd {
    pub(crate) fn open(domain: i32, kind: i32, protocol: i32) -> io::Result<Self> {
        #[cfg(any(target_os = "linux", target_os = "openbsd"))]
        let kind = kind | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC;
        Self::from_new_fd(cv_int(unsafe { libc::socket(domain, kind, protocol) })?)
    }

    fn from_new_fd(fd: RawFd) -> io::Result<Self> {
        let fd = unsafe { OwnedFd::from_raw_fd(fd) };
        #[cfg(target_os = "macos")]
        {
            cv_int(unsafe { libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) })?;
            set_nonblocking(fd.as_raw_fd())?;
        }
        Ok(Self {
            fd: Descriptor::Owned(fd),
            poller: std::sync::OnceLock::new(),
        })
    }

    /// Attach to an existing socket. A borrowed descriptor stays owned by the
    /// caller and must remain open until this socket is closed.
    pub(super) fn from_existing(raw: RawFd, duplicate: bool) -> io::Result<Self> {
        let fd = if duplicate {
            let duplicated = cv_int(unsafe { libc::fcntl(raw, libc::F_DUPFD_CLOEXEC, 0) })?;
            Descriptor::Owned(unsafe { OwnedFd::from_raw_fd(duplicated) })
        } else {
            Descriptor::Borrowed(raw)
        };
        let socket = Self {
            fd,
            poller: std::sync::OnceLock::new(),
        };
        socket.get_int(libc::SOL_SOCKET, libc::SO_TYPE)?;
        set_nonblocking(socket.as_raw_fd())?;
        Ok(socket)
    }

    /// Relinquish OS descriptor ownership without closing it (used when
    /// `prim_inet:ignorefd/2` is set on a port that opened its own fd).
    pub(super) fn relinquish(mut self) {
        use std::os::fd::IntoRawFd;
        self.detach();
        let raw = self.as_raw_fd();
        let prev = std::mem::replace(&mut self.fd, Descriptor::Borrowed(raw));
        if let Descriptor::Owned(owned) = prev {
            let _ = owned.into_raw_fd();
        }
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub(super) fn duplicate_for_sendfile(&self) -> io::Result<OwnedFd> {
        let Descriptor::Owned(fd) = &self.fd else {
            // A borrowed fd can be closed or reassigned by its owner.
            return Err(io::Error::from_raw_os_error(libc::ENOTSUP));
        };
        fd.try_clone()
    }

    pub(crate) fn watch(&self, interest: Interest, cb: Callback) -> io::Result<()> {
        let poller = io_poller::for_fd(self.as_raw_fd())?;
        poller.watch(self.as_raw_fd(), interest, cb)?;
        let _ = self.poller.set(poller);
        Ok(())
    }

    pub(super) fn watch_inet(
        &self,
        interest: Interest,
        driver: std::sync::Weak<prim_inet::Driver>,
        id: u64,
    ) -> io::Result<()> {
        let poller = io_poller::for_fd(self.as_raw_fd())?;
        poller.watch_inet(self.as_raw_fd(), interest, driver, id)?;
        let _ = self.poller.set(poller);
        Ok(())
    }

    pub(super) fn watch_inet_persistent(
        &self,
        interest: Interest,
        driver: std::sync::Weak<prim_inet::Driver>,
        id: u64,
    ) -> io::Result<()> {
        let poller = io_poller::for_fd(self.as_raw_fd())?;
        poller.watch_inet_persistent(self.as_raw_fd(), interest, driver, id)?;
        let _ = self.poller.set(poller);
        Ok(())
    }

    pub(crate) fn cancel(&self, interest: Interest) -> bool {
        self.poller
            .get()
            .copied()
            .is_some_and(|poller| poller.cancel(self.as_raw_fd(), interest))
    }

    pub(crate) fn detach(&mut self) {
        if let Some(poller) = self.poller.take() {
            poller.stop(self.as_raw_fd());
        }
    }

    pub(super) fn detach_shared(&self) {
        if let Some(poller) = self.poller.get().copied() {
            poller.stop(self.as_raw_fd());
        }
    }

    pub(crate) fn bind(&self, addr: &Address) -> io::Result<()> {
        let raw = addr.encode()?;
        cv_int(unsafe { libc::bind(self.as_raw_fd(), raw.ptr(), raw.len) }).map(|_| ())
    }

    pub(crate) fn listen(&self, backlog: i32) -> io::Result<()> {
        cv_int(unsafe { libc::listen(self.as_raw_fd(), backlog) }).map(|_| ())
    }

    pub(crate) fn accept(&self) -> io::Result<Self> {
        let call = || unsafe {
            #[cfg(any(target_os = "linux", target_os = "openbsd"))]
            return libc::accept4(
                self.as_raw_fd(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC,
            );
            #[cfg(target_os = "macos")]
            return libc::accept(self.as_raw_fd(), std::ptr::null_mut(), std::ptr::null_mut());
        };
        Self::from_new_fd(cv_size(|| call() as isize)? as RawFd)
    }

    pub(crate) fn connect(&self, addr: &Address) -> io::Result<()> {
        let raw = addr.encode()?;
        cv_int(unsafe { libc::connect(self.as_raw_fd(), raw.ptr(), raw.len) }).map(|_| ())
    }

    /// Dissolve a datagram socket's association (`connect` to `AF_UNSPEC`), as ERTS's
    /// `inet_drv` does; what the kernel answers is ignored there too (BSDs may report
    /// `EAFNOSUPPORT` after dissolving it).
    pub(crate) fn disassociate(&self) {
        let mut sa: libc::sockaddr = unsafe { std::mem::zeroed() };
        sa.sa_family = libc::AF_UNSPEC as libc::sa_family_t;
        unsafe {
            libc::connect(
                self.as_raw_fd(),
                &sa,
                std::mem::size_of::<libc::sockaddr>() as libc::socklen_t,
            )
        };
    }

    pub(crate) fn connect_result(&self) -> io::Result<()> {
        match self.get_int(libc::SOL_SOCKET, libc::SO_ERROR)? {
            0 => self.name(true).map(|_| ()),
            code => Err(io::Error::from_raw_os_error(code)),
        }
    }

    pub(crate) fn name(&self, peer: bool) -> io::Result<Address> {
        let mut a = RawAddress::new();
        let syscall = if peer {
            libc::getpeername
        } else {
            libc::getsockname
        };
        cv_int(unsafe { syscall(self.as_raw_fd(), a.mut_ptr(), &mut a.len) })?;
        a.decode()
    }

    pub(crate) fn send(&self, data: &[u8], flags: i32, to: Option<&Address>) -> io::Result<usize> {
        #[cfg(any(target_os = "linux", target_os = "openbsd"))]
        let flags = flags | libc::MSG_NOSIGNAL;
        let raw = to.map(Address::encode).transpose()?;
        cv_size(|| unsafe {
            match &raw {
                Some(addr) => libc::sendto(
                    self.as_raw_fd(),
                    data.as_ptr().cast(),
                    data.len(),
                    flags,
                    addr.ptr(),
                    addr.len,
                ),
                None => libc::send(self.as_raw_fd(), data.as_ptr().cast(), data.len(), flags),
            }
        })
    }

    pub(super) fn send_vectored(&self, chunks: &[io::IoSlice<'_>]) -> io::Result<usize> {
        match chunks {
            [] => self.send(&[], 0, None),
            [bytes] => self.send(bytes, 0, None),
            _ => self.sendmsg(chunks, 0, None),
        }
    }

    pub(super) fn sendmsg(
        &self,
        chunks: &[io::IoSlice<'_>],
        flags: i32,
        to: Option<&Address>,
    ) -> io::Result<usize> {
        #[cfg(any(target_os = "linux", target_os = "openbsd"))]
        let flags = flags | libc::MSG_NOSIGNAL;
        let raw = to.map(Address::encode).transpose()?;
        let mut msg: libc::msghdr = unsafe { std::mem::zeroed() };
        if let Some(addr) = &raw {
            msg.msg_name = addr.ptr().cast_mut().cast();
            msg.msg_namelen = addr.len as _;
        }
        if !chunks.is_empty() {
            // IoSlice has the platform iovec ABI. sendmsg reads the array
            // and its byte slices synchronously and retains no pointer.
            msg.msg_iov = chunks.as_ptr().cast_mut().cast();
            msg.msg_iovlen = chunks.len() as _;
        }
        cv_size(|| unsafe { libc::sendmsg(self.as_raw_fd(), &msg, flags) })
    }

    pub(super) fn recvmsg(
        &self,
        data: &mut [u8],
        flags: i32,
    ) -> io::Result<(usize, Option<Address>, i32)> {
        let mut raw = RawAddress::new();
        let mut iov = libc::iovec {
            iov_base: data.as_mut_ptr().cast(),
            iov_len: data.len(),
        };
        let mut msg: libc::msghdr = unsafe { std::mem::zeroed() };
        msg.msg_name = raw.mut_ptr().cast();
        msg.msg_namelen = raw.len as _;
        msg.msg_iov = &mut iov;
        msg.msg_iovlen = 1;
        let count = cv_size(|| unsafe { libc::recvmsg(self.as_raw_fd(), &mut msg, flags) })?;
        raw.len = msg.msg_namelen as libc::socklen_t;
        let addr = if raw.len > 0 {
            raw.decode().ok()
        } else {
            None
        };
        Ok((count, addr, msg.msg_flags))
    }

    pub(super) fn sendmmsg(
        &self,
        msgs: &[(Vec<io::IoSlice<'_>>, Option<Address>)],
        flags: i32,
    ) -> io::Result<Vec<usize>> {
        if msgs.is_empty() {
            return Ok(Vec::new());
        }
        #[cfg(target_os = "linux")]
        {
            let flags = flags | libc::MSG_NOSIGNAL;
            let raw_addrs: Vec<Option<RawAddress>> = msgs
                .iter()
                .map(|(_, to)| to.as_ref().map(Address::encode).transpose())
                .collect::<io::Result<_>>()?;
            let mut hdrs: Vec<libc::mmsghdr> = Vec::with_capacity(msgs.len());
            for ((chunks, _), raw) in msgs.iter().zip(raw_addrs.iter()) {
                let mut hdr: libc::mmsghdr = unsafe { std::mem::zeroed() };
                if let Some(addr) = raw {
                    hdr.msg_hdr.msg_name = addr.ptr().cast_mut().cast();
                    hdr.msg_hdr.msg_namelen = addr.len as _;
                }
                if !chunks.is_empty() {
                    hdr.msg_hdr.msg_iov = chunks.as_ptr().cast_mut().cast();
                    hdr.msg_hdr.msg_iovlen = chunks.len() as _;
                }
                hdrs.push(hdr);
            }
            let sent = loop {
                let rc = unsafe {
                    libc::sendmmsg(
                        self.as_raw_fd(),
                        hdrs.as_mut_ptr(),
                        hdrs.len() as libc::c_uint,
                        flags,
                    )
                };
                if rc >= 0 {
                    break rc as usize;
                }
                let err = io::Error::last_os_error();
                if err.kind() != io::ErrorKind::Interrupted {
                    return Err(err);
                }
            };
            Ok(hdrs[..sent].iter().map(|h| h.msg_len as usize).collect())
        }
        #[cfg(not(target_os = "linux"))]
        {
            let mut sent = Vec::with_capacity(msgs.len());
            for (chunks, to) in msgs {
                match self.sendmsg(chunks, flags, to.as_ref()) {
                    Ok(n) => sent.push(n),
                    Err(e) if would_block(&e) && !sent.is_empty() => break,
                    Err(e) => return Err(e),
                }
            }
            Ok(sent)
        }
    }

    pub(super) const MAX_RECVMMSG_VLEN: usize = 1024;

    pub(super) fn recvmmsg(
        &self,
        vlen: usize,
        buf_sz: usize,
        flags: i32,
    ) -> io::Result<Vec<RecvMsg>> {
        let vlen = vlen.min(Self::MAX_RECVMMSG_VLEN);
        if vlen == 0 {
            return Ok(Vec::new());
        }
        #[cfg(target_os = "linux")]
        {
            let mut bufs: Vec<Vec<u8>> = Vec::with_capacity(vlen);
            for _ in 0..vlen {
                let mut b = Vec::new();
                b.try_reserve_exact(buf_sz)
                    .map_err(|_| io::Error::from_raw_os_error(libc::ENOMEM))?;
                b.resize(buf_sz, 0);
                bufs.push(b);
            }
            let mut addrs: Vec<RawAddress> = (0..vlen).map(|_| RawAddress::new()).collect();
            let mut iovs: Vec<libc::iovec> = bufs
                .iter_mut()
                .map(|b| libc::iovec {
                    iov_base: b.as_mut_ptr().cast(),
                    iov_len: b.len(),
                })
                .collect();
            let mut hdrs: Vec<libc::mmsghdr> = Vec::with_capacity(vlen);
            for i in 0..vlen {
                let mut hdr: libc::mmsghdr = unsafe { std::mem::zeroed() };
                hdr.msg_hdr.msg_name = addrs[i].mut_ptr().cast();
                hdr.msg_hdr.msg_namelen = addrs[i].len as _;
                hdr.msg_hdr.msg_iov = &mut iovs[i];
                hdr.msg_hdr.msg_iovlen = 1;
                hdrs.push(hdr);
            }
            let count = loop {
                let rc = unsafe {
                    libc::recvmmsg(
                        self.as_raw_fd(),
                        hdrs.as_mut_ptr(),
                        vlen as libc::c_uint,
                        flags | libc::MSG_DONTWAIT,
                        std::ptr::null_mut(),
                    )
                };
                if rc >= 0 {
                    break rc as usize;
                }
                let err = io::Error::last_os_error();
                if err.kind() != io::ErrorKind::Interrupted {
                    return Err(err);
                }
            };
            let mut out = Vec::with_capacity(count);
            for i in 0..count {
                let mut data = std::mem::take(&mut bufs[i]);
                data.truncate(hdrs[i].msg_len as usize);
                addrs[i].len = hdrs[i].msg_hdr.msg_namelen as libc::socklen_t;
                let addr = if addrs[i].len > 0 {
                    addrs[i].decode().ok()
                } else {
                    None
                };
                out.push(RecvMsg {
                    data,
                    addr,
                    flags: hdrs[i].msg_hdr.msg_flags,
                });
            }
            Ok(out)
        }
        #[cfg(not(target_os = "linux"))]
        {
            let mut out = Vec::with_capacity(vlen);
            for _ in 0..vlen {
                let mut data = Vec::new();
                data.try_reserve_exact(buf_sz)
                    .map_err(|_| io::Error::from_raw_os_error(libc::ENOMEM))?;
                data.resize(buf_sz, 0);
                match self.recvmsg(&mut data, flags) {
                    Ok((n, addr, rflags)) => {
                        data.truncate(n);
                        out.push(RecvMsg {
                            data,
                            addr,
                            flags: rflags,
                        });
                    }
                    Err(e) if would_block(&e) && !out.is_empty() => break,
                    Err(e) => return Err(e),
                }
            }
            Ok(out)
        }
    }

    pub(super) fn recv_into_uninit<'a>(
        &self,
        buffer: &'a mut [std::mem::MaybeUninit<u8>],
    ) -> io::Result<&'a [u8]> {
        let n = cv_size(|| unsafe {
            libc::recv(self.as_raw_fd(), buffer.as_mut_ptr().cast(), buffer.len(), 0)
        })?;
        // SAFETY: recv writes the returned prefix within buffer.len(). The slice
        // borrows the original buffer, and the untouched suffix is never exposed.
        Ok(unsafe { std::slice::from_raw_parts(buffer.as_ptr().cast(), n) })
    }

    pub(crate) fn recv(&self, data: &mut [u8], flags: i32) -> io::Result<usize> {
        cv_size(|| unsafe {
            libc::recv(
                self.as_raw_fd(),
                data.as_mut_ptr().cast(),
                data.len(),
                flags,
            )
        })
    }

    pub(crate) fn recvfrom(&self, data: &mut [u8], flags: i32) -> io::Result<(usize, Address)> {
        let mut raw = RawAddress::new();
        let count = cv_size(|| unsafe {
            libc::recvfrom(
                self.as_raw_fd(),
                data.as_mut_ptr().cast(),
                data.len(),
                flags,
                raw.mut_ptr(),
                &mut raw.len,
            )
        })?;
        Ok((count, raw.decode()?))
    }

    pub(crate) fn shutdown(&self, how: i32) -> io::Result<()> {
        cv_int(unsafe { libc::shutdown(self.as_raw_fd(), how) }).map(|_| ())
    }

    pub(super) fn get_linger(&self) -> io::Result<libc::linger> {
        let mut linger = libc::linger {
            l_onoff: 0,
            l_linger: 0,
        };
        let mut len = size_of::<libc::linger>() as libc::socklen_t;
        cv_int(unsafe {
            libc::getsockopt(
                self.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_LINGER,
                (&mut linger as *mut libc::linger).cast(),
                &mut len,
            )
        })?;
        Ok(linger)
    }

    pub(super) fn set_linger(&self, enabled: bool, seconds: i32) -> io::Result<()> {
        let linger = libc::linger {
            l_onoff: i32::from(enabled),
            l_linger: seconds,
        };
        self.set_option(libc::SOL_SOCKET, libc::SO_LINGER, &linger)
    }

    fn set_option<T>(&self, level: i32, option: i32, value: &T) -> io::Result<()> {
        cv_int(unsafe {
            libc::setsockopt(
                self.as_raw_fd(),
                level,
                option,
                std::ptr::from_ref(value).cast(),
                size_of::<T>() as libc::socklen_t,
            )
        }).map(|_| ())
    }

    fn membership_v4(&self, option: i32, group: Ipv4Addr, interface: Ipv4Addr, index: u32) -> io::Result<()> {
        let addr = |ip: Ipv4Addr| libc::in_addr { s_addr: u32::from_ne_bytes(ip.octets()) };
        if index != 0 {
            // prim_inet also accepts {Group, Address, IfIndex}.
            let req = libc::ip_mreqn {
                imr_multiaddr: addr(group),
                imr_address: addr(interface),
                imr_ifindex: index.try_into().map_err(|_| io::Error::from_raw_os_error(libc::EINVAL))?,
            };
            return self.set_option(libc::IPPROTO_IP, option, &req);
        }
        let req = libc::ip_mreq {
            imr_multiaddr: addr(group),
            imr_interface: addr(interface),
        };
        self.set_option(libc::IPPROTO_IP, option, &req)
    }

    fn membership_v6(&self, option: i32, group: Ipv6Addr, index: u32) -> io::Result<()> {
        let req = libc::ipv6_mreq {
            ipv6mr_multiaddr: libc::in6_addr { s6_addr: group.octets() },
            ipv6mr_interface: index,
        };
        self.set_option(libc::IPPROTO_IPV6, option, &req)
    }

    pub(crate) fn get_int(&self, level: i32, option: i32) -> io::Result<i32> {
        let mut value = 0i32;
        let mut len = size_of::<i32>() as libc::socklen_t;
        cv_int(unsafe {
            libc::getsockopt(
                self.as_raw_fd(),
                level,
                option,
                (&mut value as *mut i32).cast(),
                &mut len,
            )
        })?;
        Ok(value)
    }

    pub(crate) fn set_int(&self, level: i32, option: i32, value: i32) -> io::Result<()> {
        // BSD takes one byte for IPv4 multicast TTL and loopback.
        #[cfg(any(target_os = "macos", target_os = "openbsd"))]
        if level == libc::IPPROTO_IP && matches!(option, libc::IP_MULTICAST_TTL | libc::IP_MULTICAST_LOOP) {
            let byte = u8::try_from(value).map_err(|_| io::Error::from_raw_os_error(libc::EINVAL))?;
            return self.set_option(level, option, &byte);
        }
        set_int(self.as_raw_fd(), level, option, value)
    }
}

impl AsRawFd for SocketFd {
    fn as_raw_fd(&self) -> RawFd {
        match &self.fd {
            Descriptor::Owned(fd) => fd.as_raw_fd(),
            Descriptor::Borrowed(fd) => *fd,
        }
    }
}

impl Drop for SocketFd {
    fn drop(&mut self) {
        self.detach();
    }
}

fn set_nonblocking(fd: RawFd) -> io::Result<()> {
    let flags = cv_int(unsafe { libc::fcntl(fd, libc::F_GETFL) })?;
    if flags & libc::O_NONBLOCK == 0 {
        cv_int(unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) })?;
    }
    #[cfg(target_os = "macos")]
    set_int(fd, libc::SOL_SOCKET, libc::SO_NOSIGPIPE, 1)?;
    Ok(())
}

fn set_int(fd: RawFd, level: i32, option: i32, value: i32) -> io::Result<()> {
    cv_int(unsafe {
        libc::setsockopt(
            fd,
            level,
            option,
            (&value as *const i32).cast(),
            size_of::<i32>() as libc::socklen_t,
        )
    })
    .map(|_| ())
}

fn hostname() -> io::Result<Vec<u8>> {
    let mut name = [0u8; 256];
    cv_int(unsafe { libc::gethostname(name.as_mut_ptr().cast(), name.len()) })?;
    let name = std::ffi::CStr::from_bytes_until_nul(&name)
        .map_err(|_| io::Error::from_raw_os_error(libc::ENAMETOOLONG))?;
    Ok(name.to_bytes().to_vec())
}

fn cv_int(result: i32) -> io::Result<i32> {
    if result >= 0 {
        Ok(result)
    } else {
        Err(io::Error::last_os_error())
    }
}

fn cv_size(mut f: impl FnMut() -> isize) -> io::Result<usize> {
    loop {
        let result = f();
        if result >= 0 {
            return Ok(result as usize);
        }
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
}

pub(super) fn would_block(e: &io::Error) -> bool {
    e.raw_os_error()
        .is_some_and(|code| matches!(code, libc::EAGAIN | libc::EINPROGRESS | libc::EALREADY))
}

pub(crate) fn errno(e: &io::Error) -> &'static str {
    match e.raw_os_error() {
        Some(libc::EACCES) => "eacces",
        Some(libc::EADDRINUSE) => "eaddrinuse",
        Some(libc::EADDRNOTAVAIL) => "eaddrnotavail",
        Some(libc::EAFNOSUPPORT) => "eafnosupport",
        Some(libc::EAGAIN) => "eagain",
        Some(libc::EALREADY) => "ealready",
        Some(libc::EBADF) => "ebadf",
        Some(libc::ECONNABORTED) => "econnaborted",
        Some(libc::ECONNREFUSED) => "econnrefused",
        Some(libc::ECONNRESET) => "econnreset",
        Some(libc::EHOSTUNREACH) => "ehostunreach",
        Some(libc::EINPROGRESS) => "einprogress",
        Some(libc::EINTR) => "eintr",
        Some(libc::EINVAL) => "einval",
        Some(libc::EISCONN) => "eisconn",
        Some(libc::EMFILE) => "emfile",
        Some(libc::EMSGSIZE) => "emsgsize",
        Some(libc::ENAMETOOLONG) => "enametoolong",
        Some(libc::ENETDOWN) => "enetdown",
        Some(libc::ENETUNREACH) => "enetunreach",
        Some(libc::ENFILE) => "enfile",
        Some(libc::ENOBUFS) => "enobufs",
        Some(libc::ENODEV) => "enodev",
        Some(libc::ENXIO) => "enxio",
        Some(libc::ENOENT) => "enoent",
        Some(libc::ENOMEM) => "enomem",
        Some(libc::ENOPROTOOPT) => "enoprotoopt",
        Some(libc::ENOTCONN) => "enotconn",
        Some(libc::ENOTSOCK) => "enotsock",
        Some(libc::EOPNOTSUPP) => "enotsup",
        Some(libc::EPERM) => "eperm",
        Some(libc::EPIPE) => "epipe",
        Some(libc::EPROTONOSUPPORT) => "eprotonosupport",
        Some(libc::EPROTOTYPE) => "eprototype",
        Some(libc::ETIMEDOUT) => "etimedout",
        _ => "eio",
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Address {
    Ip(SocketAddr),
    Local(Vec<u8>),
}

pub(super) struct RecvMsg {
    pub(super) data: Vec<u8>,
    pub(super) addr: Option<Address>,
    pub(super) flags: i32,
}

pub(super) struct RawAddress {
    storage: libc::sockaddr_storage,
    pub(super) len: libc::socklen_t,
}

impl RawAddress {
    fn new() -> Self {
        Self {
            storage: unsafe { std::mem::zeroed() },
            len: size_of::<libc::sockaddr_storage>() as libc::socklen_t,
        }
    }

    pub(super) fn ptr(&self) -> *const libc::sockaddr {
        (&self.storage as *const libc::sockaddr_storage).cast()
    }

    fn mut_ptr(&mut self) -> *mut libc::sockaddr {
        (&mut self.storage as *mut libc::sockaddr_storage).cast()
    }

    fn put<T>(&mut self, value: T, len: usize) {
        // All sockaddr layouts are aligned by sockaddr_storage.
        unsafe { self.mut_ptr().cast::<T>().write(value) };
        self.len = len as libc::socklen_t;
    }

    pub(super) fn decode(&self) -> io::Result<Address> {
        let family = unsafe { (*self.ptr()).sa_family } as i32;
        // The storage is zero-initialized before the kernel writes the address.
        match family {
            libc::AF_INET => {
                let a = unsafe { &*self.ptr().cast::<libc::sockaddr_in>() };
                Ok(Address::Ip(
                    SocketAddrV4::new(
                        Ipv4Addr::from(a.sin_addr.s_addr.to_ne_bytes()),
                        u16::from_be(a.sin_port),
                    )
                    .into(),
                ))
            }
            libc::AF_INET6 => {
                let a = unsafe { &*self.ptr().cast::<libc::sockaddr_in6>() };
                Ok(Address::Ip(
                    SocketAddrV6::new(
                        Ipv6Addr::from(a.sin6_addr.s6_addr),
                        u16::from_be(a.sin6_port),
                        u32::from_be(a.sin6_flowinfo),
                        a.sin6_scope_id,
                    )
                    .into(),
                ))
            }
            libc::AF_UNIX => {
                let a = unsafe { &*self.ptr().cast::<libc::sockaddr_un>() };
                let count = (self.len as usize)
                    .saturating_sub(offset_of!(libc::sockaddr_un, sun_path))
                    .min(a.sun_path.len());
                let mut path: Vec<u8> = a.sun_path[..count].iter().map(|b| u8::from_ne_bytes(b.to_ne_bytes())).collect();
                if path.first() != Some(&0) {
                    path.truncate(path.iter().position(|b| *b == 0).unwrap_or(path.len()));
                }
                Ok(Address::Local(path))
            }
            _ => Err(io::Error::from_raw_os_error(libc::EAFNOSUPPORT)),
        }
    }
}

impl Address {
    pub(super) fn from_ptr(addr: *const libc::sockaddr, len: libc::socklen_t) -> io::Result<Self> {
        let mut storage = RawAddress::new();
        if addr.is_null() || len > storage.len {
            return Err(io::Error::from_raw_os_error(libc::EINVAL));
        }
        // SAFETY: internal callers obtain addr and len together from libc.
        unsafe {
            std::ptr::copy_nonoverlapping(
                addr.cast::<u8>(),
                storage.mut_ptr().cast::<u8>(),
                len as usize,
            )
        };
        storage.len = len;
        storage.decode()
    }

    pub(super) fn encode(&self) -> io::Result<RawAddress> {
        let mut raw = RawAddress::new();
        match self {
            Self::Ip(SocketAddr::V4(addr)) => {
                let mut a: libc::sockaddr_in = unsafe { std::mem::zeroed() };
                a.sin_family = libc::AF_INET as libc::sa_family_t;
                a.sin_port = addr.port().to_be();
                a.sin_addr.s_addr = u32::from_ne_bytes(addr.ip().octets());
                #[cfg(any(target_os = "macos", target_os = "openbsd"))]
                {
                    a.sin_len = size_of::<libc::sockaddr_in>() as u8;
                }
                raw.put(a, size_of::<libc::sockaddr_in>());
            }
            Self::Ip(SocketAddr::V6(addr)) => {
                let mut a: libc::sockaddr_in6 = unsafe { std::mem::zeroed() };
                a.sin6_family = libc::AF_INET6 as libc::sa_family_t;
                a.sin6_port = addr.port().to_be();
                a.sin6_flowinfo = addr.flowinfo().to_be();
                a.sin6_scope_id = addr.scope_id();
                a.sin6_addr.s6_addr = addr.ip().octets();
                #[cfg(any(target_os = "macos", target_os = "openbsd"))]
                {
                    a.sin6_len = size_of::<libc::sockaddr_in6>() as u8;
                }
                raw.put(a, size_of::<libc::sockaddr_in6>());
            }
            Self::Local(path) => {
                let mut a: libc::sockaddr_un = unsafe { std::mem::zeroed() };
                let abstract_name = cfg!(target_os = "linux") && path.first() == Some(&0);
                let count = if path.is_empty() {
                    0
                } else {
                    path.len() + usize::from(!abstract_name)
                };
                if count > a.sun_path.len() || (!abstract_name && path.contains(&0)) {
                    return Err(io::Error::from_raw_os_error(libc::EINVAL));
                }
                for (b, byte) in a.sun_path.iter_mut().zip(path) {
                    *b = *byte as libc::c_char;
                }
                a.sun_family = libc::AF_UNIX as libc::sa_family_t;
                let len = offset_of!(libc::sockaddr_un, sun_path) + count;
                #[cfg(any(target_os = "macos", target_os = "openbsd"))]
                {
                    a.sun_len = len as u8;
                }
                raw.put(a, len);
            }
        }
        Ok(raw)
    }
}

use crate::heap::TermAlloc;
use crate::nif::heap::{self as nh, Term, TermHeap};

pub(super) use nh::mk_atom as atom;

pub(super) enum Failure {
    Badarg,
    Error(&'static str),
    Invalid(&'static str),
}

impl From<crate::term::Refused> for Failure {
    fn from(_: crate::term::Refused) -> Self {
        Self::Badarg
    }
}

impl From<io::Error> for Failure {
    fn from(err: io::Error) -> Self {
        Self::Error(errno(&err))
    }
}

pub(super) type NifResult = Result<Term, Failure>;

pub(super) fn ok(heap: &mut TermHeap<impl TermAlloc>, value: Term) -> Term {
    heap.tuple(&[atom("ok"), value])
}

pub(super) fn map(heap: &mut TermHeap<impl TermAlloc>, entries: &[(&str, Term)]) -> Term {
    let pairs: Vec<_> = entries.iter().map(|(k, v)| (atom(k), *v)).collect();
    heap.map(&pairs, false).unwrap_or(nh::NIL)
}

pub(super) fn int<T: TryFrom<i128>>(t: Term) -> Result<T, Failure> {
    nh::int_value(t)
        .and_then(|n| T::try_from(n).ok())
        .ok_or(Failure::Badarg)
}

pub(super) fn family_name(family: i32) -> Option<&'static str> {
    match family {
        libc::AF_INET => Some("inet"),
        libc::AF_INET6 => Some("inet6"),
        libc::AF_UNIX => Some("local"),
        libc::AF_UNSPEC => Some("unspec"),
        _ => None,
    }
}

pub(super) fn kind_name(kind: i32) -> Option<&'static str> {
    match kind {
        libc::SOCK_STREAM => Some("stream"),
        libc::SOCK_DGRAM => Some("dgram"),
        libc::SOCK_RAW => Some("raw"),
        libc::SOCK_SEQPACKET => Some("seqpacket"),
        _ => None,
    }
}

pub(super) fn atom_or_int(heap: &mut TermHeap<impl TermAlloc>, name: Option<&str>, value: i32) -> Term {
    name.map_or_else(|| heap.int(i64::from(value)), atom)
}

pub(super) fn ip_term(heap: &mut TermHeap<impl TermAlloc>, addr: std::net::IpAddr) -> Term {
    let components: Vec<_> = match addr {
        std::net::IpAddr::V4(a) => a.octets().map(|v| heap.int(i64::from(v))).into(),
        std::net::IpAddr::V6(a) => a.segments().map(|v| heap.int(i64::from(v))).into(),
    };
    heap.tuple(&components)
}

fn ipv4_tuple(t: Term) -> Result<Ipv4Addr, Failure> {
    let Some(&[a, b, c, d]) = nh::tuple_elems(t) else {
        return Err(Failure::Invalid("sockaddr"));
    };
    Ok(Ipv4Addr::new(int(a)?, int(b)?, int(c)?, int(d)?))
}

fn ipv6_tuple(t: Term) -> Result<Ipv6Addr, Failure> {
    let Some(&[a, b, c, d, e, f, g, h]) = nh::tuple_elems(t) else {
        return Err(Failure::Invalid("sockaddr"));
    };
    Ok(Ipv6Addr::new(int(a)?, int(b)?, int(c)?, int(d)?, int(e)?, int(f)?, int(g)?, int(h)?))
}

impl Address {
    pub(super) fn from_term(t: Term) -> Result<Self, Failure> {
        let invalid = || Failure::Invalid("sockaddr");
        let field = |name| nh::map_get(t, atom(name)).ok_or_else(invalid);
        match nh::atom_text(field("family")?) {
            Some("inet") => {
                let ip = match nh::atom_text(field("addr")?) {
                    Some("any") => Ipv4Addr::UNSPECIFIED,
                    Some("loopback") => Ipv4Addr::LOCALHOST,
                    Some("broadcast") => Ipv4Addr::BROADCAST,
                    _ => ipv4_tuple(field("addr")?)?,
                };
                Ok(Self::Ip(
                    SocketAddrV4::new(ip, field("port").and_then(int)?).into(),
                ))
            }
            Some("inet6") => {
                let ip = match nh::atom_text(field("addr")?) {
                    Some("any") => Ipv6Addr::UNSPECIFIED,
                    Some("loopback") => Ipv6Addr::LOCALHOST,
                    _ => ipv6_tuple(field("addr")?)?,
                };
                Ok(Self::Ip(
                    SocketAddrV6::new(
                        ip,
                        field("port").and_then(int)?,
                        field("flowinfo").and_then(int)?,
                        field("scope_id").and_then(int)?,
                    )
                    .into(),
                ))
            }
            Some("local") => {
                let path = nh::binary_bytes(field("path")?).ok_or_else(invalid)?;
                Ok(Self::Local(path.to_vec()))
            }
            _ => Err(invalid()),
        }
    }

    pub(super) fn term(&self, heap: &mut TermHeap<impl TermAlloc>) -> Term {
        match self {
            Address::Ip(SocketAddr::V4(a)) => {
                let ip = ip_term(heap, (*a.ip()).into());
                let port = heap.int(i64::from(a.port()));
                map(
                    heap,
                    &[("family", atom("inet")), ("addr", ip), ("port", port)],
                )
            }
            Address::Ip(SocketAddr::V6(a)) => {
                let ip = ip_term(heap, (*a.ip()).into());
                let port = heap.int(i64::from(a.port()));
                let flowinfo = heap.int(i64::from(a.flowinfo()));
                let scope_id = heap.int(i64::from(a.scope_id()));
                map(
                    heap,
                    &[
                        ("family", atom("inet6")),
                        ("addr", ip),
                        ("port", port),
                        ("flowinfo", flowinfo),
                        ("scope_id", scope_id),
                    ],
                )
            }
            Address::Local(path) => {
                let path = heap.binary(path);
                map(heap, &[("family", atom("local")), ("path", path)])
            }
        }
    }
}

macro_rules! builtin_nif {
    ($module:literal, $load:expr, {$(
         $name:literal / $arity:literal => $func:ident $(, $dirty:ident)?
    );+ $(;)?}) => {
        pub(super) static ENTRY: crate::nif::ffi::ErlNifEntry = {
            use crate::nif::ffi::*;
            static FUNCS: &[ErlNifFunc] = &[
                $({
                    unsafe extern "C" fn call(
                        env: *mut crate::nif::env::ErlNifEnv,
                        argc: i32,
                        argv: *const ErlNifTerm,
                    ) -> ErlNifTerm {
                        let Some(env) = env.as_mut() else { return 0 };
                        if argc != $arity || (argc != 0 && argv.is_null()) {
                            env.exception = super::atom("badarg");
                            return env.exception;
                        }
                        let argv: &[super::Term] = if argc == 0 {
                            &[]
                        } else {
                            std::slice::from_raw_parts(argv.cast(), $arity)
                        };
                        (match $func(env, argv) {
                            Ok(term) => term,
                            Err(super::Failure::Badarg) => {
                                env.exception = super::atom("badarg");
                                env.exception
                            }
                            Err(super::Failure::Error(reason)) =>
                                env.heap.tuple(&[super::atom("error"), super::atom(reason)]),
                            Err(super::Failure::Invalid(reason)) =>
                                env.heap.tuple(&[super::atom("invalid"), super::atom(reason)]),
                        })
                    }
                    ErlNifFunc {
                        name: concat!($name, "\0").as_ptr().cast(),
                        arity: $arity,
                        fptr: Some(call),
                        flags: builtin_nif!(@flags $($dirty)?),
                    }
                }),+
            ];
            ErlNifEntry {
                major: ERL_NIF_MAJOR_VERSION,
                minor: ERL_NIF_MINOR_VERSION,
                name: concat!($module, "\0").as_ptr().cast(),
                num_of_funcs: FUNCS.len() as i32,
                funcs: FUNCS.as_ptr().cast_mut(),
                load: $load,
                reload: None,
                upgrade: None,
                unload: None,
                vm_variant: c"beam.vanilla".as_ptr(),
                options: 0,
                sizeof_erl_nif_resource_type_init: size_of::<ErlNifResourceTypeInit>(),
                min_erts: c"erts-14.0".as_ptr(),
            }
        };
    };
    (@flags) => { 0 };
    (@flags io) => { crate::nif::ffi::ERL_NIF_DIRTY_JOB_IO_BOUND };
}

use builtin_nif;

pub(crate) fn builtin(module: &str) -> Option<&'static crate::nif::ffi::ErlNifEntry> {
    match module {
        "prim_socket" => Some(&prim_socket::ENTRY),
        "prim_net" => Some(&prim_net::ENTRY),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::{IpAddr, Ipv4Addr, SocketAddr};

    /// Wait until `fd` has something to read. The sockets are non-blocking, and a datagram
    /// sent on loopback is not always there at once (on Darwin it never is).
    fn wait_readable(fd: &SocketFd) {
        let mut p = libc::pollfd {
            fd: fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        assert_eq!(unsafe { libc::poll(&mut p, 1, 5_000) }, 1, "nothing to read in 5 s");
    }

    pub(super) fn multicast_target(fd: &SocketFd, v6: bool) -> SocketAddr {
        fd.set_int(libc::SOL_SOCKET, libc::SO_REUSEADDR, 1).unwrap();
        let any = if v6 { IpAddr::V6(Ipv6Addr::UNSPECIFIED) } else { IpAddr::V4(Ipv4Addr::UNSPECIFIED) };
        fd.bind(&Address::Ip(SocketAddr::new(any, 0))).unwrap();
        let Address::Ip(local) = fd.name(false).unwrap() else { unreachable!() };
        let port = local.port();
        if v6 {
            let name = if cfg!(target_os = "linux") { c"lo" } else { c"lo0" };
            let index = unsafe { libc::if_nametoindex(name.as_ptr()) };
            assert_ne!(index, 0);
            let group = Ipv6Addr::new(0xff12, 0, 0, 0, 0, 0, 0xbeac, port);
            SocketAddrV6::new(group, port, 0, index).into()
        } else {
            let [a, b] = port.to_be_bytes();
            SocketAddr::from(([239, 255, a, b], port))
        }
    }

    pub(super) fn multicast_datagram(fd: &SocketFd, target: SocketAddr) {
        let data = target.to_string();
        match fd.send(data.as_bytes(), 0, Some(&Address::Ip(target))) {
            // Linux lo usually has ::1 but no multicast route. Still exercise
            // membership, interface, loop, hops and leave on these hosts.
            Err(e) if target.is_ipv6() && e.raw_os_error() == Some(libc::ENETUNREACH) => {
                eprintln!("no IPv6 multicast route on loopback, skipping datagram");
                return;
            }
            result => assert_eq!(result.unwrap(), data.len()),
        }
        wait_readable(fd);
        let mut buf = [0; 128];
        let n = fd.recv(&mut buf, 0).unwrap();
        assert_eq!(&buf[..n], data.as_bytes());
    }

    #[test]
    fn socket_fd_sendmsg_recvmsg_and_mmsg_roundtrip() {
        let rx = SocketFd::open(libc::AF_INET, libc::SOCK_DGRAM, 0).expect("open rx");
        let tx = SocketFd::open(libc::AF_INET, libc::SOCK_DGRAM, 0).expect("open tx");
        let bind_addr = Address::Ip(SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0));
        rx.bind(&bind_addr).expect("bind rx");
        let dst = rx.name(false).expect("rx sockname");

        // 1. sendmsg + recvmsg
        let parts = [io::IoSlice::new(b"hel"), io::IoSlice::new(b"lo")];
        let written = tx.sendmsg(&parts, 0, Some(&dst)).expect("sendmsg");
        assert_eq!(written, 5);
        let mut buf = [0u8; 32];
        wait_readable(&rx);
        let (n, peer, _flags) = rx.recvmsg(&mut buf, 0).expect("recvmsg");
        assert_eq!(&buf[..n], b"hello");
        assert!(peer.is_some());

        // 2. sendmmsg + recvmmsg batch
        let batch = vec![
            (vec![io::IoSlice::new(b"one")], Some(dst.clone())),
            (
                vec![io::IoSlice::new(b"t"), io::IoSlice::new(b"wo")],
                Some(dst.clone()),
            ),
            (vec![io::IoSlice::new(b"three")], Some(dst)),
        ];
        let sent = tx.sendmmsg(&batch, 0).expect("sendmmsg");
        assert_eq!(sent, vec![3, 3, 5]);

        let mut received = Vec::new();
        for _ in 0..100 {
            if received.len() == 3 {
                break;
            }
            wait_readable(&rx);
            match rx.recvmmsg(3 - received.len(), 64, 0) {
                Ok(msgs) => received.extend(msgs),
                Err(e) if would_block(&e) => {}
                Err(e) => panic!("recvmmsg failed: {e}"),
            }
        }
        let payloads: Vec<&[u8]> = received.iter().map(|m| m.data.as_slice()).collect();
        assert_eq!(payloads, vec![&b"one"[..], &b"two"[..], &b"three"[..]]);
        assert!(received.iter().all(|m| m.addr.is_some()));
    }
}
