//! OS socket primitives shared by the preloaded socket NIF and inet driver.

use crate::io_poller::{self, Callback, Interest};
use std::io;
use std::mem::{offset_of, size_of};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};

mod inet_iodata;
#[cfg(any(target_os = "linux", target_os = "macos"))]
mod inet_sendfile;
pub(crate) mod prim_inet;
pub(crate) mod prim_net;
pub(crate) mod prim_socket;

enum Descriptor {
    Owned(OwnedFd),
    Borrowed(RawFd),
}

pub(crate) struct SocketFd {
    fd: Descriptor,
    poller: Option<&'static io_poller::Poller>,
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
            poller: None,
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
        let socket = Self { fd, poller: None };
        socket.get_int(libc::SOL_SOCKET, libc::SO_TYPE)?;
        set_nonblocking(socket.as_raw_fd())?;
        Ok(socket)
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub(super) fn duplicate_for_sendfile(&self) -> io::Result<OwnedFd> {
        let Descriptor::Owned(fd) = &self.fd else {
            // A borrowed fd can be closed or reassigned by its owner.
            return Err(io::Error::from_raw_os_error(libc::ENOTSUP));
        };
        fd.try_clone()
    }

    pub(crate) fn watch(&mut self, interest: Interest, cb: Callback) -> io::Result<()> {
        let poller = io_poller::shared()?;
        poller.watch(self.as_raw_fd(), interest, cb)?;
        self.poller = Some(poller);
        Ok(())
    }

    pub(super) fn watch_inet(
        &mut self,
        interest: Interest,
        driver: std::sync::Weak<prim_inet::Driver>,
        id: u64,
    ) -> io::Result<()> {
        let poller = io_poller::shared()?;
        poller.watch_inet(self.as_raw_fd(), interest, driver, id)?;
        self.poller = Some(poller);
        Ok(())
    }

    pub(crate) fn cancel(&self, interest: Interest) -> bool {
        self.poller
            .is_some_and(|poller| poller.cancel(self.as_raw_fd(), interest))
    }

    pub(crate) fn detach(&mut self) {
        if let Some(poller) = self.poller.take() {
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
            _ => {
                // IoSlice has the platform iovec ABI. sendmsg reads the array
                // and its byte slices synchronously and retains no pointer.
                let mut msg: libc::msghdr = unsafe { std::mem::zeroed() };
                msg.msg_iov = chunks.as_ptr().cast_mut().cast();
                msg.msg_iovlen = chunks.len() as _;
                #[cfg(any(target_os = "linux", target_os = "openbsd"))]
                let flags = libc::MSG_NOSIGNAL;
                #[cfg(target_os = "macos")]
                let flags = 0;
                cv_size(|| unsafe { libc::sendmsg(self.as_raw_fd(), &msg, flags) })
            }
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
        cv_int(unsafe {
            libc::setsockopt(
                self.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_LINGER,
                (&linger as *const libc::linger).cast(),
                size_of::<libc::linger>() as libc::socklen_t,
            )
        })
        .map(|_| ())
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
                let mut path: Vec<u8> = a.sun_path[..count].iter().map(|b| *b as u8).collect();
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
                let count = path.len() + usize::from(!abstract_name);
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

impl Address {
    pub(super) fn from_term(t: Term) -> Result<Self, Failure> {
        let invalid = || Failure::Invalid("sockaddr");
        let field = |name| nh::map_get(t, atom(name)).ok_or_else(invalid);
        let parts = |key| field(key).and_then(|v| nh::tuple_elems(v).ok_or_else(invalid));
        match nh::atom_text(field("family")?) {
            Some("inet") => {
                let ip = match nh::atom_text(field("addr")?) {
                    Some("any") => Ipv4Addr::UNSPECIFIED,
                    Some("loopback") => Ipv4Addr::LOCALHOST,
                    Some("broadcast") => Ipv4Addr::BROADCAST,
                    _ => {
                        let octets: &[Term; 4] =
                            parts("addr")?.try_into().map_err(|_| invalid())?;
                        Ipv4Addr::new(
                            int(octets[0])?,
                            int(octets[1])?,
                            int(octets[2])?,
                            int(octets[3])?,
                        )
                    }
                };
                Ok(Self::Ip(
                    SocketAddrV4::new(ip, field("port").and_then(int)?).into(),
                ))
            }
            Some("inet6") => {
                let ip = match nh::atom_text(field("addr")?) {
                    Some("any") => Ipv6Addr::UNSPECIFIED,
                    Some("loopback") => Ipv6Addr::LOCALHOST,
                    _ => {
                        let seg: &[Term; 8] = parts("addr")?.try_into().map_err(|_| invalid())?;
                        Ipv6Addr::new(
                            int(seg[0])?,
                            int(seg[1])?,
                            int(seg[2])?,
                            int(seg[3])?,
                            int(seg[4])?,
                            int(seg[5])?,
                            int(seg[6])?,
                            int(seg[7])?,
                        )
                    }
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
                            return env.exception as ErlNifTerm;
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
                        }) as ErlNifTerm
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
