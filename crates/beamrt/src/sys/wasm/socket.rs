//! The `inet` driver of the bare reactor (`gen_tcp`, `gen_udp`): the native driver over sockets
//! that the host implements. The host decides what a network is: real sockets, or a simulated
//! network that delays, splits and drops (`docs/wasm-host-contract.md`, "Sockets").

use crate::io_poller::{Interest, Poller};
use crate::sys::errno::*;
use std::collections::BTreeMap;
use std::io;
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr};
use std::sync::{Mutex, MutexGuard, Weak};

#[path = "../../net/inet_iodata.rs"]
mod inet_iodata;
// Distribution and the ports over a caller's descriptor are native only.
#[allow(dead_code)]
#[path = "../../net/prim_inet.rs"]
pub(crate) mod prim_inet;

mod inet_ifreq {
    pub(super) fn getiflist(_fd: i32, _out: &mut Vec<u8>) -> Result<(), &'static str> {
        Err("enotsup")
    }

    pub(super) fn ifget(_fd: i32, _bytes: &[u8], _out: &mut Vec<u8>) -> Result<(), &'static str> {
        Err("enotsup")
    }
}

/// The names the driver takes from `libc` natively. There is no system behind them: option
/// values are kept in [`SocketFd`], so the numbers only have to differ (they are Linux's).
#[allow(non_camel_case_types)]
mod libc {
    pub(super) const AF_UNIX: i32 = 1;
    pub(super) const AF_INET: i32 = 2;
    pub(super) const AF_INET6: i32 = 10;
    pub(super) const SOCK_STREAM: i32 = 1;
    pub(super) const SOCK_DGRAM: i32 = 2;
    pub(super) const SHUT_RD: i32 = 0;
    pub(super) const SHUT_WR: i32 = 1;

    pub(super) const IPPROTO_IP: i32 = 0;
    pub(super) const IP_TOS: i32 = 1;
    pub(super) const IP_TTL: i32 = 2;
    pub(super) const IP_RECVTTL: i32 = 12;
    pub(super) const IP_RECVTOS: i32 = 13;
    pub(super) const IP_MULTICAST_TTL: i32 = 33;
    pub(super) const IP_MULTICAST_LOOP: i32 = 34;

    pub(super) const SOL_SOCKET: i32 = 1;
    pub(super) const SO_REUSEADDR: i32 = 2;
    pub(super) const SO_TYPE: i32 = 3;
    pub(super) const SO_DONTROUTE: i32 = 5;
    pub(super) const SO_BROADCAST: i32 = 6;
    pub(super) const SO_SNDBUF: i32 = 7;
    pub(super) const SO_RCVBUF: i32 = 8;
    pub(super) const SO_KEEPALIVE: i32 = 9;
    pub(super) const SO_OOBINLINE: i32 = 10;
    pub(super) const SO_PRIORITY: i32 = 12;
    pub(super) const SO_REUSEPORT: i32 = 15;
    pub(super) const SO_ACCEPTCONN: i32 = 30;

    pub(super) const IPPROTO_TCP: i32 = 6;
    pub(super) const TCP_NODELAY: i32 = 1;
    pub(super) const TCP_KEEPIDLE: i32 = 4;
    pub(super) const TCP_KEEPINTVL: i32 = 5;
    pub(super) const TCP_KEEPCNT: i32 = 6;

    pub(super) const IPPROTO_UDP: i32 = 17;

    pub(super) const IPPROTO_IPV6: i32 = 41;
    pub(super) const IPV6_V6ONLY: i32 = 26;
    pub(super) const IPV6_RECVTCLASS: i32 = 66;
    pub(super) const IPV6_TCLASS: i32 = 67;

    #[derive(Clone, Copy, Default)]
    pub(crate) struct linger {
        pub(super) l_onoff: i32,
        pub(super) l_linger: i32,
    }
}

#[link(wasm_import_module = "beamrt_host")]
extern "C" {
    #[link_name = "socket_open"]
    fn host_open(family: i32, kind: i32) -> i32;
    #[link_name = "socket_bind"]
    fn host_bind(fd: i32, addr: *const u8, addr_len: usize) -> i32;
    #[link_name = "socket_listen"]
    fn host_listen(fd: i32, backlog: i32) -> i32;
    #[link_name = "socket_accept"]
    fn host_accept(fd: i32) -> i32;
    #[link_name = "socket_connect"]
    fn host_connect(fd: i32, addr: *const u8, addr_len: usize) -> i32;
    #[link_name = "socket_connect_result"]
    fn host_connect_result(fd: i32) -> i32;
    #[link_name = "socket_name"]
    fn host_name(fd: i32, peer: i32, addr: *mut u8, addr_cap: usize) -> i32;
    #[link_name = "socket_send"]
    fn host_send(fd: i32, ptr: *const u8, len: usize, addr: *const u8, addr_len: usize) -> i32;
    #[link_name = "socket_recv"]
    fn host_recv(fd: i32, ptr: *mut u8, cap: usize, addr: *mut u8, addr_cap: usize) -> i32;
    #[link_name = "socket_shutdown"]
    fn host_shutdown(fd: i32, how: i32) -> i32;
    #[link_name = "socket_close"]
    fn host_close(fd: i32, reset: i32);
}

/// A host answer: a count or descriptor, or a negated errno.
fn cv(result: i32) -> io::Result<usize> {
    usize::try_from(result)
        .map_err(|_| io::Error::from_raw_os_error(result.checked_neg().unwrap_or(EIO)))
}

/// A count the host answered for a buffer of `cap` bytes.
fn cv_count(result: i32, cap: usize) -> io::Result<usize> {
    cv(result).and_then(|n| if n <= cap { Ok(n) } else { Err(io::Error::from_raw_os_error(EIO)) })
}

#[derive(Clone, Debug)]
pub(crate) enum Address {
    Ip(SocketAddr),
    Local(Vec<u8>),
}

/// An address as the host sees it: the family (4 or 6), the port and the IP address, both in
/// network order. All zero bytes stand for no address.
const ADDRESS_BYTES: usize = beamc_wasm_abi::SOCKET_ADDRESS_BYTES;

struct RawAddress {
    bytes: [u8; ADDRESS_BYTES],
    len: usize,
}

impl Address {
    fn encode(&self) -> io::Result<RawAddress> {
        let Self::Ip(addr) = self else {
            return Err(io::Error::from_raw_os_error(EAFNOSUPPORT));
        };
        let mut bytes = [0; ADDRESS_BYTES];
        bytes[1..3].copy_from_slice(&addr.port().to_be_bytes());
        let len = match addr {
            SocketAddr::V4(a) => {
                bytes[0] = 4;
                bytes[3..7].copy_from_slice(&a.ip().octets());
                7
            }
            SocketAddr::V6(a) => {
                bytes[0] = 6;
                bytes[3..].copy_from_slice(&a.ip().octets());
                ADDRESS_BYTES
            }
        };
        Ok(RawAddress { bytes, len })
    }

    fn decode(bytes: &[u8; ADDRESS_BYTES]) -> io::Result<Self> {
        let [family, port0, port1, ip @ ..] = bytes;
        let port = u16::from_be_bytes([*port0, *port1]);
        let ip = match family {
            4 => Ipv4Addr::new(ip[0], ip[1], ip[2], ip[3]).into(),
            6 => Ipv6Addr::from(*ip).into(),
            _ => return Err(io::Error::from_raw_os_error(EIO)),
        };
        Ok(Self::Ip(SocketAddr::new(ip, port)))
    }
}

#[derive(Default)]
struct Options {
    ints: BTreeMap<(i32, i32), i32>,
    linger: libc::linger,
}

/// A host socket. Its options live here: the host is told only what a network can observe,
/// a close with `{linger, {true, 0}}`, which resets the connection.
pub(crate) struct SocketFd {
    fd: i32,
    kind: i32,
    options: Mutex<Options>,
}

impl SocketFd {
    pub(crate) fn open(domain: i32, kind: i32, _protocol: i32) -> io::Result<Self> {
        let family = match domain {
            libc::AF_INET => 4,
            libc::AF_INET6 => 6,
            _ => return Err(io::Error::from_raw_os_error(EAFNOSUPPORT)),
        };
        let fd = cv(unsafe { host_open(family, kind) })?;
        Ok(Self::new(fd as i32, kind))
    }

    fn new(fd: i32, kind: i32) -> Self {
        Self { fd, kind, options: Mutex::default() }
    }

    fn options(&self) -> MutexGuard<'_, Options> {
        self.options.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The host's descriptors belong to the sockets the runtime opened.
    pub(super) fn from_existing(_raw: i32, _duplicate: bool) -> io::Result<Self> {
        Err(io::Error::from_raw_os_error(ENOTSUP))
    }

    /// `prim_inet:ignorefd/2`: the descriptor stays open at the host.
    pub(super) fn relinquish(mut self) {
        self.detach();
        self.options().ints.clear();
        std::mem::forget(self);
    }

    pub(super) fn as_raw_fd(&self) -> i32 {
        self.fd
    }

    pub(super) fn watch_inet(
        &self,
        interest: Interest,
        driver: Weak<prim_inet::Driver>,
        id: u64,
    ) -> io::Result<()> {
        Poller.watch_inet(self.fd, interest, driver, id);
        Ok(())
    }

    /// The driver arms again after every event (`Driver::ready`): there is no system call to save.
    pub(super) fn watch_inet_persistent(
        &self,
        interest: Interest,
        driver: Weak<prim_inet::Driver>,
        id: u64,
    ) -> io::Result<()> {
        self.watch_inet(interest, driver, id)
    }

    pub(crate) fn cancel(&self, interest: Interest) -> bool {
        Poller.cancel(self.fd, interest)
    }

    pub(crate) fn detach(&mut self) {
        self.detach_shared();
    }

    pub(super) fn detach_shared(&self) {
        Poller.stop(self.fd);
    }

    pub(crate) fn bind(&self, addr: &Address) -> io::Result<()> {
        let raw = addr.encode()?;
        cv(unsafe { host_bind(self.fd, raw.bytes.as_ptr(), raw.len) }).map(|_| ())
    }

    pub(crate) fn listen(&self, backlog: i32) -> io::Result<()> {
        cv(unsafe { host_listen(self.fd, backlog) })?;
        self.set_int(libc::SOL_SOCKET, libc::SO_ACCEPTCONN, 1)
    }

    /// The accepted socket takes the listener's options, as a system's does.
    pub(crate) fn accept(&self) -> io::Result<Self> {
        let fd = cv(unsafe { host_accept(self.fd) })?;
        let socket = Self::new(fd as i32, self.kind);
        {
            let listener = self.options();
            let mut options = socket.options();
            options.ints = listener.ints.clone();
            options.ints.remove(&(libc::SOL_SOCKET, libc::SO_ACCEPTCONN));
            options.linger = listener.linger;
        }
        Ok(socket)
    }

    pub(crate) fn connect(&self, addr: &Address) -> io::Result<()> {
        let raw = addr.encode()?;
        cv(unsafe { host_connect(self.fd, raw.bytes.as_ptr(), raw.len) }).map(|_| ())
    }

    /// Dissolves a datagram socket's association: a connect to no address.
    pub(crate) fn disassociate(&self) {
        unsafe { host_connect(self.fd, std::ptr::null(), 0) };
    }

    pub(crate) fn connect_result(&self) -> io::Result<()> {
        cv(unsafe { host_connect_result(self.fd) }).map(|_| ())
    }

    pub(crate) fn name(&self, peer: bool) -> io::Result<Address> {
        let mut raw = [0; ADDRESS_BYTES];
        cv(unsafe { host_name(self.fd, i32::from(peer), raw.as_mut_ptr(), raw.len()) })?;
        Address::decode(&raw)
    }

    pub(crate) fn send(&self, data: &[u8], _flags: i32, to: Option<&Address>) -> io::Result<usize> {
        let raw = to.map(Address::encode).transpose()?;
        let (addr, addr_len) = raw
            .as_ref()
            .map_or((std::ptr::null(), 0), |raw| (raw.bytes.as_ptr(), raw.len));
        let sent = unsafe { host_send(self.fd, data.as_ptr(), data.len(), addr, addr_len) };
        cv_count(sent, data.len())
    }

    pub(super) fn send_vectored(&self, chunks: &[io::IoSlice<'_>]) -> io::Result<usize> {
        let mut total = 0;
        for chunk in chunks {
            match self.send(chunk, 0, None) {
                Ok(sent) => {
                    total += sent;
                    if sent < chunk.len() {
                        break;
                    }
                }
                // What went out counts; the next send meets the error again.
                Err(_) if total != 0 => break,
                Err(error) => return Err(error),
            }
        }
        Ok(total)
    }

    pub(super) fn recv_into_uninit<'a>(
        &self,
        buffer: &'a mut [std::mem::MaybeUninit<u8>],
    ) -> io::Result<&'a [u8]> {
        let n = unsafe {
            host_recv(self.fd, buffer.as_mut_ptr().cast(), buffer.len(), std::ptr::null_mut(), 0)
        };
        let n = cv_count(n, buffer.len())?;
        // SAFETY: the host wrote the prefix it answered, which lies within the buffer.
        Ok(unsafe { std::slice::from_raw_parts(buffer.as_ptr().cast(), n) })
    }

    pub(crate) fn recvfrom(&self, data: &mut [u8], _flags: i32) -> io::Result<(usize, Address)> {
        let mut raw = [0; ADDRESS_BYTES];
        let n = unsafe {
            host_recv(self.fd, data.as_mut_ptr(), data.len(), raw.as_mut_ptr(), raw.len())
        };
        let n = cv_count(n, data.len())?;
        Ok((n, Address::decode(&raw)?))
    }

    pub(crate) fn shutdown(&self, how: i32) -> io::Result<()> {
        cv(unsafe { host_shutdown(self.fd, how) }).map(|_| ())
    }

    pub(super) fn get_linger(&self) -> io::Result<libc::linger> {
        Ok(self.options().linger)
    }

    pub(super) fn set_linger(&self, enabled: bool, seconds: i32) -> io::Result<()> {
        self.options().linger = libc::linger { l_onoff: i32::from(enabled), l_linger: seconds };
        Ok(())
    }

    pub(crate) fn get_int(&self, level: i32, option: i32) -> io::Result<i32> {
        if (level, option) == (libc::SOL_SOCKET, libc::SO_TYPE) {
            return Ok(self.kind);
        }
        // What was not set reads as Linux's defaults.
        let default = match (level, option) {
            (libc::SOL_SOCKET, libc::SO_SNDBUF | libc::SO_RCVBUF) => 212_992,
            (libc::IPPROTO_IP, libc::IP_TTL) => 64,
            (libc::IPPROTO_IP, libc::IP_MULTICAST_TTL | libc::IP_MULTICAST_LOOP) => 1,
            (libc::IPPROTO_TCP, libc::TCP_KEEPIDLE) => 7200,
            (libc::IPPROTO_TCP, libc::TCP_KEEPINTVL) => 75,
            (libc::IPPROTO_TCP, libc::TCP_KEEPCNT) => 9,
            _ => 0,
        };
        Ok(self.options().ints.get(&(level, option)).copied().unwrap_or(default))
    }

    pub(crate) fn set_int(&self, level: i32, option: i32, value: i32) -> io::Result<()> {
        self.options().ints.insert((level, option), value);
        Ok(())
    }
}

impl Drop for SocketFd {
    fn drop(&mut self) {
        self.detach();
        let linger = self.options().linger;
        let reset = linger.l_onoff != 0 && linger.l_linger == 0;
        unsafe { host_close(self.fd, i32::from(reset)) };
    }
}

/// `inet:gethostname/0`: the node's `HOSTNAME`, which a host that runs several sets for each.
fn hostname() -> io::Result<Vec<u8>> {
    Ok(crate::sys::env::var("HOSTNAME").unwrap_or_else(|| "localhost".into()).into_bytes())
}

fn would_block(e: &io::Error) -> bool {
    matches!(e.raw_os_error(), Some(EAGAIN | EINPROGRESS | EALREADY))
}

fn errno(e: &io::Error) -> &'static str {
    match e.raw_os_error() {
        Some(EACCES) => "eacces",
        Some(EADDRINUSE) => "eaddrinuse",
        Some(EADDRNOTAVAIL) => "eaddrnotavail",
        Some(EAFNOSUPPORT) => "eafnosupport",
        Some(EAGAIN) => "eagain",
        Some(EALREADY) => "ealready",
        Some(EBADF) => "ebadf",
        Some(ECONNABORTED) => "econnaborted",
        Some(ECONNREFUSED) => "econnrefused",
        Some(ECONNRESET) => "econnreset",
        Some(EHOSTUNREACH) => "ehostunreach",
        Some(EINPROGRESS) => "einprogress",
        Some(EINVAL) => "einval",
        Some(EISCONN) => "eisconn",
        Some(EMFILE) => "emfile",
        Some(EMSGSIZE) => "emsgsize",
        Some(ENETDOWN) => "enetdown",
        Some(ENETUNREACH) => "enetunreach",
        Some(ENFILE) => "enfile",
        Some(ENOBUFS) => "enobufs",
        Some(ENOMEM) => "enomem",
        Some(ENOTCONN) => "enotconn",
        Some(ENOTSUP) => "enotsup",
        Some(EPERM) => "eperm",
        Some(EPIPE) => "epipe",
        Some(EPROTONOSUPPORT) => "eprotonosupport",
        Some(ETIMEDOUT) => "etimedout",
        _ => "eio",
    }
}
