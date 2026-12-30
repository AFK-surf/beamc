//! `INET_REQ_GETIFLIST` and `INET_REQ_IFGET` (`inet:getiflist/0,1`, `inet:ifget/2,3`), as
//! `inet_ctl_getiflist` and `inet_ctl_ifget` in ERTS `inet_drv.c`: interface ioctls on the
//! port's own socket.

#[cfg(any(target_os = "linux", target_os = "android"))]
mod os {
    /// `INET_IFOPT_*` (kernel `inet_int.hrl`).
    const IFOPT_ADDR: u8 = 1;
    const IFOPT_BROADADDR: u8 = 2;
    const IFOPT_DSTADDR: u8 = 3;
    const IFOPT_MTU: u8 = 4;
    const IFOPT_NETMASK: u8 = 5;
    const IFOPT_FLAGS: u8 = 6;
    const IFOPT_HWADDR: u8 = 7;

    /// `INET_IFF_*` (kernel `inet_int.hrl`).
    const IFF_UP: i32 = 0x0001;
    const IFF_BROADCAST: i32 = 0x0002;
    const IFF_LOOPBACK: i32 = 0x0004;
    const IFF_POINTTOPOINT: i32 = 0x0008;
    const IFF_RUNNING: i32 = 0x0010;
    const IFF_MULTICAST: i32 = 0x0020;

    /// The ERTS flag set for the OS interface flags `os`. As `inet_drv.c`, a running interface is
    /// reported as soon as it is up.
    fn erts_flags(os: i32) -> i32 {
        let mut flags = 0;
        let pairs = [
            (libc::IFF_UP, IFF_UP | IFF_RUNNING),
            (libc::IFF_BROADCAST, IFF_BROADCAST),
            (libc::IFF_LOOPBACK, IFF_LOOPBACK),
            (libc::IFF_POINTOPOINT, IFF_POINTTOPOINT),
            (libc::IFF_MULTICAST, IFF_MULTICAST),
        ];
        for (os_flag, erts) in pairs {
            if os & os_flag != 0 {
                flags |= erts;
            }
        }
        flags
    }

    /// An IPv4 `sockaddr` as `[INET_AF_INET | address]` (`sockaddr_to_buf`, no port); `None` for
    /// other families.
    fn sockaddr_bytes(sa: &libc::sockaddr) -> Option<Vec<u8>> {
        match i32::from(sa.sa_family) {
            libc::AF_INET => {
                // SAFETY: an `AF_INET` `sockaddr` is a `sockaddr_in`, which fits in `sockaddr`.
                let sin = unsafe { &*(sa as *const libc::sockaddr).cast::<libc::sockaddr_in>() };
                let mut out = vec![1];
                out.extend(sin.sin_addr.s_addr.to_ne_bytes());
                Some(out)
            }
            _ => None,
        }
    }

    /// The interface name `[Len | Name]` at the start of an `IFGET` request, and the rest.
    fn split_name(bytes: &[u8]) -> Result<(&[u8], &[u8]), &'static str> {
        let (&len, rest) = bytes.split_first().ok_or("einval")?;
        let len = usize::from(len);
        if len > rest.len() || len >= libc::IFNAMSIZ {
            return Err("einval");
        }
        Ok(rest.split_at(len))
    }

    use std::os::fd::RawFd;

    fn ifreq(name: &[u8]) -> libc::ifreq {
        // SAFETY: `ifreq` is plain data; all-zero is a valid value.
        let mut req: libc::ifreq = unsafe { std::mem::zeroed() };
        for (dst, &src) in req.ifr_name.iter_mut().zip(name) {
            *dst = src as libc::c_char;
        }
        req
    }

    fn ioctl(fd: RawFd, request: libc::c_ulong, req: &mut libc::ifreq) -> bool {
        // SAFETY: every request used here reads the name from and writes its answer into `req`.
        unsafe { libc::ioctl(fd, request as _, req as *mut libc::ifreq) >= 0 }
    }

    /// The NUL-terminated names of the interfaces `SIOCGIFCONF` lists.
    pub(crate) fn getiflist(fd: RawFd, out: &mut Vec<u8>) -> Result<(), &'static str> {
        let mut capacity = 16;
        loop {
            // SAFETY: as in `ifreq`.
            let mut reqs: Vec<libc::ifreq> = (0..capacity).map(|_| unsafe { std::mem::zeroed() }).collect();
            let bytes = capacity * std::mem::size_of::<libc::ifreq>();
            let mut conf = libc::ifconf {
                ifc_len: bytes as libc::c_int,
                ifc_ifcu: libc::__c_anonymous_ifc_ifcu {
                    ifcu_req: reqs.as_mut_ptr(),
                },
            };
            // SAFETY: `conf` describes the `bytes` writable bytes of `reqs`.
            if unsafe { libc::ioctl(fd, libc::SIOCGIFCONF as _, &mut conf as *mut libc::ifconf) } < 0 {
                return Err(crate::net::errno(&std::io::Error::last_os_error()));
            }
            let used = conf.ifc_len.max(0) as usize;
            // A full buffer may have been truncated: retry with a larger one, as `get_ifconf`.
            if used + std::mem::size_of::<libc::ifreq>() > bytes && capacity < 4096 {
                capacity *= 2;
                continue;
            }
            for req in &reqs[..used / std::mem::size_of::<libc::ifreq>()] {
                out.extend(req.ifr_name.iter().map(|&c| u8::from_ne_bytes(c.to_ne_bytes())).take_while(|&c| c != 0));
                out.push(0);
            }
            return Ok(());
        }
    }

    /// The requested options of one interface; an option the kernel does not answer is left
    /// out, as in ERTS.
    pub(crate) fn ifget(fd: RawFd, bytes: &[u8], out: &mut Vec<u8>) -> Result<(), &'static str> {
        let (name, opts) = split_name(bytes)?;
        for &opt in opts {
            let mut req = ifreq(name);
            let address = |out: &mut Vec<u8>, request, req: &mut libc::ifreq| {
                if ioctl(fd, request, req) {
                    // SAFETY: these requests answer in the `sockaddr` member.
                    if let Some(bytes) = sockaddr_bytes(unsafe { &req.ifr_ifru.ifru_addr }) {
                        out.push(opt);
                        out.extend(bytes);
                    }
                }
            };
            match opt {
                IFOPT_ADDR => address(out, libc::SIOCGIFADDR, &mut req),
                IFOPT_BROADADDR => address(out, libc::SIOCGIFBRDADDR, &mut req),
                IFOPT_DSTADDR => address(out, libc::SIOCGIFDSTADDR, &mut req),
                IFOPT_NETMASK => address(out, libc::SIOCGIFNETMASK, &mut req),
                IFOPT_MTU => {
                    if ioctl(fd, libc::SIOCGIFMTU, &mut req) {
                        out.push(opt);
                        // SAFETY: `SIOCGIFMTU` answers in `ifru_mtu`.
                        out.extend(unsafe { req.ifr_ifru.ifru_mtu }.to_be_bytes());
                    }
                }
                IFOPT_FLAGS => {
                    if ioctl(fd, libc::SIOCGIFFLAGS, &mut req) {
                        out.push(opt);
                        // SAFETY: `SIOCGIFFLAGS` answers in `ifru_flags`.
                        let os = i32::from(unsafe { req.ifr_ifru.ifru_flags });
                        out.extend(erts_flags(os).to_be_bytes());
                    }
                }
                IFOPT_HWADDR => {
                    if ioctl(fd, libc::SIOCGIFHWADDR, &mut req) {
                        const IFHWADDRLEN: u16 = 6;
                        out.push(opt);
                        out.extend(IFHWADDRLEN.to_be_bytes());
                        // SAFETY: `SIOCGIFHWADDR` answers in `ifru_hwaddr`.
                        let data = unsafe { req.ifr_ifru.ifru_hwaddr.sa_data };
                        out.extend(data[..usize::from(IFHWADDRLEN)].iter().map(|&c| u8::from_ne_bytes(c.to_ne_bytes())));
                    }
                }
                _ => return Err("einval"),
            }
        }
        Ok(())
    }
}

#[cfg(not(any(target_os = "linux", target_os = "android")))]
mod os {
    use std::os::fd::RawFd;

    // TODO: the BSD `SIOCGIFCONF` layout (variable-length `sockaddr`s); until then the requests
    // fail as before.
    pub(crate) fn getiflist(_fd: RawFd, _out: &mut Vec<u8>) -> Result<(), &'static str> {
        Err("enotsup")
    }

    pub(crate) fn ifget(_fd: RawFd, _bytes: &[u8], _out: &mut Vec<u8>) -> Result<(), &'static str> {
        Err("enotsup")
    }
}

pub(crate) use os::{getiflist, ifget};

#[cfg(all(test, any(target_os = "linux", target_os = "android")))]
mod tests {
    use super::{getiflist, ifget};
    use std::os::fd::AsRawFd;

    #[test]
    fn loopback_is_listed_and_answers_ifget() {
        let socket = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
        let fd = socket.as_raw_fd();
        let mut names = Vec::new();
        getiflist(fd, &mut names).unwrap();
        assert!(names.split(|&b| b == 0).any(|name| name == b"lo"), "{names:?}");

        // [Len | "lo"], then addr, mtu, flags.
        let mut reply = Vec::new();
        ifget(fd, &[2, b'l', b'o', 1, 4, 6], &mut reply).unwrap();
        assert_eq!(&reply[..6], &[1, 1, 127, 0, 0, 1], "{reply:?}");
        assert_eq!(reply[6], 4);
        let mtu = i32::from_be_bytes(reply[7..11].try_into().unwrap());
        assert!(mtu > 0, "{mtu}");
        assert_eq!(reply[11], 6);
        let flags = i32::from_be_bytes(reply[12..16].try_into().unwrap());
        // up, loopback, running.
        assert_eq!(flags & 0x15, 0x15, "{flags:#x}");
        assert_eq!(reply.len(), 16);

        // An interface that does not exist answers no options, as ERTS.
        let mut reply = Vec::new();
        ifget(fd, &[4, b'n', b'o', b'n', b'e', 4], &mut reply).unwrap();
        assert!(reply.is_empty());
        assert_eq!(ifget(fd, &[2, b'l', b'o', 99], &mut Vec::new()), Err("einval"));
        assert_eq!(ifget(fd, &[200, b'l'], &mut Vec::new()), Err("einval"));
    }
}
