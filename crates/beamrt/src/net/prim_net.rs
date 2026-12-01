//! Native entries for OTP 29's preloaded prim_net module. libc resolver and
//! interface queries are dirty I/O NIFs, including NSS-backed lookups.

use super::{atom, atom_or_int, builtin_nif, cv_int, family_name, int, kind_name, map, nh, ok};
use super::{Address, Failure, NifResult, Term};
use crate::nif::env::ErlNifEnv;
use std::ffi::{CStr, CString};
use std::mem::size_of;
use std::ptr::{null, null_mut};

builtin_nif!("prim_net", None, {
    "nif_info"/0 => info;
    "nif_command"/1 => command;
    "nif_gethostname"/0 => gethostname, io;
    "nif_getaddrinfo"/3 => getaddrinfo, io;
    "nif_getnameinfo"/2 => getnameinfo, io;
    "nif_getifaddrs"/1 => getifaddrs, io;
    "nif_if_name2index"/1 => if_name2index, io;
    "nif_if_index2name"/1 => if_index2name, io;
    "nif_if_names"/0 => if_names, io;
});

fn info(env: &mut ErlNifEnv, _: &[Term]) -> NifResult {
    Ok(map(&mut env.heap, &[("debug", atom("false"))]))
}

fn command(_: &mut ErlNifEnv, _: &[Term]) -> NifResult {
    Ok(atom("ok"))
}

fn gethostname(env: &mut ErlNifEnv, _: &[Term]) -> NifResult {
    let mut name = [0u8; 256];
    cv_int(unsafe { libc::gethostname(name.as_mut_ptr().cast(), name.len()) })?;
    let name = CStr::from_bytes_until_nul(&name).map_err(|_| Failure::Error("enametoolong"))?;
    let name = env.heap.string(name.to_bytes());
    Ok(ok(&mut env.heap, name))
}

fn string(t: Term) -> Result<CString, Failure> {
    let list = nh::list_to_vec(t).ok_or(Failure::Badarg)?;
    let bytes: Vec<u8> = list.into_iter().map(int).collect::<Result<_, _>>()?;
    CString::new(bytes).map_err(|_| Failure::Badarg)
}

fn opt_string(t: Term) -> Result<Option<CString>, Failure> {
    if t == atom("undefined") {
        Ok(None)
    } else {
        string(t).map(Some)
    }
}

fn gai_error(code: i32) -> Failure {
    let reason = match code {
        libc::EAI_AGAIN => "eagain",
        libc::EAI_BADFLAGS => "ebadflags",
        libc::EAI_FAIL => "efail",
        libc::EAI_FAMILY => "efamily",
        libc::EAI_MEMORY => "emem",
        libc::EAI_NONAME => "enoname",
        libc::EAI_SERVICE => "eservice",
        libc::EAI_SOCKTYPE => "esocktype",
        libc::EAI_SYSTEM => return std::io::Error::last_os_error().into(),
        _ => "einval",
    };
    Failure::Error(reason)
}

struct AddrInfo(*mut libc::addrinfo);

impl Drop for AddrInfo {
    fn drop(&mut self) {
        unsafe { libc::freeaddrinfo(self.0) };
    }
}

fn getaddrinfo(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let host = opt_string(a[0])?;
    let service = opt_string(a[1])?;
    let mut ptr = null_mut();
    let rc = unsafe {
        libc::getaddrinfo(
            host.as_ref().map_or(null(), |s| s.as_ptr()),
            service.as_ref().map_or(null(), |s| s.as_ptr()),
            null(),
            &mut ptr,
        )
    };
    if rc != 0 {
        return Err(gai_error(rc));
    }
    let info = AddrInfo(ptr);
    let mut items = Vec::new();
    let mut entry = info.0;
    while let Some(addr) = unsafe { entry.as_ref() } {
        entry = addr.ai_next;
        let Ok(socket) = Address::from_ptr(addr.ai_addr, addr.ai_addrlen) else {
            continue;
        };
        let socket = socket.term(&mut env.heap);
        let family = atom_or_int(&mut env.heap, family_name(addr.ai_family), addr.ai_family);
        let kind = atom_or_int(&mut env.heap, kind_name(addr.ai_socktype), addr.ai_socktype);
        let proto = env.heap.int(i64::from(addr.ai_protocol));
        items.push(map(
            &mut env.heap,
            &[
                ("family", family),
                ("socktype", kind),
                ("protocol", proto),
                ("addr", socket),
            ],
        ));
    }
    let list = env.heap.list(&items);
    Ok(ok(&mut env.heap, list))
}

fn getnameinfo(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let addr = Address::from_term(a[0])?.encode()?;
    let mut flags = 0;
    if a[1] != atom("undefined") {
        for flag in nh::list_to_vec(a[1]).ok_or(Failure::Badarg)? {
            flags |= match nh::atom_text(flag) {
                Some("namereqd") => libc::NI_NAMEREQD,
                Some("dgram") => libc::NI_DGRAM,
                Some("nofqdn") => libc::NI_NOFQDN,
                Some("numerichost") => libc::NI_NUMERICHOST,
                Some("numericserv") => libc::NI_NUMERICSERV,
                _ => return Err(Failure::Badarg),
            };
        }
    }
    let mut host = [0u8; 1025];
    let mut service = [0u8; 32];
    let rc = unsafe {
        libc::getnameinfo(
            addr.ptr(),
            addr.len,
            host.as_mut_ptr().cast(),
            host.len() as libc::socklen_t,
            service.as_mut_ptr().cast(),
            service.len() as libc::socklen_t,
            flags,
        )
    };
    if rc != 0 {
        return Err(gai_error(rc));
    }
    let cbytes = |s| {
        CStr::from_bytes_until_nul(s)
            .map(CStr::to_bytes)
            .map_err(|_| Failure::Error("einval"))
    };
    let host = env.heap.string(cbytes(&host)?);
    let service = env.heap.string(cbytes(&service)?);
    let entry = map(&mut env.heap, &[("host", host), ("service", service)]);
    Ok(ok(&mut env.heap, entry))
}

struct IfAddrs(*mut libc::ifaddrs);

impl Drop for IfAddrs {
    fn drop(&mut self) {
        unsafe { libc::freeifaddrs(self.0) };
    }
}

fn if_address(env: &mut ErlNifEnv, addr: *const libc::sockaddr) -> Option<Term> {
    let family = unsafe { addr.as_ref() }?.sa_family as i32;
    let len = match family {
        libc::AF_INET => size_of::<libc::sockaddr_in>(),
        libc::AF_INET6 => size_of::<libc::sockaddr_in6>(),
        #[cfg(target_os = "linux")]
        libc::AF_PACKET => {
            let a = unsafe { &*addr.cast::<libc::sockaddr_ll>() };
            let bytes = a.sll_addr.get(..usize::from(a.sll_halen))?;
            let bytes = env.heap.binary(bytes);
            let index = env.heap.int(i64::from(a.sll_ifindex));
            let proto = env.heap.int(i64::from(u16::from_be(a.sll_protocol)));
            let hw = match a.sll_hatype {
                libc::ARPHRD_ETHER => atom("ether"),
                libc::ARPHRD_LOOPBACK => atom("loopback"),
                _ => env.heap.int(i64::from(a.sll_hatype)),
            };
            let pkttype = match a.sll_pkttype {
                libc::PACKET_HOST => atom("host"),
                libc::PACKET_BROADCAST => atom("broadcast"),
                libc::PACKET_MULTICAST => atom("multicast"),
                libc::PACKET_OTHERHOST => atom("otherhost"),
                libc::PACKET_OUTGOING => atom("outgoing"),
                _ => env.heap.int(i64::from(a.sll_pkttype)),
            };
            return Some(map(
                &mut env.heap,
                &[
                    ("family", atom("packet")),
                    ("addr", bytes),
                    ("ifindex", index),
                    ("protocol", proto),
                    ("hatype", hw),
                    ("pkttype", pkttype),
                ],
            ));
        }
        _ => return None,
    };
    Address::from_ptr(addr, len as libc::socklen_t)
        .ok()
        .map(|a| a.term(&mut env.heap))
}

fn getifaddrs(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    if nh::map_get(a[0], atom("netns")).is_some() {
        return Err(Failure::Error("enotsup"));
    }
    const FLAGS: &[(i32, &str)] = &[
        (libc::IFF_UP, "up"),
        (libc::IFF_BROADCAST, "broadcast"),
        (libc::IFF_DEBUG, "debug"),
        (libc::IFF_LOOPBACK, "loopback"),
        (libc::IFF_POINTOPOINT, "pointopoint"),
        (libc::IFF_NOTRAILERS, "notrailers"),
        (libc::IFF_RUNNING, "running"),
        (libc::IFF_NOARP, "noarp"),
        (libc::IFF_PROMISC, "promisc"),
        (libc::IFF_MULTICAST, "multicast"),
    ];
    let mut ptr = null_mut();
    cv_int(unsafe { libc::getifaddrs(&mut ptr) })?;
    let addrs = IfAddrs(ptr);
    let mut cur = addrs.0;
    let mut entries = Vec::new();
    while let Some(ifa) = unsafe { cur.as_ref() } {
        cur = ifa.ifa_next;
        if ifa.ifa_name.is_null() {
            continue;
        }
        let list: Vec<_> = FLAGS
            .iter()
            .filter(|(mask, _)| ifa.ifa_flags & *mask as u32 != 0)
            .map(|(_, name)| atom(name))
            .collect();
        let flags = env.heap.list(&list);
        let name = env
            .heap
            .string(unsafe { CStr::from_ptr(ifa.ifa_name) }.to_bytes());
        let mut fields = vec![("name", name), ("flags", flags)];
        if let Some(a) = if_address(env, ifa.ifa_addr) {
            fields.push(("addr", a));
        }
        if let Some(a) = if_address(env, ifa.ifa_netmask) {
            fields.push(("netmask", a));
        }
        #[cfg(target_os = "linux")]
        let dst = ifa.ifa_ifu;
        #[cfg(target_os = "macos")]
        let dst = ifa.ifa_dstaddr;
        if let Some(a) = if_address(env, dst) {
            if ifa.ifa_flags & libc::IFF_POINTOPOINT as u32 != 0 {
                fields.push(("dstaddr", a));
            } else if ifa.ifa_flags & libc::IFF_BROADCAST as u32 != 0 {
                fields.push(("broadaddr", a));
            }
        }
        entries.push(map(&mut env.heap, &fields));
    }
    let list = env.heap.list(&entries);
    Ok(ok(&mut env.heap, list))
}

fn if_name2index(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let name = string(a[0])?;
    let index = unsafe { libc::if_nametoindex(name.as_ptr()) };
    if index == 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    let index = env.heap.int(i64::from(index));
    Ok(ok(&mut env.heap, index))
}

fn if_index2name(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let mut name = [0; libc::IF_NAMESIZE];
    let ptr = unsafe { libc::if_indextoname(int(a[0])?, name.as_mut_ptr()) };
    if ptr.is_null() {
        return Err(std::io::Error::last_os_error().into());
    }
    let name = env.heap.string(unsafe { CStr::from_ptr(ptr) }.to_bytes());
    Ok(ok(&mut env.heap, name))
}

struct IfNames(*mut libc::if_nameindex);

impl Drop for IfNames {
    fn drop(&mut self) {
        unsafe { libc::if_freenameindex(self.0) };
    }
}

fn if_names(env: &mut ErlNifEnv, _: &[Term]) -> NifResult {
    let names = IfNames(unsafe { libc::if_nameindex() });
    if names.0.is_null() {
        return Err(std::io::Error::last_os_error().into());
    }
    let mut entry = names.0;
    let mut items = Vec::new();
    loop {
        let name = unsafe { &*entry };
        if name.if_name.is_null() {
            break;
        }
        let str = env
            .heap
            .string(unsafe { CStr::from_ptr(name.if_name) }.to_bytes());
        let index = env.heap.int(i64::from(name.if_index));
        items.push(env.heap.tuple(&[index, str]));
        entry = unsafe { entry.add(1) };
    }
    let list = env.heap.list(&items);
    Ok(ok(&mut env.heap, list))
}
