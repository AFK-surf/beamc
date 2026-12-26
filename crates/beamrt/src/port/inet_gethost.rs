//! OTP's `inet_gethost` port program, inside the runtime.
//!
//! The `native` name resolver of the kernel application (`inet_gethost_native`) talks to
//! a helper program beside the emulator, `$BINDIR/inet_gethost`, over a `{packet, 4}`
//! port, and halts the node when it cannot start it. An executable that carries its own
//! release tree has no program there, so the port opened on the tree's
//! `bin/inet_gethost` is served here: the same requests, answered by the C library's
//! resolver on threads of their own, never on a scheduler.
//!
//! The protocol (OTP 29 `erts/etc/common/inet_gethost.c`, `inet_gethost_native.erl`),
//! all integers big-endian, one request or reply per packet:
//!
//! ```text
//! request   Serial:32 OP_GETHOSTBYNAME:8 Proto:8 Name... 0
//!           Serial:32 OP_GETHOSTBYADDR:8 Proto:8 Address (4 or 16 bytes)
//!           Serial:32 OP_CANCEL_REQUEST:8                  no reply
//!           -1:32     OP_CONTROL:8 Ctl:8 Data...           no reply
//! reply     Serial:32 UNIT_ERROR:8 Reason... 0
//!           Serial:32 Unit:8 (4 or 16) Naddr:32 Naddr*Unit bytes Nnames:32 Nnames*(Name 0)
//! ```
//!
//! The first name of a reply is the host's name, the others its aliases. The lookups are
//! the C program's: IPv4 asks `gethostbyname`/`gethostbyaddr` (the host's name, its aliases
//! and every address, errors from `h_errno`), IPv6 asks `getaddrinfo`/`getnameinfo` (the
//! canonical name, no aliases). The C program runs each lookup in a worker process; here
//! the workers are threads, so the IPv4 lookups use each platform's thread-safe form of the
//! same resolver call ([`host_by_name`], [`host_by_address`]).

use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::sync::atomic::{AtomicBool, AtomicIsize, Ordering};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex};

/// The program's file name in a release's `bin` directory.
pub(super) const PROGRAM: &str = "bin/inet_gethost";

const OP_GETHOSTBYNAME: u8 = 1;
const OP_GETHOSTBYADDR: u8 = 2;
const OP_CANCEL_REQUEST: u8 = 3;
const OP_CONTROL: u8 = 4;

const PROTO_IPV4: u8 = 1;
const PROTO_IPV6: u8 = 2;

const UNIT_ERROR: u8 = 0;
const UNIT_IPV4: u8 = 4;
const UNIT_IPV6: u8 = 16;

// The reasons `inet_gethost.c` gives (`errcode_to_string`).
const NOT_SUPPORTED: &str = "enotsup";
const NOT_FOUND: &str = "notfound";
const TRY_AGAIN: &str = "try_again";
const NO_RECOVERY: &str = "no_recovery";
const NO_DATA: &str = "no_data";
const INTERNAL: &str = "netdb_internal";

// `h_errno` codes, the same on every supported C library (`<netdb.h>`).
const H_HOST_NOT_FOUND: libc::c_int = 1;
const H_TRY_AGAIN: libc::c_int = 2;
const H_NO_RECOVERY: libc::c_int = 3;
const H_NO_DATA: libc::c_int = 4;

/// The workers the C program is started with when the kernel application sets no pool
/// size, and the most that are started here.
const DEFAULT_WORKERS: usize = 4;
const MAX_WORKERS: usize = 16;

/// What a lookup asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Lookup {
    /// The addresses of a host name in one address family (`UNIT_IPV4` or `UNIT_IPV6`).
    Name { unit: u8, name: Vec<u8> },
    /// The name of an address (4 or 16 bytes).
    Address(Vec<u8>),
    /// A protocol or operation the program does not know.
    Unsupported,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Request {
    Lookup { serial: u32, lookup: Lookup },
    Cancel { serial: u32 },
    /// A control request (the debug level) or a packet too short to answer.
    Ignored,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Answer {
    Error(&'static str),
    Host {
        unit: u8,
        addresses: Vec<Vec<u8>>,
        names: Vec<Vec<u8>>,
    },
}

fn parse(packet: &[u8]) -> Request {
    let Some((serial, rest)) = packet.split_first_chunk::<4>() else {
        return Request::Ignored;
    };
    let serial = u32::from_be_bytes(*serial);
    let lookup = match rest {
        [OP_CANCEL_REQUEST, ..] => return Request::Cancel { serial },
        [OP_CONTROL, ..] | [] => return Request::Ignored,
        [OP_GETHOSTBYNAME, proto, name @ ..] => {
            // The name ends at its terminating zero.
            let name = name.split(|&byte| byte == 0).next().unwrap_or(name);
            match *proto {
                PROTO_IPV4 => Lookup::Name { unit: UNIT_IPV4, name: name.to_vec() },
                PROTO_IPV6 => Lookup::Name { unit: UNIT_IPV6, name: name.to_vec() },
                _ => Lookup::Unsupported,
            }
        }
        [OP_GETHOSTBYADDR, PROTO_IPV4, address @ ..] if address.len() >= 4 => {
            Lookup::Address(address[..4].to_vec())
        }
        [OP_GETHOSTBYADDR, PROTO_IPV6, address @ ..] if address.len() >= 16 => {
            Lookup::Address(address[..16].to_vec())
        }
        _ => Lookup::Unsupported,
    };
    Request::Lookup { serial, lookup }
}

fn encode(serial: u32, answer: &Answer) -> Vec<u8> {
    let mut reply = serial.to_be_bytes().to_vec();
    match answer {
        Answer::Error(reason) => {
            reply.push(UNIT_ERROR);
            reply.extend_from_slice(reason.as_bytes());
            reply.push(0);
        }
        Answer::Host { unit, addresses, names } => {
            reply.push(*unit);
            reply.extend_from_slice(&(addresses.len() as u32).to_be_bytes());
            for address in addresses {
                reply.extend_from_slice(address);
            }
            reply.extend_from_slice(&(names.len() as u32).to_be_bytes());
            for name in names {
                reply.extend_from_slice(name);
                reply.push(0);
            }
        }
    }
    reply
}

/// `map_netdb_error_ai` of the C program.
fn resolver_error(code: libc::c_int) -> &'static str {
    match code {
        libc::EAI_AGAIN => TRY_AGAIN,
        libc::EAI_FAIL | libc::EAI_NONAME => NOT_FOUND,
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        libc::EAI_NODATA => NOT_FOUND,
        _ => INTERNAL,
    }
}

/// `map_netdb_error` of the C program: an `h_errno` code.
fn netdb_error(code: libc::c_int) -> &'static str {
    match code {
        H_HOST_NOT_FOUND => NOT_FOUND,
        H_TRY_AGAIN => TRY_AGAIN,
        H_NO_RECOVERY => NO_RECOVERY,
        H_NO_DATA => NO_DATA,
        _ => INTERNAL,
    }
}

/// `build_reply` of the C program: the host's name then its aliases, every address.
///
/// # Safety
/// `he` is a host entry the resolver returned, not yet freed or overwritten.
unsafe fn host_answer(he: &libc::hostent) -> Answer {
    let unit = he.h_length as u8;
    let mut addresses = Vec::new();
    let mut names = Vec::new();
    // SAFETY: the resolver's entry: null-ended lists of `h_length`-byte addresses and of
    // C strings, and a C string name. The lists' pointer slots are read unaligned: macOS's
    // `getipnodebyname` packs them at any byte offset.
    unsafe {
        let mut at = he.h_addr_list;
        while !at.is_null() {
            let address = at.read_unaligned();
            if address.is_null() {
                break;
            }
            addresses.push(std::slice::from_raw_parts(address.cast::<u8>(), unit.into()).to_vec());
            at = at.add(1);
        }
        if !he.h_name.is_null() {
            names.push(CStr::from_ptr(he.h_name).to_bytes().to_vec());
        }
        let mut at = he.h_aliases;
        while !at.is_null() {
            let alias = at.read_unaligned();
            if alias.is_null() {
                break;
            }
            names.push(CStr::from_ptr(alias).to_bytes().to_vec());
            at = at.add(1);
        }
    }
    Answer::Host { unit, addresses, names }
}

/// glibc and musl: `gethostbyname_r` / `gethostbyaddr_r`, into a buffer of our own that
/// grows while the call answers `ERANGE`.
#[cfg(target_os = "linux")]
mod reentrant {
    use super::{host_answer, netdb_error, Answer};
    extern "C" {
        fn gethostbyname_r(
            name: *const libc::c_char,
            ret: *mut libc::hostent,
            buf: *mut libc::c_char,
            buflen: libc::size_t,
            result: *mut *mut libc::hostent,
            h_errnop: *mut libc::c_int,
        ) -> libc::c_int;
        fn gethostbyaddr_r(
            addr: *const libc::c_void,
            len: libc::socklen_t,
            kind: libc::c_int,
            ret: *mut libc::hostent,
            buf: *mut libc::c_char,
            buflen: libc::size_t,
            result: *mut *mut libc::hostent,
            h_errnop: *mut libc::c_int,
        ) -> libc::c_int;
    }

    /// Runs `call(entry, buffer, length, result, h_errno)` until the buffer is large enough.
    fn with_buffer(
        call: impl Fn(
            *mut libc::hostent,
            *mut libc::c_char,
            usize,
            *mut *mut libc::hostent,
            *mut libc::c_int,
        ) -> libc::c_int,
    ) -> Answer {
        let mut buf = vec![0u8; 1024];
        loop {
            // SAFETY: an all-zero `hostent` is valid storage for the call to fill.
            let mut entry: libc::hostent = unsafe { std::mem::zeroed() };
            let mut result = std::ptr::null_mut();
            let mut herr = 0;
            let code = call(&mut entry, buf.as_mut_ptr().cast(), buf.len(), &mut result, &mut herr);
            if code == libc::ERANGE && buf.len() < 1 << 24 {
                buf.resize(buf.len() * 2, 0);
                continue;
            }
            // SAFETY: on success `result` is `&entry`, whose pointers point into `buf`.
            return match unsafe { result.as_ref() } {
                Some(he) => unsafe { host_answer(he) },
                None => Answer::Error(netdb_error(herr)),
            };
        }
    }

    pub(super) fn by_name(name: &std::ffi::CStr) -> Answer {
        // SAFETY: `name` is a C string; the other arguments are as `with_buffer` gives them.
        with_buffer(|e, b, n, r, h| unsafe { gethostbyname_r(name.as_ptr(), e, b, n, r, h) })
    }

    pub(super) fn by_address(address: &[u8], family: libc::c_int) -> Answer {
        // SAFETY: `address` has the length given.
        with_buffer(|e, b, n, r, h| unsafe {
            gethostbyaddr_r(address.as_ptr().cast(), address.len() as _, family, e, b, n, r, h)
        })
    }
}

/// macOS: `getipnodebyname` / `getipnodebyaddr` (the same resolver as `gethostbyname`, an
/// entry of the caller's own, freed with `freehostent`, the error in an argument).
#[cfg(target_os = "macos")]
mod reentrant {
    use super::{host_answer, netdb_error, Answer};
    extern "C" {
        fn getipnodebyname(
            name: *const libc::c_char,
            af: libc::c_int,
            flags: libc::c_int,
            error: *mut libc::c_int,
        ) -> *mut libc::hostent;
        fn getipnodebyaddr(
            src: *const libc::c_void,
            len: libc::size_t,
            af: libc::c_int,
            error: *mut libc::c_int,
        ) -> *mut libc::hostent;
        fn freehostent(he: *mut libc::hostent);
    }

    fn answer(he: *mut libc::hostent, error: libc::c_int) -> Answer {
        // SAFETY: a non-null entry is ours until `freehostent`, called once here.
        match unsafe { he.as_ref() } {
            Some(entry) => {
                let answer = unsafe { host_answer(entry) };
                unsafe { freehostent(he) };
                answer
            }
            None => Answer::Error(netdb_error(error)),
        }
    }

    pub(super) fn by_name(name: &std::ffi::CStr) -> Answer {
        let mut error = 0;
        // SAFETY: `name` is a C string.
        answer(unsafe { getipnodebyname(name.as_ptr(), libc::AF_INET, 0, &mut error) }, error)
    }

    pub(super) fn by_address(address: &[u8], family: libc::c_int) -> Answer {
        let mut error = 0;
        // SAFETY: `address` has the length given.
        answer(
            unsafe { getipnodebyaddr(address.as_ptr().cast(), address.len(), family, &mut error) },
            error,
        )
    }
}

/// OpenBSD has no reentrant form: `gethostbyname` / `gethostbyaddr` fill static storage and
/// `h_errno`, so every call here holds one lock from the call until its entry is copied.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
mod reentrant {
    use super::{host_answer, netdb_error, Answer};
    use std::sync::Mutex;
    extern "C" {
        fn gethostbyname(name: *const libc::c_char) -> *mut libc::hostent;
        fn gethostbyaddr(
            addr: *const libc::c_void,
            len: libc::socklen_t,
            kind: libc::c_int,
        ) -> *mut libc::hostent;
        static h_errno: libc::c_int;
    }
    static RESOLVER: Mutex<()> = Mutex::new(());

    fn answer(he: *mut libc::hostent) -> Answer {
        // SAFETY: the static entry stays as it is while `RESOLVER` is held.
        match unsafe { he.as_ref() } {
            Some(entry) => unsafe { host_answer(entry) },
            None => Answer::Error(netdb_error(unsafe { h_errno })),
        }
    }

    pub(super) fn by_name(name: &std::ffi::CStr) -> Answer {
        let _held = RESOLVER.lock().unwrap_or_else(|e| e.into_inner());
        // SAFETY: `name` is a C string.
        answer(unsafe { gethostbyname(name.as_ptr()) })
    }

    pub(super) fn by_address(address: &[u8], family: libc::c_int) -> Answer {
        let _held = RESOLVER.lock().unwrap_or_else(|e| e.into_inner());
        // SAFETY: `address` has the length given.
        answer(unsafe { gethostbyaddr(address.as_ptr().cast(), address.len() as _, family) })
    }
}

/// `gethostbyname(name)` of the C program's IPv4 lookup.
fn host_by_name(name: &[u8]) -> Answer {
    match CString::new(name) {
        Ok(name) => reentrant::by_name(&name),
        Err(_) => Answer::Error(NOT_FOUND),
    }
}

/// `gethostbyaddr(address, 4, AF_INET)` of the C program's IPv4 lookup.
fn host_by_address(address: &[u8]) -> Answer {
    reentrant::by_address(address, libc::AF_INET)
}

struct AddrInfo(*mut libc::addrinfo);

impl Drop for AddrInfo {
    fn drop(&mut self) {
        // SAFETY: the list `getaddrinfo` returned, freed once.
        unsafe { libc::freeaddrinfo(self.0) };
    }
}

/// `getaddrinfo` for IPv6, as the C program asks it: every IPv6 address, and the
/// canonical name.
fn lookup_name6(name: &[u8]) -> Answer {
    let family = libc::AF_INET6;
    let Ok(name) = CString::new(name) else {
        return Answer::Error(NOT_FOUND);
    };
    // SAFETY: an all-zero `addrinfo` is the hints structure with nothing asked for.
    let mut hints: libc::addrinfo = unsafe { std::mem::zeroed() };
    hints.ai_flags = libc::AI_CANONNAME;
    hints.ai_socktype = libc::SOCK_STREAM;
    hints.ai_family = family;
    let mut list = std::ptr::null_mut();
    // SAFETY: `name` is a C string, `hints` and `list` live across the call.
    let code = unsafe { libc::getaddrinfo(name.as_ptr(), std::ptr::null(), &hints, &mut list) };
    if code != 0 {
        return Answer::Error(resolver_error(code));
    }
    let list = AddrInfo(list);
    let mut addresses = Vec::new();
    let mut names = Vec::new();
    let mut next = list.0;
    // SAFETY: `getaddrinfo` returned a list of valid entries ending in null; an entry's
    // address is a `sockaddr` of the family it names.
    while let Some(entry) = unsafe { next.as_ref() } {
        next = entry.ai_next;
        if let Some(address) = unsafe { entry.ai_addr.as_ref() } {
            if libc::c_int::from(address.sa_family) == family {
                let v6 = unsafe { &*entry.ai_addr.cast::<libc::sockaddr_in6>() };
                addresses.push(v6.sin6_addr.s6_addr.to_vec());
            }
        }
        if entry.ai_family == family && !entry.ai_canonname.is_null() {
            names.push(unsafe { CStr::from_ptr(entry.ai_canonname) }.to_bytes().to_vec());
        }
    }
    // Not every C library gives a canonical name (macOS has none for a numeric name). The
    // C program then sends no name (`build_reply_ai`), and so does this.
    Answer::Host { unit: UNIT_IPV6, addresses, names }
}

/// `getnameinfo` with `NI_NAMEREQD` for an IPv6 address: its name, or an error when it has
/// none.
fn lookup_address6(address: &[u8]) -> Answer {
    // The largest host name `getnameinfo` gives (`NI_MAXHOST`).
    let mut host = [0u8; 1025];
    let Ok(octets) = <[u8; 16]>::try_from(address) else {
        return Answer::Error(NOT_SUPPORTED);
    };
    // SAFETY: an all-zero `sockaddr_in6` is valid, and filled in below.
    let mut v6: libc::sockaddr_in6 = unsafe { std::mem::zeroed() };
    v6.sin6_family = libc::AF_INET6 as libc::sa_family_t;
    v6.sin6_addr.s6_addr = octets;
    #[cfg(any(target_os = "macos", target_os = "openbsd"))]
    {
        v6.sin6_len = size_of::<libc::sockaddr_in6>() as u8;
    }
    let code = name_of(&v6, &mut host);
    if code != 0 {
        return Answer::Error(resolver_error(code));
    }
    let Ok(name) = CStr::from_bytes_until_nul(&host) else {
        return Answer::Error(INTERNAL);
    };
    Answer::Host {
        unit: address.len() as u8,
        addresses: vec![address.to_vec()],
        names: vec![name.to_bytes().to_vec()],
    }
}

/// `getnameinfo(address, .., NI_NAMEREQD)` into `host`. `T` is a socket address structure.
fn name_of<T>(address: &T, host: &mut [u8]) -> libc::c_int {
    // SAFETY: `address` is a whole socket address of `size_of::<T>()` bytes, and `host`
    // has the length given.
    unsafe {
        libc::getnameinfo(
            std::ptr::from_ref(address).cast(),
            size_of::<T>() as libc::socklen_t,
            host.as_mut_ptr().cast(),
            host.len() as _,
            std::ptr::null_mut(),
            0,
            libc::NI_NAMEREQD,
        )
    }
}

/// Asks the C library's resolver. Blocks for as long as the resolver does.
pub(super) fn resolve(lookup: &Lookup) -> Answer {
    match lookup {
        Lookup::Name { unit: UNIT_IPV4, name } => host_by_name(name),
        Lookup::Name { name, .. } => lookup_name6(name),
        Lookup::Address(address) if address.len() == 4 => host_by_address(address),
        Lookup::Address(address) => lookup_address6(address),
        Lookup::Unsupported => Answer::Error(NOT_SUPPORTED),
    }
}

/// How many workers the program's arguments ask for (`inet_gethost [-d..] <pool size>`).
pub(super) fn workers(args: &[String]) -> usize {
    args.iter()
        .find_map(|arg| arg.parse::<usize>().ok())
        .filter(|&workers| workers > 0)
        .map_or(DEFAULT_WORKERS, |workers| workers.min(MAX_WORKERS))
}

type Resolve = dyn Fn(&Lookup) -> Answer + Send + Sync;
type Reply = dyn Fn(Vec<u8>) + Send + Sync;
/// Starts a thread running [`work`].
type Spawn = dyn Fn(Arc<Shared>) -> std::io::Result<()> + Send;

fn spawn_worker(shared: Arc<Shared>) -> std::io::Result<()> {
    crate::sys::thread::Builder::new()
        .name("beamrt-inet-gethost".into())
        .spawn(move || work(&shared))
        .map(drop)
}

struct Shared {
    jobs: Mutex<Receiver<(u32, Lookup)>>,
    /// The requests not answered yet, and whether each was cancelled meanwhile.
    pending: Mutex<HashMap<u32, bool>>,
    /// The port is closed: nothing is replied any more.
    closed: AtomicBool,
    /// Workers ready for a request, less the requests not taken yet: below zero, requests
    /// wait for a worker. A request takes its place when it is queued, not when a worker
    /// gets to it, so a worker about to take one is not counted as free for the next.
    spare: AtomicIsize,
    resolve: Box<Resolve>,
    reply: Box<Reply>,
}

/// The state of one port: requests go to worker threads, which are started as requests
/// find none to spare, up to the pool size, and end when the port is closed (a worker in the
/// middle of a lookup ends after it, without replying).
pub(super) struct Resolver {
    jobs: Sender<(u32, Lookup)>,
    shared: Arc<Shared>,
    workers: usize,
    started: usize,
    spawn: Box<Spawn>,
}

impl Resolver {
    /// `reply` is given each reply packet (without its length header), from a worker
    /// thread: never from within [`Resolver::command`], whose caller may hold what
    /// `reply` needs.
    pub(super) fn new(workers: usize, reply: Box<Reply>) -> Self {
        Self::with(workers, Box::new(resolve), reply, Box::new(spawn_worker))
    }

    fn with(
        workers: usize,
        resolve: Box<Resolve>,
        reply: Box<Reply>,
        spawn: Box<Spawn>,
    ) -> Self {
        let (jobs, queue) = channel();
        Self {
            jobs,
            shared: Arc::new(Shared {
                jobs: Mutex::new(queue),
                pending: Mutex::new(HashMap::new()),
                closed: AtomicBool::new(false),
                spare: AtomicIsize::new(0),
                resolve,
                reply,
            }),
            workers: workers.max(1),
            started: 0,
            spawn,
        }
    }

    /// One packet from the port's owner. Never blocks on a lookup and never calls `reply`:
    /// a reply there is to give at once is returned, for the caller to deliver.
    #[must_use]
    pub(super) fn command(&mut self, packet: &[u8]) -> Option<Vec<u8>> {
        match parse(packet) {
            Request::Ignored => {}
            Request::Cancel { serial } => {
                let mut pending = self.shared.pending.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(cancelled) = pending.get_mut(&serial) {
                    *cancelled = true;
                }
            }
            Request::Lookup { serial, lookup } => {
                self.shared
                    .pending
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(serial, false);
                let spare = self.shared.spare.fetch_sub(1, Ordering::AcqRel);
                if spare <= 0 && self.started < self.workers {
                    // Without a thread to spare the request waits for a worker; without
                    // any worker it is answered now, as the resolver being unavailable.
                    if (self.spawn)(self.shared.clone()).is_ok() {
                        self.started += 1;
                    } else if self.started == 0 {
                        self.shared.spare.fetch_add(1, Ordering::AcqRel);
                        self.shared
                            .pending
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .remove(&serial);
                        return Some(encode(serial, &Answer::Error(TRY_AGAIN)));
                    }
                }
                // The queue's other end lives as long as `self.shared`.
                let _ = self.jobs.send((serial, lookup));
            }
        }
        None
    }
}

impl Resolver {
    /// Whether a request will be answered: one that was cancelled is not.
    pub(super) fn pending(&self) -> bool {
        let pending = self.shared.pending.lock().unwrap_or_else(|e| e.into_inner());
        pending.values().any(|cancelled| !cancelled)
    }
}

impl Drop for Resolver {
    fn drop(&mut self) {
        // Dropping `jobs` after this wakes the idle workers, which then end.
        self.shared.closed.store(true, Ordering::Release);
    }
}

impl Shared {
    /// Replies to `serial` unless the request was cancelled or the port is closed.
    fn finish(&self, serial: u32, answer: &Answer) {
        let _delivering = super::Delivering::new();
        let cancelled = self
            .pending
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&serial)
            .unwrap_or(true);
        if !cancelled && !self.closed.load(Ordering::Acquire) {
            (self.reply)(encode(serial, answer));
        }
    }

    fn cancelled(&self, serial: u32) -> bool {
        let mut pending = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        if pending.get(&serial).copied().unwrap_or(true) {
            pending.remove(&serial);
            return true;
        }
        false
    }
}

fn work(shared: &Shared) {
    loop {
        shared.spare.fetch_add(1, Ordering::AcqRel);
        let job = shared.jobs.lock().unwrap_or_else(|e| e.into_inner()).recv();
        // The queue is closed with the port.
        let Ok((serial, lookup)) = job else { return };
        if shared.closed.load(Ordering::Acquire) {
            return;
        }
        if shared.cancelled(serial) {
            continue;
        }
        let answer = (shared.resolve)(&lookup);
        shared.finish(serial, &answer);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::sync::mpsc::RecvTimeoutError;
    use std::time::Duration;

    fn request(serial: u32, rest: &[u8]) -> Vec<u8> {
        [&serial.to_be_bytes()[..], rest].concat()
    }

    fn by_name(serial: u32, proto: u8, name: &str) -> Vec<u8> {
        request(serial, &[&[OP_GETHOSTBYNAME, proto][..], name.as_bytes(), &[0]].concat())
    }

    #[test]
    fn requests_are_parsed_as_inet_gethost_native_writes_them() {
        assert_eq!(
            parse(&by_name(7, PROTO_IPV4, "localhost")),
            Request::Lookup {
                serial: 7,
                lookup: Lookup::Name { unit: 4, name: b"localhost".to_vec() }
            }
        );
        assert_eq!(
            parse(&by_name(u32::MAX, PROTO_IPV6, "example.org")),
            Request::Lookup {
                serial: u32::MAX,
                lookup: Lookup::Name { unit: 16, name: b"example.org".to_vec() }
            }
        );
        assert_eq!(
            parse(&request(8, &[OP_GETHOSTBYADDR, PROTO_IPV4, 127, 0, 0, 1])),
            Request::Lookup { serial: 8, lookup: Lookup::Address(vec![127, 0, 0, 1]) }
        );
        let mut v6 = vec![OP_GETHOSTBYADDR, PROTO_IPV6];
        v6.extend_from_slice(&[0; 15]);
        v6.push(1);
        assert_eq!(
            parse(&request(9, &v6)),
            Request::Lookup { serial: 9, lookup: Lookup::Address(v6[2..].to_vec()) }
        );
        assert_eq!(parse(&request(10, &[OP_CANCEL_REQUEST])), Request::Cancel { serial: 10 });
        // The debug level, sent with the invalid serial -1.
        assert_eq!(parse(&request(u32::MAX, &[OP_CONTROL, 0, 0, 0, 0, 2])), Request::Ignored);
        assert_eq!(parse(&[0, 0, 1]), Request::Ignored);
        assert_eq!(parse(&request(11, &[])), Request::Ignored);
        // What the program does not know is answered, with an error.
        for unknown in [
            &[OP_GETHOSTBYNAME, 3, b'x', 0][..],
            &[OP_GETHOSTBYADDR, PROTO_IPV4, 127, 0, 0],
            &[OP_GETHOSTBYADDR, PROTO_IPV6, 0, 0, 0, 1],
            &[OP_GETHOSTBYADDR],
            &[9, 9],
        ] {
            assert_eq!(
                parse(&request(12, unknown)),
                Request::Lookup { serial: 12, lookup: Lookup::Unsupported },
                "{unknown:?}"
            );
        }
    }

    #[test]
    fn replies_are_encoded_as_inet_gethost_native_reads_them() {
        assert_eq!(
            encode(0x0102_0304, &Answer::Error(NOT_FOUND)),
            [&[1, 2, 3, 4, UNIT_ERROR][..], b"notfound\0"].concat()
        );
        let host = Answer::Host {
            unit: 4,
            addresses: vec![vec![127, 0, 0, 1], vec![10, 0, 0, 2]],
            names: vec![b"localhost".to_vec(), b"alias".to_vec()],
        };
        assert_eq!(
            encode(5, &host),
            [
                &[0, 0, 0, 5, 4][..],
                &[0, 0, 0, 2, 127, 0, 0, 1, 10, 0, 0, 2],
                &[0, 0, 0, 2],
                b"localhost\0alias\0"
            ]
            .concat()
        );
        // No address and no name: `inet_gethost_native` reads it as nxdomain.
        let empty = Answer::Host { unit: 16, addresses: Vec::new(), names: Vec::new() };
        assert_eq!(encode(6, &empty), [0, 0, 0, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn the_resolver_of_the_c_library_answers() {
        // Numeric names need no hosts file and no network.
        match resolve(&Lookup::Name { unit: 4, name: b"127.0.0.1".to_vec() }) {
            Answer::Host { unit: 4, addresses, .. } => assert_eq!(addresses, [[127, 0, 0, 1]]),
            other => panic!("{other:?}"),
        }
        let mut loopback6 = vec![0u8; 16];
        loopback6[15] = 1;
        match resolve(&Lookup::Name { unit: 16, name: b"::1".to_vec() }) {
            Answer::Host { unit: 16, addresses, .. } => assert_eq!(addresses, [loopback6.clone()]),
            other => panic!("{other:?}"),
        }
        // An IPv6 name has no IPv4 address, and the other way around.
        for (unit, name) in [(4, &b"::1"[..]), (16, b"127.0.0.1")] {
            match resolve(&Lookup::Name { unit, name: name.to_vec() }) {
                Answer::Error(_) => {}
                Answer::Host { addresses, .. } => assert!(addresses.is_empty(), "{name:?}"),
            }
        }
        // A name that cannot exist: not found, or no answer where there is no network.
        let missing = resolve(&Lookup::Name { unit: 4, name: b"no-such-host.invalid".to_vec() });
        assert!(
            matches!(missing, Answer::Error(NOT_FOUND | TRY_AGAIN)),
            "{missing:?}"
        );
        assert_eq!(
            resolve(&Lookup::Name { unit: 4, name: b"with\0zero".to_vec() }),
            Answer::Error(NOT_FOUND)
        );
        // The name of an address is the address back with one name, or an error.
        for address in [vec![127, 0, 0, 1], loopback6] {
            match resolve(&Lookup::Address(address.clone())) {
                Answer::Host { unit, addresses, names } => {
                    assert_eq!(usize::from(unit), address.len());
                    assert_eq!(addresses, [address]);
                    assert!(!names.is_empty() && !names[0].is_empty());
                }
                Answer::Error(reason) => assert!([NOT_FOUND, TRY_AGAIN].contains(&reason)),
            }
        }
        assert_eq!(resolve(&Lookup::Address(vec![1, 2, 3])), Answer::Error(NOT_SUPPORTED));
        assert_eq!(resolve(&Lookup::Unsupported), Answer::Error(NOT_SUPPORTED));
    }

    #[test]
    fn netdb_errors_are_named_as_the_c_program_names_them() {
        assert_eq!(netdb_error(H_HOST_NOT_FOUND), NOT_FOUND);
        assert_eq!(netdb_error(H_TRY_AGAIN), TRY_AGAIN);
        assert_eq!(netdb_error(H_NO_RECOVERY), NO_RECOVERY);
        assert_eq!(netdb_error(H_NO_DATA), NO_DATA);
        assert_eq!(netdb_error(-1), INTERNAL);
    }

    /// An IPv4 lookup answers what the C program's `gethostbyname` / `gethostbyaddr` give:
    /// the host's name, then its aliases, then every address (`build_reply`).
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn ipv4_lookups_answer_what_gethostbyname_gives_with_the_aliases() {
        extern "C" {
            fn gethostbyname(name: *const libc::c_char) -> *mut libc::hostent;
            fn gethostbyaddr(
                addr: *const libc::c_void,
                len: libc::socklen_t,
                kind: libc::c_int,
            ) -> *mut libc::hostent;
        }
        // The only call of the non-reentrant forms in this test binary.
        static ONE: Mutex<()> = Mutex::new(());
        let _held = ONE.lock().unwrap();
        for name in ["localhost", "127.0.0.1"] {
            let c = CString::new(name).unwrap();
            // SAFETY: a C string; the entry is read before any other call.
            let expected = match unsafe { gethostbyname(c.as_ptr()).as_ref() } {
                Some(he) => unsafe { host_answer(he) },
                None => continue,
            };
            assert_eq!(resolve(&Lookup::Name { unit: 4, name: name.into() }), expected, "{name}");
        }
        let loopback = [127u8, 0, 0, 1];
        // SAFETY: 4 bytes of an IPv4 address.
        let expected = unsafe { gethostbyaddr(loopback.as_ptr().cast(), 4, libc::AF_INET).as_ref() }
            .map(|he| unsafe { host_answer(he) });
        if let Some(expected) = expected {
            assert_eq!(resolve(&Lookup::Address(loopback.to_vec())), expected);
        }
    }

    #[test]
    fn pool_size_comes_from_the_program_arguments() {
        let args = |list: &[&str]| list.iter().map(|arg| arg.to_string()).collect::<Vec<_>>();
        assert_eq!(workers(&args(&["4"])), 4);
        assert_eq!(workers(&args(&["-d", "2"])), 2);
        assert_eq!(workers(&args(&["1000"])), MAX_WORKERS);
        assert_eq!(workers(&args(&["0"])), DEFAULT_WORKERS);
        assert_eq!(workers(&[]), DEFAULT_WORKERS);
    }

    /// A resolver whose lookups wait for `release`, and the replies it gives.
    fn gated(workers: usize) -> (Resolver, Sender<()>, Receiver<Vec<u8>>, Arc<()>) {
        let (resolver, release, received, _running, alive) = gated_running(workers);
        (resolver, release, received, alive)
    }

    /// [`gated`], and each lookup as it starts to run, before it waits for `release`.
    #[allow(clippy::type_complexity)]
    fn gated_running(
        workers: usize,
    ) -> (Resolver, Sender<()>, Receiver<Vec<u8>>, Receiver<Lookup>, Arc<()>) {
        let (run, running) = channel();
        let run = Mutex::new(run);
        let (release, gate) = channel::<()>();
        let gate = Mutex::new(gate);
        let (replies, received) = channel();
        let replies = Mutex::new(replies);
        // Held by the resolver's closures: free again once every worker has ended.
        let alive = Arc::new(());
        let held = alive.clone();
        let resolver = Resolver::with(
            workers,
            Box::new(move |lookup| {
                let _held = &held;
                let _ = run.lock().unwrap().send(lookup.clone());
                let _ = gate.lock().unwrap().recv();
                match lookup {
                    Lookup::Name { unit, name } => Answer::Host {
                        unit: *unit,
                        addresses: vec![vec![1; usize::from(*unit)]],
                        names: vec![name.clone()],
                    },
                    _ => Answer::Error(NOT_SUPPORTED),
                }
            }),
            Box::new(move |reply| {
                let _ = replies.lock().unwrap().send(reply);
            }),
            Box::new(spawn_worker),
        );
        (resolver, release, received, running, alive)
    }

    fn serial_of(reply: &[u8]) -> u32 {
        u32::from_be_bytes(reply[..4].try_into().unwrap())
    }

    #[test]
    fn lookups_run_on_workers_and_reply_with_their_serial() {
        let (mut resolver, release, received, _alive) = gated(2);
        // Nothing is answered while the lookups are waiting: the caller is not blocked.
        let _ = resolver.command(&by_name(1, PROTO_IPV4, "a"));
        assert!(resolver.pending());
        let _ = resolver.command(&by_name(2, PROTO_IPV6, "b"));
        let _ = resolver.command(&request(3, &[OP_GETHOSTBYADDR, 7, 1, 2, 3, 4]));
        assert_eq!(
            received.recv_timeout(Duration::from_millis(50)),
            Err(RecvTimeoutError::Timeout)
        );
        for _ in 0..3 {
            release.send(()).unwrap();
        }
        let mut replies: Vec<Vec<u8>> = (0..3)
            .map(|_| received.recv_timeout(Duration::from_secs(10)).unwrap())
            .collect();
        replies.sort();
        assert_eq!(replies[0], encode(1, &Answer::Host {
            unit: 4,
            addresses: vec![vec![1; 4]],
            names: vec![b"a".to_vec()]
        }));
        assert_eq!(serial_of(&replies[1]), 2);
        assert_eq!(replies[1][4], UNIT_IPV6);
        assert_eq!(replies[2], encode(3, &Answer::Error(NOT_SUPPORTED)));
        // No more workers than the pool size were started.
        assert!(resolver.started <= 2);
    }

    #[test]
    fn a_cancelled_request_is_not_answered() {
        let (mut resolver, release, received, running, _alive) = gated_running(1);
        let ran = |name: &str| {
            assert_eq!(
                running.recv_timeout(Duration::from_secs(10)),
                Ok(Lookup::Name { unit: UNIT_IPV4, name: name.into() })
            );
        };
        let _ = resolver.command(&by_name(1, PROTO_IPV4, "running"));
        // Cancelled before the worker takes it, it would be a second queued request, and
        // leave its release to a later lookup.
        ran("running");
        let _ = resolver.command(&by_name(2, PROTO_IPV4, "queued"));
        let _ = resolver.command(&by_name(3, PROTO_IPV4, "kept"));
        // One while its lookup runs, one before it started; an unknown serial is nothing.
        let _ = resolver.command(&request(1, &[OP_CANCEL_REQUEST]));
        let _ = resolver.command(&request(2, &[OP_CANCEL_REQUEST]));
        let _ = resolver.command(&request(99, &[OP_CANCEL_REQUEST]));
        // The cancelled queued request does not reach the resolver: two lookups run.
        release.send(()).unwrap();
        ran("kept");
        release.send(()).unwrap();
        let reply = received.recv_timeout(Duration::from_secs(10)).unwrap();
        assert_eq!(serial_of(&reply), 3);
        assert_eq!(
            received.recv_timeout(Duration::from_millis(50)),
            Err(RecvTimeoutError::Timeout)
        );
        assert!(resolver.shared.pending.lock().unwrap().is_empty());
        // The serial of a cancelled request can be used again.
        let _ = resolver.command(&by_name(1, PROTO_IPV4, "again"));
        ran("again");
        assert!(resolver.pending());
        let _ = resolver.command(&request(1, &[OP_CANCEL_REQUEST]));
        assert!(!resolver.pending(), "nothing is to come");
        release.send(()).unwrap();
        while !resolver.shared.pending.lock().unwrap().is_empty() {
            std::thread::yield_now();
        }
        let _ = resolver.command(&by_name(1, PROTO_IPV4, "once more"));
        ran("once more");
        release.send(()).unwrap();
        assert_eq!(serial_of(&received.recv_timeout(Duration::from_secs(10)).unwrap()), 1);
    }

    /// The caller of `command` holds the port's lock, which `reply` takes: a request that
    /// cannot be given to any worker is answered by `command`'s result, not by `reply`.
    #[test]
    fn without_any_worker_the_reply_is_returned_and_not_sent() {
        let replied = Arc::new(AtomicBool::new(false));
        let seen = replied.clone();
        let attempts = Arc::new(AtomicUsize::new(0));
        let counted = attempts.clone();
        let mut resolver = Resolver::with(
            2,
            Box::new(resolve),
            Box::new(move |_| seen.store(true, Ordering::Release)),
            Box::new(move |_| {
                counted.fetch_add(1, Ordering::AcqRel);
                Err(std::io::Error::from(std::io::ErrorKind::WouldBlock))
            }),
        );
        assert_eq!(
            resolver.command(&by_name(7, PROTO_IPV4, "localhost")),
            Some(encode(7, &Answer::Error(TRY_AGAIN)))
        );
        // Nothing is left of the request, and the next one tries for a worker again.
        assert!(resolver.shared.pending.lock().unwrap().is_empty());
        assert_eq!(
            resolver.command(&by_name(8, PROTO_IPV6, "localhost")),
            Some(encode(8, &Answer::Error(TRY_AGAIN)))
        );
        assert_eq!(attempts.load(Ordering::Acquire), 2);
        assert_eq!(resolver.started, 0);
        assert!(!replied.load(Ordering::Acquire));
        // Requests that are never answered return nothing.
        assert_eq!(resolver.command(&request(7, &[OP_CANCEL_REQUEST])), None);
        assert_eq!(resolver.command(&request(u32::MAX, &[OP_CONTROL, 0, 0, 0, 0, 1])), None);
    }

    #[test]
    fn a_free_worker_is_counted_for_one_request() {
        let (mut resolver, release, received, _alive) = gated(3);
        let _ = resolver.command(&by_name(1, PROTO_IPV4, "a"));
        release.send(()).unwrap();
        assert_eq!(serial_of(&received.recv().unwrap()), 1);
        while resolver.shared.spare.load(Ordering::Acquire) != 1 {
            std::thread::yield_now();
        }
        // The free worker takes the first request, whether it got to it yet or not: the
        // second one is not left waiting behind it.
        let _ = resolver.command(&by_name(2, PROTO_IPV4, "b"));
        assert_eq!(resolver.started, 1);
        let _ = resolver.command(&by_name(3, PROTO_IPV4, "c"));
        assert_eq!(resolver.started, 2);
    }

    #[test]
    fn closing_the_port_ends_the_workers_without_a_reply() {
        let (mut resolver, release, received, alive) = gated(3);
        let _ = resolver.command(&by_name(1, PROTO_IPV4, "running"));
        let _ = resolver.command(&by_name(2, PROTO_IPV4, "queued"));
        let _ = resolver.command(&by_name(3, PROTO_IPV4, "queued"));
        assert_eq!(resolver.started, 3);
        drop(resolver);
        // The lookups in progress end, then every worker does: nothing is replied, and
        // nothing of the resolver is held any longer.
        drop(release);
        let deadline = std::time::Instant::now() + Duration::from_secs(10);
        while Arc::strong_count(&alive) > 1 {
            assert!(std::time::Instant::now() < deadline, "workers still alive");
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(received.try_recv(), Err(std::sync::mpsc::TryRecvError::Disconnected));
    }
}
