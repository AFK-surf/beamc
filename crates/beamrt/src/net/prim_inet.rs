//! Driver control bytes and asynchronous messages used by OTP 29 prim_inet.
//! The stock Erlang module owns the public API; this driver owns its fd,
//! framing and pending operations.

use super::inet_iodata::{Iodata, PACKED_BYTES, VECTOR_COUNT};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use super::inet_sendfile::{self, Status as SendfileStatus, Step as SendfileStep};
use super::{errno, would_block, Address, SocketFd};
use crate::bif::Exc;
use crate::dist::etf;
use crate::heap::{self, HeapFrag, OwnedTerm, TermAlloc};
use crate::io_poller::{self, Interest, Timer};
use crate::nif::heap::{self as nh, View};
use crate::packet::{self, Length, Ty};
use crate::process::{ProcRef, Process};
use crate::{scheduler, Eterm};
use std::collections::{HashMap, VecDeque};
use std::io::{self, IoSlice};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV6};
use std::os::fd::AsRawFd;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Duration;

const CONTROL_MAGIC: u32 = 0x03f1_a300;
const OPEN: u32 = 1;
const CONNECT: u32 = 3;
const PEER: u32 = 4;
const NAME: u32 = 5;
const BIND: u32 = 6;
const SETOPTS: u32 = 7;
const GETOPTS: u32 = 8;
const GETSTAT: u32 = 11;
const GETHOSTNAME: u32 = 12;
const FDOPEN: u32 = 13;
const GETFD: u32 = 14;
const GETTYPE: u32 = 15;
const GETSTATUS: u32 = 16;
const SUBSCRIBE: u32 = 24;
const ACCEPT: u32 = 26;
const LISTEN: u32 = 27;
const IGNOREFD: u32 = 28;
const GETLADDRS: u32 = 29;
const GETPADDRS: u32 = 30;
const TCP_RECV: u32 = 42;
const TCP_UNRECV: u32 = 43;
const TCP_SHUTDOWN: u32 = 44;
const TCP_SENDFILE: u32 = 45;
const UDP_RECV: u32 = 60;

const ACTIVE: u8 = 22;
const PACKET: u8 = 23;
const MODE: u8 = 24;
const LINGER: u8 = 3;
const PACKET_SIZE: u8 = 32;
const LINE_DELIMITER: u8 = 40;
// Version, reference tag, count, small UTF-8 atom tag and byte count,
// maximum small atom, creation and the two ID words.
const MAX_INLINE_SEND_HEADER: usize = 6 + 255 + 4 + 8;

/// Maximum TCP `recv` iterations drained per `pump_read` invocation (128 KiB cap on the
/// 32 KiB thread-local buffer; 64 KiB cap on the 16 KiB cold stack fallback) for cross-socket
/// fairness.
const MAX_TCP_READ_ITERS: usize = 4;

type Result<T> = std::result::Result<T, &'static str>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Protocol {
    Tcp,
    Udp,
}

impl Protocol {
    fn kind(self) -> i32 {
        match self {
            Self::Tcp => libc::SOCK_STREAM,
            Self::Udp => libc::SOCK_DGRAM,
        }
    }

    fn passive(self) -> Eterm {
        match self {
            Self::Tcp => crate::atom!("tcp_passive"),
            Self::Udp => crate::atom!("udp_passive"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Unopened,
    Open,
    Bound,
    Listen,
    Connecting,
    Connected,
    Closed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Active {
    No,
    Yes,
    Once,
    Count(i16),
}

#[derive(Clone)]
struct Options {
    numeric: HashMap<u8, u32>,
    active: Active,
    packet: u32,
    binary: bool,
    linger: (u32, u32),
}

impl Default for Options {
    fn default() -> Self {
        Self {
            numeric: HashMap::new(),
            active: Active::No,
            packet: 0,
            binary: false,
            linger: (0, 0),
        }
    }
}

struct Operation {
    reference: u16,
    serial: u64,
    caller: Eterm,
    length: usize,
    timer: Option<Timer>,
}

impl Operation {
    fn send(&self, port: Eterm, status: impl FnOnce(&mut HeapFrag) -> Eterm) {
        scheduler::send_external(self.caller, |f| {
            let status = status(f);
            heap::make_tuple(
                f,
                &[
                    crate::atom!("inet_async"),
                    port,
                    Eterm::small(i64::from(self.reference)),
                    status,
                ],
            )
        });
    }

    fn send_data(
        &self,
        port: Eterm,
        caller_proc: Option<&mut Process>,
        st: &mut State,
        payload: Payload<'_>,
        binary: bool,
    ) {
        if let Some(p) = caller_proc {
            if p.pid() == self.caller {
                let mut payload = Some(payload);
                if scheduler::try_deliver_self_direct(p, |alloc| {
                    let data = payload
                        .take()
                        .expect("payload")
                        .term(alloc, st, binary, false);
                    let status = heap::make_tuple(alloc, &[Eterm::OK, data]);
                    heap::make_tuple(
                        alloc,
                        &[
                            crate::atom!("inet_async"),
                            port,
                            Eterm::small(i64::from(self.reference)),
                            status,
                        ],
                    )
                }) {
                    return;
                }
                let payload = payload.expect("payload");
                self.send(port, |f| {
                    let data = payload.term(f, st, binary, false);
                    heap::make_tuple(f, &[Eterm::OK, data])
                });
                return;
            }
        }
        self.send(port, |f| {
            let data = payload.term(f, st, binary, false);
            heap::make_tuple(f, &[Eterm::OK, data])
        });
    }

    fn error(self, port: Eterm, reason: &str) {
        self.send(port, |f| error_term(f, reason));
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct Sendfile {
    caller: Eterm,
    id: u64,
    handles: Arc<SendfileHandles>,
    offset: u64,
    remaining: u64,
    sent: u64,
    // Bytes queued at the time of the command run first. Subsequent writes
    // stay behind the file while it is waiting or in progress.
    preceding_writes: usize,
    in_flight: bool,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct SendfileHandles {
    file: std::fs::File,
    socket: std::os::fd::OwnedFd,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl Sendfile {
    fn reply(self, port: Eterm, result: Result<u64>) {
        scheduler::send_external(self.caller, |heap| {
            let status = match result {
                Ok(sent) => heap::make_tuple(
                    heap,
                    &[
                        Eterm::OK,
                        Eterm::small(i64::from(sent as u32)),
                        Eterm::small((sent >> 32) as i64),
                    ],
                ),
                Err(reason) => error_term(heap, reason),
            };
            heap::make_tuple(heap, &[crate::atom!("sendfile"), port, status])
        });
    }
}

struct Write {
    who: Eterm,
    reference: u64,
    data: Vec<u8>,
    sent: usize,
    stat_len: usize,
    destination: Option<Address>,
}

type BatchOwner = Option<(Eterm, Option<ProcRef>, bool)>;

fn push_batched(batch: &mut BatchOwner, target: Eterm, msg: OwnedTerm) {
    let entry = match batch {
        Some(entry) if entry.0 == target => entry,
        slot => {
            if let Some((_, Some(prev), true)) = slot.take() {
                scheduler::wake_proc(&prev);
            }
            slot.insert((target, scheduler::lookup_local_pid(target), false))
        }
    };
    if let Some(cell) = &entry.1 {
        scheduler::push_msg_no_wake(cell, msg);
        entry.2 = true;
    }
}

fn flush_batched(batch: &mut BatchOwner) {
    if let Some((_, Some(cell), true)) = batch.take() {
        scheduler::wake_proc(&cell);
    }
}

impl Write {
    fn reply(self, port: Eterm, result: Result<()>) {
        write_reply(self.who, self.reference, port, result);
    }

    fn reply_batched(self, port: Eterm, result: Result<()>, batch: &mut BatchOwner) {
        if self.who == Eterm::NIL {
            return;
        }
        let msg = OwnedTerm::build(|f| build_write_reply(f, self.reference, port, result));
        push_batched(batch, self.who, msg);
    }
}

fn build_write_reply<A: TermAlloc + ?Sized>(
    alloc: &mut A,
    id: u64,
    port: Eterm,
    result: Result<()>,
) -> Eterm {
    let reference = heap::make_ref(alloc, id, 0);
    let result = match result {
        Ok(()) => Eterm::OK,
        Err(reason) => error_term(alloc, reason),
    };
    heap::make_tuple(alloc, &[crate::atom!("inet_reply"), port, result, reference])
}

fn write_reply(who: Eterm, id: u64, port: Eterm, result: Result<()>) {
    write_reply_to(None, who, id, port, result);
}

fn write_reply_to(
    caller_proc: Option<&mut Process>,
    who: Eterm,
    id: u64,
    port: Eterm,
    result: Result<()>,
) {
    if who == Eterm::NIL {
        return;
    }
    if let Some(p) = caller_proc {
        if p.pid() == who
            && scheduler::try_deliver_self_direct(p, |alloc| {
                build_write_reply(alloc, id, port, result)
            })
        {
            return;
        }
    }
    scheduler::send_external(who, |f| build_write_reply(f, id, port, result));
}

// The runtime encoder emits this form for local reference IDs. Keep other ETF
// forms, including resource references, on the general decoder path.
fn decode_send_ref(header: &[u8]) -> std::result::Result<u64, Exc> {
    if let Some(id) = read_local_ref_id(header) {
        return Ok(id);
    }
    let mut heap = nh::Heap::new();
    let reference = etf::decode(header, &mut heap).map_err(|_| Exc::badarg())?;
    let View::LocalRef(words) = nh::view(reference) else {
        return Err(Exc::badarg());
    };
    let lo = words.first().copied().unwrap_or(0);
    let hi = words.get(1).copied().unwrap_or(0);
    Ok((lo & 0xffff_ffff) | ((hi & 0xffff_ffff) << 32))
}

fn read_local_ref_id(header: &[u8]) -> Option<u64> {
    let [etf::VERSION, etf::NEWER_REFERENCE_EXT, 0, 2, etf::SMALL_ATOM_UTF8_EXT, len, rest @ ..] =
        header
    else {
        return None;
    };
    let (name, rest) = rest.split_at_checked(usize::from(*len))?;
    let [creation @ .., lo0, lo1, lo2, lo3, hi0, hi1, hi2, hi3] = rest else {
        return None;
    };
    let (local, local_creation) = etf::local_node();
    let creation = u32::from_be_bytes(creation.try_into().ok()?);
    if creation != local_creation || nh::atom_text(local)?.as_bytes() != name {
        return None;
    }
    let lo = u32::from_be_bytes([*lo0, *lo1, *lo2, *lo3]);
    let hi = u32::from_be_bytes([*hi0, *hi1, *hi2, *hi3]);
    Some(u64::from(lo) | (u64::from(hi) << 32))
}

fn packet_prefix(packet: u32, len: usize, prefix: &mut [u8; 4]) -> Result<usize> {
    match packet {
        1 if len <= u8::MAX as usize => {
            prefix[0] = len as u8;
            Ok(1)
        }
        2 if len <= u16::MAX as usize => {
            prefix[..2].copy_from_slice(&(len as u16).to_be_bytes());
            Ok(2)
        }
        3 if len <= u32::MAX as usize => {
            *prefix = (len as u32).to_be_bytes();
            Ok(4)
        }
        1..=3 => Err("emsgsize"),
        _ => Ok(0),
    }
}

#[derive(Default)]
struct Counters {
    count: u32,
    max: u32,
    bytes: u64,
}

impl Counters {
    fn add(&mut self, size: usize) {
        self.count = self.count.saturating_add(1);
        self.max = self.max.max(size.min(u32::MAX as usize) as u32);
        self.bytes = self.bytes.saturating_add(size as u64);
    }

    fn merge_from(&mut self, other: &mut Counters) {
        if other.count == 0 {
            return;
        }
        self.count = self.count.saturating_add(other.count);
        self.max = self.max.max(other.max);
        self.bytes = self.bytes.saturating_add(other.bytes);
        *other = Counters::default();
    }

    fn average(&self) -> u32 {
        self.bytes.checked_div(u64::from(self.count)).unwrap_or(0) as u32
    }
}

struct DistributionInput {
    receiver: Eterm,
    incoming: VecDeque<Vec<u8>>,
    closed: bool,
}

struct DeferredRxFail {
    reason: &'static str,
    notify_active: bool,
    recv: Option<Operation>,
}

struct State {
    fd: Option<SocketFd>,
    from_fdopen: bool,
    ignore_fd: bool,
    owner: Eterm,
    phase: Phase,
    family: u8,
    opts: Options,
    next_ref: u16,
    next_watch: u64,
    armed: [Option<u64>; 3],
    accepts: VecDeque<Operation>,
    recv: Option<Operation>,
    connecting: Option<Operation>,
    out: VecDeque<Write>,
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    sendfile: Option<Sendfile>,
    flush_waiters: Vec<Eterm>,
    inbuf: Vec<u8>,
    http_headers: bool,
    eof: bool,
    recv_stat: Counters,
    send_stat: Counters,
    distribution: Option<DistributionInput>,
    deferred_rx_fail: Option<DeferredRxFail>,
}

/// A dirty sendfile job can wake a process even with no armed socket waiter.
pub(crate) fn sendfile_may_deliver() -> bool {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    return inet_sendfile::may_deliver();
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    false
}

pub(crate) struct Driver {
    port: Eterm,
    protocol: Protocol,
    /// Serializes immediate TCP sends, `send_distribution`, TX-observing control ops, and
    /// `close()` so `command_with_proc` can release `state` across `send_vectored_raw` without
    /// contending with `beamrt-io` reads. Holds fast-path TX counters (saturating `Counters`,
    /// merged into `st.send_stat` on `GETSTAT` / `close()`).
    /// Lock order: ALWAYS `tx_lock` before `state` (never `state` before `tx_lock`).
    tx_lock: Mutex<Counters>,
    /// Dekker `SeqCst` flag pair with `rx_fail_deferred`: while an unlocked `send_vectored_raw`
    /// is in flight, RX terminal `fail_read` calls are deferred to `st.deferred_rx_fail` so
    /// `inet_reply` and any write-side `econnreset` (`tcp_error`) cannot be preempted by an
    /// RX EOF `tcp_closed` clearing `st.opts.active`.
    tx_in_flight: std::sync::atomic::AtomicBool,
    rx_fail_deferred: std::sync::atomic::AtomicBool,
    #[cfg(test)]
    tx_after_send_hook: Mutex<Option<Box<dyn Fn() + Send>>>,
    state: Mutex<State>,
}

/// Maximum capacity retained in `TCP_SEND_VEC` per thread. Buffers whose capacity exceeds
/// `64 KiB` are dropped instead of returned to TLS so per-thread scratch memory stays bounded;
/// if oversized and small sends alternate, the next small send simply allocates a fresh buffer
/// (matching the uncached baseline without pinning large buffers in TLS).
const SEND_SCRATCH_MAX_CAP: usize = 64 * 1024;

thread_local! {
    static TCP_SEND_VEC: std::cell::RefCell<Vec<u8>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

struct SendScratch(Vec<u8>);

impl SendScratch {
    fn take_tls() -> Self {
        let mut buf = TCP_SEND_VEC
            .try_with(|cell| cell.try_borrow_mut().ok().map(|mut s| std::mem::take(&mut *s)))
            .ok()
            .flatten()
            .unwrap_or_default();
        buf.clear();
        Self(buf)
    }
}

impl Drop for SendScratch {
    fn drop(&mut self) {
        if self.0.capacity() > 0 && self.0.capacity() <= SEND_SCRATCH_MAX_CAP {
            self.0.clear();
            let buf = std::mem::take(&mut self.0);
            let _ = TCP_SEND_VEC.try_with(|cell| {
                if let Ok(mut slot) = cell.try_borrow_mut() {
                    if slot.capacity() < buf.capacity() {
                        *slot = buf;
                    }
                }
            });
        }
    }
}

impl Driver {
    pub(crate) fn new(port: Eterm, owner: Eterm, protocol: Protocol) -> Arc<Self> {
        Arc::new(Self {
            port,
            protocol,
            tx_lock: Mutex::new(Counters::default()),
            tx_in_flight: std::sync::atomic::AtomicBool::new(false),
            rx_fail_deferred: std::sync::atomic::AtomicBool::new(false),
            #[cfg(test)]
            tx_after_send_hook: Mutex::new(None),
            state: Mutex::new(State {
                fd: None,
                from_fdopen: false,
                ignore_fd: false,
                owner,
                phase: Phase::Unopened,
                family: 0,
                opts: Options::default(),
                next_ref: 0,
                next_watch: 0,
                armed: [None; 3],
                accepts: VecDeque::new(),
                recv: None,
                connecting: None,
                out: VecDeque::new(),
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                sendfile: None,
                flush_waiters: Vec::new(),
                inbuf: Vec::new(),
                http_headers: false,
                eof: false,
                recv_stat: Counters::default(),
                send_stat: Counters::default(),
                distribution: None,
                deferred_rx_fail: None,
            }),
        })
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    #[cfg(test)]
    fn flush_tx_stat(&self) {
        let mut tx_stat = self.tx_lock.lock().unwrap_or_else(|e| e.into_inner());
        let mut st = self.state();
        st.send_stat.merge_from(&mut tx_stat);
    }

    pub(crate) fn name(&self) -> &'static str {
        match self.protocol {
            Protocol::Tcp => "tcp_inet",
            Protocol::Udp => "udp_inet",
        }
    }

    pub(crate) fn change_owner(&self, owner: Eterm) {
        self.state().owner = owner;
    }

    pub(crate) fn attach_distribution(&self, receiver: Eterm) -> bool {
        let mut st = self.state();
        if self.protocol != Protocol::Tcp
            || st.phase != Phase::Connected
            || st.eof
            || st.opts.packet != 3
            || st.recv.is_some()
            || st.distribution.is_some()
        {
            return false;
        }
        st.distribution = Some(DistributionInput {
            receiver,
            incoming: VecDeque::new(),
            closed: false,
        });
        true
    }

    pub(crate) fn receive_distribution(&self) -> Option<Vec<u8>> {
        self.state().distribution.as_mut()?.incoming.pop_front()
    }

    pub(crate) fn distribution_attached(&self) -> bool {
        self.state()
            .distribution
            .as_ref()
            .is_some_and(|input| !input.closed)
    }

    pub(crate) fn send_distribution(self: &Arc<Self>, frame: Vec<u8>) -> bool {
        let _tx = (self.protocol == Protocol::Tcp)
            .then(|| self.tx_lock.lock().unwrap_or_else(|e| e.into_inner()));
        let mut st = self.state();
        let Ok(size) = u32::try_from(frame.len()) else {
            return false;
        };
        if st.fd.is_none() || st.distribution.as_ref().is_none_or(|input| input.closed) {
            return false;
        }
        let mut data = Vec::from(size.to_be_bytes());
        data.extend(frame);
        st.out.push_back(Write {
            who: Eterm::NIL,
            reference: 0,
            stat_len: data.len(),
            data,
            sent: 0,
            destination: None,
        });
        if st.out.len() == 1 {
            self.pump_write(&mut st);
        }
        self.schedule_write(&mut st).is_ok()
            && st.distribution.as_ref().is_some_and(|input| !input.closed)
    }

    fn disconnect_distribution(st: &mut State) {
        let Some(input) = &mut st.distribution else {
            return;
        };
        if !std::mem::replace(&mut input.closed, true) {
            scheduler::deliver_owned(
                input.receiver,
                heap::OwnedTerm::immediate(crate::atom!("dist_input")),
            );
        }
    }

    pub(crate) fn close(&self) {
        let mut tx_stat = self.tx_lock.lock().unwrap_or_else(|e| e.into_inner());
        let mut st = self.state();
        st.send_stat.merge_from(&mut tx_stat);
        st.phase = Phase::Closed;
        st.armed = [None; 3];
        if let Some(mut fd) = st.fd.take() {
            fd.detach();
            if st.ignore_fd && !st.from_fdopen {
                fd.relinquish();
            } else {
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                if st.sendfile.as_ref().is_some_and(|transfer| transfer.in_flight) {
                    // A worker still owns a duplicate. Shutdown stops writes on
                    // that duplicate as well, including a worker about to start.
                    let _ = fd.shutdown(libc::SHUT_RDWR);
                }
                if st.opts.linger.0 != 0 && st.opts.linger.1 != 0 {
                    crate::nif::submit_dirty(crate::nif::DirtyKind::Io, move || drop(fd));
                }
            }
        }
        if let Some(d) = st.deferred_rx_fail.take() {
            if st.recv.is_none() {
                st.recv = d.recv;
            }
        }
        self.fail_read(&mut st, "closed", false);
        self.fail_write(&mut st, "closed");
        st.flush_waiters.clear();
    }

    pub(crate) fn control_with_proc(
        self: &Arc<Self>,
        caller: Eterm,
        caller_proc: Option<&mut Process>,
        command: u32,
        bytes: &[u8],
    ) -> Vec<u8> {
        let mut out = vec![1]; // INET_REP_OK
        let result = command
            .checked_sub(CONTROL_MAGIC)
            .ok_or("einval")
            .and_then(|command| self.control_inner(caller, caller_proc, command, bytes, &mut out));
        if let Err(error) = result {
            out.clear();
            out.push(0); // INET_REP_ERROR
            out.extend(error.bytes());
        }
        out
    }

    fn control_inner(
        self: &Arc<Self>,
        caller: Eterm,
        caller_proc: Option<&mut Process>,
        command: u32,
        bytes: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<()> {
        let mut b = Bytes(bytes);
        let mut tx_guard = (self.protocol == Protocol::Tcp
            && matches!(command, TCP_SHUTDOWN | TCP_SENDFILE | SUBSCRIBE | GETSTAT))
        .then(|| self.tx_lock.lock().unwrap_or_else(|e| e.into_inner()));
        let mut st = self.state();
        if st.phase == Phase::Closed {
            return Err("closed");
        }
        match command {
            OPEN => {
                let [family, kind, proto] = b.fixed()?;
                let domain = match family {
                    1 => libc::AF_INET,
                    2 => libc::AF_INET6,
                    5 => libc::AF_UNIX,
                    _ => return Err("eafnosupport"),
                };
                if st.phase != Phase::Unopened || kind != self.protocol.kind() as u8 {
                    return Err("einval");
                }
                let protocol = match (domain, self.protocol, proto) {
                    (libc::AF_UNIX, _, 0..=2) | (_, _, 0) => 0,
                    (_, Protocol::Tcp, 1) => libc::IPPROTO_TCP,
                    (_, Protocol::Udp, 2) => libc::IPPROTO_UDP,
                    _ => return Err("eprotonosupport"),
                };
                let fd = socket_result(SocketFd::open(domain, self.protocol.kind(), protocol))?;
                for (&key, &val) in &st.opts.numeric {
                    if family == 5
                        && kernel_opt(key).is_some_and(|(lvl, _)| lvl != libc::SOL_SOCKET)
                    {
                        continue;
                    }
                    apply_opt(&fd, key, val)?;
                }
                socket_result(fd.set_linger(st.opts.linger.0 != 0, st.opts.linger.1 as i32))?;
                st.fd = Some(fd);
                st.phase = Phase::Open;
                st.family = family;
            }
            FDOPEN => {
                let [family, kind] = b.fixed()?;
                if !matches!(family, 1 | 2 | 5) {
                    return Err("eafnosupport");
                }
                if st.phase != Phase::Unopened || kind != self.protocol.kind() as u8 {
                    return Err("einval");
                }
                let raw_fd = i32::from_be_bytes(b.fixed()?);
                let bound = b.u32()? != 0;
                let fd = socket_result(SocketFd::from_existing(raw_fd, true))?;
                let actual_kind = socket_result(fd.get_int(libc::SOL_SOCKET, libc::SO_TYPE))?;
                if actual_kind != self.protocol.kind() {
                    return Err("einval");
                }
                for (&key, &val) in &st.opts.numeric {
                    if family == 5
                        && kernel_opt(key).is_some_and(|(lvl, _)| lvl != libc::SOL_SOCKET)
                    {
                        continue;
                    }
                    apply_opt(&fd, key, val)?;
                }
                if st.opts.linger.0 != 0 || st.opts.linger.1 != 0 {
                    socket_result(fd.set_linger(st.opts.linger.0 != 0, st.opts.linger.1 as i32))?;
                }
                let phase = if self.protocol == Protocol::Tcp {
                    if fd.name(true).is_ok() {
                        Phase::Connected
                    } else if fd
                        .get_int(libc::SOL_SOCKET, libc::SO_ACCEPTCONN)
                        .is_ok_and(|v| v != 0)
                    {
                        Phase::Listen
                    } else if bound {
                        Phase::Bound
                    } else {
                        Phase::Open
                    }
                } else if bound {
                    Phase::Bound
                } else {
                    Phase::Open
                };
                st.fd = Some(fd);
                st.from_fdopen = true;
                st.phase = phase;
                st.family = family;
                self.schedule_read(&mut st)?;
            }
            IGNOREFD => {
                let ignore = b.byte()? != 0;
                st.fd()?;
                st.ignore_fd = ignore;
            }
            BIND => {
                let addr = b.address(st.family)?;
                let fd = st.fd()?;
                socket_result(fd.bind(&addr))?;
                let port = match socket_result(fd.name(false))? {
                    Address::Ip(a) => a.port(),
                    Address::Local(_) => 0,
                };
                st.phase = Phase::Bound;
                out.extend(port.to_be_bytes());
                self.schedule_read(&mut st)?;
            }
            LISTEN => {
                socket_result(st.fd()?.listen(i32::from(u16::from_be_bytes(b.fixed()?))))?;
                st.phase = Phase::Listen;
            }
            CONNECT => {
                let time = b.u32()?;
                let address = b.address(st.family)?;
                match st.fd()?.connect(&address) {
                    Ok(()) => {
                        st.phase = Phase::Connected;
                        self.schedule_read(&mut st)?;
                    }
                    Err(e) if would_block(&e) && self.protocol == Protocol::Tcp => {
                        let op = self.operation(&mut st, caller, 0, time)?;
                        out.extend(op.reference.to_be_bytes());
                        st.connecting = Some(op);
                        st.phase = Phase::Connecting;
                        self.schedule_write(&mut st)?;
                    }
                    Err(e) => return Err(errno(&e)),
                }
            }
            NAME | PEER | GETLADDRS | GETPADDRS => {
                let peer = matches!(command, PEER | GETPADDRS);
                let name = socket_result(st.fd()?.name(peer))?;
                address_bytes(&name, out);
            }
            GETFD => out.extend(st.fd()?.as_raw_fd().to_be_bytes()),
            GETTYPE => {
                out.extend(i32::from(st.family).to_be_bytes());
                out.extend(self.protocol.kind().to_be_bytes());
            }
            GETSTATUS => {
                let status: u32 = match st.phase {
                    Phase::Unopened | Phase::Closed => 0,
                    Phase::Open => 1,
                    Phase::Bound => 3,
                    Phase::Listen => 3 | 8,
                    Phase::Connecting => 3 | 16,
                    Phase::Connected => 3 | 4,
                };
                out.extend(status.to_be_bytes());
            }
            SETOPTS => {
                let mut set_active = false;
                while let Some(&key) = b.0.first() {
                    self.set_option(&mut st, &mut b)?;
                    set_active |= key == ACTIVE;
                }
                if set_active
                    && self.protocol == Protocol::Tcp
                    && st.phase == Phase::Connected
                    && st.opts.active != Active::No
                    && !st.eof
                {
                    self.pump_read(&mut st, caller_proc);
                }
                self.schedule_read(&mut st)?;
            }
            GETHOSTNAME => {
                if !bytes.is_empty() {
                    return Err("einval");
                }
                out.extend(socket_result(super::hostname())?);
            }
            GETOPTS => {
                for &key in bytes {
                    st.option(self.protocol, key, out)?;
                }
            }
            SUBSCRIBE => {
                for &key in bytes {
                    if key != 1 {
                        return Err("einval");
                    }
                    let remaining = st.write_size();
                    if remaining != 0 && !st.flush_waiters.contains(&caller) {
                        st.flush_waiters.push(caller);
                    }
                    out.push(key);
                    out.extend(remaining.to_be_bytes());
                }
            }
            GETSTAT => {
                if let Some(ref mut tx_stat) = tx_guard {
                    st.send_stat.merge_from(tx_stat);
                }
                st.stats(bytes, out)?;
            }
            ACCEPT => {
                if st.phase != Phase::Listen {
                    return Err("einval");
                }
                let time = b.u32()?;
                let op = self.operation(&mut st, caller, 0, time)?;
                out.extend(op.reference.to_be_bytes());
                st.accepts.push_back(op);
                if time == 0 {
                    self.accept_ready(&mut st);
                }
                self.schedule_read(&mut st)?;
            }
            TCP_RECV | UDP_RECV => {
                if st.opts.active != Active::No || st.recv.is_some() {
                    return Err("einval");
                }
                if !st.can_read(self.protocol) {
                    return Err("enotconn");
                }
                let time = b.u32()?;
                let length = b.u32()? as usize;
                let op = Self::reserve_operation(&mut st, caller, length)?;
                out.extend(op.reference.to_be_bytes());
                st.recv = Some(op);
                // Buffered frames and the nonblocking read can complete the
                // receive without touching the timer or readiness queues.
                self.pump_read(&mut st, caller_proc);
                if let Some(op) = st.recv.as_mut() {
                    if let Err(reason) = self.arm_timeout(op, time) {
                        st.recv = None;
                        return Err(reason);
                    }
                }
                self.schedule_read(&mut st)?;
            }
            TCP_UNRECV => {
                let mut unread = bytes.to_vec();
                unread.append(&mut st.inbuf);
                st.inbuf = unread;
                self.schedule_read(&mut st)?;
            }
            TCP_SHUTDOWN => {
                let how = i32::from(b.byte()?);
                if !(0..=2).contains(&how) {
                    return Err("einval");
                }
                socket_result(st.fd()?.shutdown(how))?;
            }
            TCP_SENDFILE => {
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                self.begin_sendfile(&mut st, caller, bytes)?;
                #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                return Err("enotsup");
            }
            _ => return Err("einval"),
        }
        Ok(())
    }

    fn operation(
        self: &Arc<Self>,
        st: &mut State,
        caller: Eterm,
        length: usize,
        time: u32,
    ) -> Result<Operation> {
        let mut op = Self::reserve_operation(st, caller, length)?;
        self.arm_timeout(&mut op, time)?;
        Ok(op)
    }

    fn reserve_operation(st: &mut State, caller: Eterm, length: usize) -> Result<Operation> {
        if st.accepts.len() == usize::from(u16::MAX) {
            return Err("system_limit");
        }
        loop {
            st.next_ref = st.next_ref.wrapping_add(1);
            if !st
                .accepts
                .iter()
                .chain(st.recv.iter())
                .chain(st.connecting.iter())
                .any(|x| x.reference == st.next_ref)
            {
                break;
            }
        }
        Ok(Operation {
            reference: st.next_ref,
            serial: scheduler::new_ref_id(),
            caller,
            length,
            timer: None,
        })
    }

    fn arm_timeout(self: &Arc<Self>, op: &mut Operation, time: u32) -> Result<()> {
        if time != u32::MAX {
            let poller = io_poller::timer_poller().map_err(|e| errno(&e))?;
            op.timer = Some(poller.timeout_inet(
                Duration::from_millis(u64::from(time)),
                Arc::downgrade(self),
                op.serial,
            ));
        }
        Ok(())
    }

    pub(crate) fn timed_out(&self, serial: u64) {
        let mut st = self.state();
        if st.recv.as_ref().is_some_and(|x| x.serial == serial) {
            if let Some(op) = st.recv.take() {
                op.error(self.port, "timeout");
            }
            Self::cancel_watch(&mut st, Interest::Read);
        } else if st.connecting.as_ref().is_some_and(|x| x.serial == serial) {
            if let Some(op) = st.connecting.take() {
                op.error(self.port, "timeout");
            }
            st.phase = Phase::Bound;
            Self::cancel_watch(&mut st, Interest::Write);
        } else if let Some(i) = st.accepts.iter().position(|x| x.serial == serial) {
            if let Some(op) = st.accepts.remove(i) {
                op.error(self.port, "timeout");
            }
            if st.accepts.is_empty() {
                Self::cancel_watch(&mut st, Interest::Read);
            }
        }
    }

    fn schedule_read(self: &Arc<Self>, st: &mut State) -> Result<()> {
        let listen = st.phase == Phase::Listen;
        let ready = if listen {
            !st.accepts.is_empty()
        } else {
            st.can_read(self.protocol)
                && !st.eof
                && st.deferred_rx_fail.is_none()
                && (st.recv.is_some() || st.opts.active != Active::No)
        };
        // A previous active read may have buffered additional frames after
        // active:once or active:N became passive.
        if ready && !listen && !st.inbuf.is_empty() {
            self.deliver_frames(st, None);
        }
        let ready = ready && (listen || st.recv.is_some() || st.opts.active != Active::No);
        self.watch(st, Interest::Read, ready)
    }

    fn schedule_write(self: &Arc<Self>, st: &mut State) -> Result<()> {
        self.watch(st, Interest::Write, st.needs_write())
    }

    fn cancel_watch(st: &mut State, interest: Interest) {
        if st.armed[interest as usize].take().is_some() {
            if let Some(fd) = &st.fd {
                fd.cancel(interest);
            }
        }
    }

    fn wants_persistent_read(&self, st: &State) -> bool {
        st.phase != Phase::Listen
            && st.can_read(self.protocol)
            && !st.eof
            && (st.opts.active == Active::Yes || matches!(st.opts.active, Active::Count(n) if n > 1))
    }

    fn wants_persistent_write(&self, st: &State) -> bool {
        // Persistent EPOLLOUT avoids downgrading an already-armed persistent Read back to
        // EPOLLONESHOT on full-duplex sockets. Write-only (`{active, false}`) sockets stay on
        // EPOLLONESHOT so finishing a burst disarms with zero `epoll_ctl` (avoiding DEL+ADD).
        st.armed[Interest::Read as usize].is_some()
            && self.wants_persistent_read(st)
            && st.connecting.is_none()
            && !st.sending_file()
            && !st.out.is_empty()
    }

    fn watch(self: &Arc<Self>, st: &mut State, interest: Interest, needed: bool) -> Result<()> {
        if !needed {
            Self::cancel_watch(st, interest);
            return Ok(());
        }
        let slot = interest as usize;
        if st.armed[slot].is_some() {
            return Ok(());
        }
        let persistent = match interest {
            Interest::Read => self.wants_persistent_read(st),
            Interest::Write => self.wants_persistent_write(st),
            Interest::Error => false,
        };
        let Some(fd) = st.fd.as_mut() else {
            return Ok(());
        };
        st.next_watch = st.next_watch.wrapping_add(1);
        let id = st.next_watch;
        if persistent {
            socket_result(fd.watch_inet_persistent(interest, Arc::downgrade(self), id))?;
        } else {
            socket_result(fd.watch_inet(interest, Arc::downgrade(self), id))?;
        }
        st.armed[slot] = Some(id);
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn ready_persistent(self: &Arc<Self>, interest: Interest, id: u64) {
        let mut st = self.state();
        if st.armed[interest as usize] != Some(id) {
            return;
        }
        if matches!(interest, Interest::Read) {
            self.pump_read(&mut st, None);
            if self.wants_persistent_read(&st) {
                // Still active and readable: keep the persistent epoll registration armed with
                // zero `epoll_ctl` syscalls and zero `io_poller` lock acquisitions.
                return;
            }
            // Transitioned out of persistent mode (EOF, error, or active dropped to No/Once/1):
            // disarm the persistent registration, then schedule one-shot if still needed.
            Self::cancel_watch(&mut st, Interest::Read);
            if let Err(reason) = self.schedule_read(&mut st) {
                self.fail_read(&mut st, reason, true);
            }
        } else if matches!(interest, Interest::Write) {
            self.pump_write(&mut st);
            if self.wants_persistent_write(&st) {
                // More queued writes remain (either EAGAIN or per-callback fairness cap): keep
                // the persistent EPOLLOUT registration armed with zero `epoll_ctl` syscalls.
                return;
            }
            Self::cancel_watch(&mut st, Interest::Write);
            if let Err(reason) = self.schedule_write(&mut st) {
                self.fail_write(&mut st, reason);
            }
        }
    }

    pub(crate) fn ready(self: &Arc<Self>, interest: Interest, id: u64) {
        let mut st = self.state();
        let armed = &mut st.armed[interest as usize];
        // Cancellation may race with a callback already taken by the poller.
        // A stale callback cannot clear or consume a newer registration.
        if *armed != Some(id) {
            return;
        }
        *armed = None;
        if matches!(interest, Interest::Read) {
            if st.phase == Phase::Listen {
                self.accept_ready(&mut st);
            } else {
                self.pump_read(&mut st, None);
            }
            if let Err(reason) = self.schedule_read(&mut st) {
                self.fail_read(&mut st, reason, true);
            }
        } else {
            if let Some(op) = st.connecting.take() {
                let result = st.fd().and_then(|fd| socket_result(fd.connect_result()));
                if result.is_ok() {
                    st.phase = Phase::Connected;
                    if let Err(reason) = self.schedule_read(&mut st) {
                        self.fail_read(&mut st, reason, true);
                    }
                } else {
                    st.phase = Phase::Bound;
                }
                match result {
                    Ok(()) => op.send(self.port, |_| Eterm::OK),
                    Err(reason) => op.error(self.port, reason),
                }
            }
            self.pump_write(&mut st);
            if let Err(reason) = self.schedule_write(&mut st) {
                self.fail_write(&mut st, reason);
            }
        }
    }

    fn accept_ready(&self, st: &mut State) {
        // A bounded batch lets other readable fds and timers make progress.
        for _ in 0..32 {
            if st.accepts.is_empty() {
                break;
            }
            let Some(fd) = st.fd.as_ref() else { break };
            let accepted = fd.accept();
            if accepted.as_ref().is_err_and(would_block) {
                break;
            }
            let Some(op) = st.accepts.pop_front() else {
                break;
            };
            match accepted {
                Ok(fd) => {
                    let owner = op.caller;
                    let port = crate::port::accept_inet(owner, |tag| {
                        let driver = Self::new(tag, owner, self.protocol);
                        let mut child = driver.state();
                        child.fd = Some(fd);
                        child.phase = Phase::Connected;
                        child.family = st.family;
                        // prim_inet:accept_opts/3 installs active and socket
                        // options after receiving the newly accepted port.
                        child.opts = st.opts.clone();
                        child.opts.active = Active::No;
                        drop(child);
                        driver
                    });
                    if let Some(child) = port {
                        op.send(self.port, |f| heap::make_tuple(f, &[Eterm::OK, child]));
                    }
                }
                Err(error) => op.error(self.port, errno(&error)),
            }
        }
    }

    fn pump_read(&self, st: &mut State, mut caller_proc: Option<&mut Process>) {
        if st.recv.is_none() && st.opts.active == Active::No {
            return;
        }
        self.deliver_frames(st, caller_proc.as_deref_mut());
        if st.recv.is_none() && st.opts.active == Active::No {
            return;
        }
        if st.eof {
            self.fail_read(st, "closed", true);
            return;
        }
        if self.protocol == Protocol::Udp {
            self.pump_udp(st, caller_proc);
            return;
        }
        // Drain up to `MAX_TCP_READ_ITERS` (4) full 32 KiB TCP chunks (128 KiB cap for
        // cross-socket fairness) under one driver lock and one batched owner wakeup; break
        // immediately on any short read so light/uncontended traffic pays zero extra `recv`
        // syscalls. Use a 1-slot thread-local `Vec<u8>` (0 OS stack pressure; re-entry/teardown
        // falls back to `pump_read_tcp_fallback` with a 16 KiB stack buffer): large raw binary
        // chunks (>= 16 KiB) hand off zero-copy into `RcBinary::from_vec`, while smaller chunks
        // reuse the cached buffer without memory bloat.
        const READ_BUF_LEN: usize = 32768;
        thread_local! {
            static TCP_READ_VEC: std::cell::RefCell<Vec<u8>> =
                std::cell::RefCell::new(Vec::with_capacity(READ_BUF_LEN));
        }
        let mut batch_owner: BatchOwner = None;
        let used_tls = TCP_READ_VEC
            .try_with(|cell| {
                let Ok(mut slot) = cell.try_borrow_mut() else {
                    return false;
                };
                for _ in 0..MAX_TCP_READ_ITERS {
                    if st.deferred_rx_fail.is_some()
                        || (st.recv.is_none() && st.opts.active == Active::No)
                    {
                        break;
                    }
                    let Some(fd) = st.fd.as_ref() else { break };
                    let mut vec = std::mem::take(&mut *slot);
                    if vec.capacity() < READ_BUF_LEN {
                        vec = Vec::with_capacity(READ_BUF_LEN);
                    }
                    let cap = vec.capacity();
                    let res = fd
                        .recv_into_uninit(vec.spare_capacity_mut())
                        .map(|b| b.len());
                    match res {
                        Ok(0) => {
                            *slot = vec;
                            flush_batched(&mut batch_owner);
                            self.fail_read(st, "closed", true);
                            break;
                        }
                        Ok(n) => {
                            let full = n == cap;
                            // SAFETY: `recv_into_uninit` initialized `n` bytes at the start of
                            // `vec`'s spare capacity (offset 0 since `vec.len() == 0`).
                            unsafe { vec.set_len(n) };
                            let raw_bin = st.inbuf.is_empty()
                                && st.packet() == Ty::Raw
                                && st.recv.as_ref().is_none_or(|op| op.length == 0);
                            if raw_bin
                                && st.opts.binary
                                && st.distribution.is_none()
                                && n >= cap / 2
                            {
                                self.deliver(
                                    st,
                                    Payload::OwnedBytes(vec),
                                    caller_proc.as_deref_mut(),
                                    Some(&mut batch_owner),
                                );
                            } else {
                                self.deliver_tcp_slice(
                                    st,
                                    &vec,
                                    raw_bin,
                                    caller_proc.as_deref_mut(),
                                    &mut batch_owner,
                                );
                                vec.clear();
                                *slot = vec;
                            }
                            if !full {
                                break;
                            }
                        }
                        Err(e) if would_block(&e) => {
                            *slot = vec;
                            break;
                        }
                        Err(e) => {
                            *slot = vec;
                            flush_batched(&mut batch_owner);
                            self.fail_read(st, errno(&e), true);
                            break;
                        }
                    }
                }
                true
            })
            .unwrap_or(false);
        if !used_tls {
            self.pump_read_tcp_fallback(st, caller_proc, &mut batch_owner);
        }
        flush_batched(&mut batch_owner);
    }

    fn deliver_tcp_slice(
        &self,
        st: &mut State,
        bytes: &[u8],
        raw_bin: bool,
        caller_proc: Option<&mut Process>,
        batch_owner: &mut BatchOwner,
    ) {
        if raw_bin {
            self.deliver(st, Payload::Bytes(bytes), caller_proc, Some(batch_owner));
        } else if st.inbuf.is_empty() {
            // Frame directly from the recv buffer without copying into `st.inbuf`;
            // only a trailing partial frame (if any) is buffered.
            let consumed = self.deliver_slice_batched(st, bytes, caller_proc, batch_owner);
            if consumed < bytes.len() {
                st.inbuf.extend_from_slice(&bytes[consumed..]);
            }
        } else {
            st.inbuf.extend_from_slice(bytes);
            self.deliver_frames_batched(st, caller_proc, batch_owner);
        }
    }

    #[cold]
    #[inline(never)]
    fn pump_read_tcp_fallback(
        &self,
        st: &mut State,
        mut caller_proc: Option<&mut Process>,
        batch_owner: &mut BatchOwner,
    ) {
        let mut fallback = [std::mem::MaybeUninit::uninit(); 16384];
        let buf_len = fallback.len();
        for _ in 0..MAX_TCP_READ_ITERS {
            if st.deferred_rx_fail.is_some()
                || (st.recv.is_none() && st.opts.active == Active::No)
            {
                break;
            }
            let Some(fd) = st.fd.as_ref() else { break };
            match fd.recv_into_uninit(&mut fallback) {
                Ok([]) => {
                    flush_batched(batch_owner);
                    self.fail_read(st, "closed", true);
                    break;
                }
                Ok(bytes) => {
                    let full = bytes.len() == buf_len;
                    let raw_bin = st.inbuf.is_empty()
                        && st.packet() == Ty::Raw
                        && st.recv.as_ref().is_none_or(|op| op.length == 0);
                    self.deliver_tcp_slice(
                        st,
                        bytes,
                        raw_bin,
                        caller_proc.as_deref_mut(),
                        batch_owner,
                    );
                    if !full {
                        break;
                    }
                }
                Err(e) if would_block(&e) => break,
                Err(e) => {
                    flush_batched(batch_owner);
                    self.fail_read(st, errno(&e), true);
                    break;
                }
            }
        }
    }

    // Keep the full datagram buffer off the common TCP read stack.
    #[inline(never)]
    fn pump_udp(&self, st: &mut State, caller_proc: Option<&mut Process>) {
        let Some(fd) = st.fd.as_ref() else { return };
        let mut buffer = [0u8; 65536];
        match fd.recvfrom(&mut buffer, 0) {
            Ok((n, addr)) => self.deliver(st, Payload::Datagram(addr, &buffer[..n]), caller_proc, None),
            Err(e) if would_block(&e) => {}
            Err(e) => self.fail_read(st, errno(&e), true),
        }
    }

    fn deliver_frames(&self, st: &mut State, caller_proc: Option<&mut Process>) {
        let mut batch_owner: BatchOwner = None;
        self.deliver_frames_batched(st, caller_proc, &mut batch_owner);
        flush_batched(&mut batch_owner);
    }

    fn deliver_frames_batched(
        &self,
        st: &mut State,
        caller_proc: Option<&mut Process>,
        batch_owner: &mut BatchOwner,
    ) {
        if st.inbuf.is_empty() || st.deferred_rx_fail.is_some() {
            return;
        }
        let mut remaining = std::mem::take(&mut st.inbuf);
        let offset = self.deliver_slice_batched(st, &remaining, caller_proc, batch_owner);
        remaining.drain(..offset);
        st.inbuf = remaining;
    }

    fn deliver_slice_batched(
        &self,
        st: &mut State,
        buf: &[u8],
        mut caller_proc: Option<&mut Process>,
        batch_owner: &mut BatchOwner,
    ) -> usize {
        let mut offset = 0;
        let packet_size = st.opts.numeric.get(&PACKET_SIZE).copied().unwrap_or(0);
        let line_delim = st.opts.numeric.get(&LINE_DELIMITER).copied().unwrap_or(10) as u8;
        while offset < buf.len()
            && st.deferred_rx_fail.is_none()
            && (st.recv.is_some() || st.opts.active != Active::No)
        {
            let bytes = &buf[offset..];
            // Re-read `st.packet()` per frame: `Ty::Http` carries `st.http_headers`, which
            // flips between request/status line, headers (incl. obs-fold), and `http_eoh`.
            let ty = st.packet();
            let len = if ty == Ty::Raw {
                st.recv.as_ref().map_or(0, |op| op.length)
            } else {
                0
            };
            let total = if len != 0 {
                if bytes.len() < len {
                    break;
                }
                len
            } else {
                match packet::get_length(ty, bytes, packet_size, 0, line_delim) {
                    Length::Packet(n) if n <= bytes.len() => n,
                    Length::Error => {
                        flush_batched(batch_owner);
                        self.fail_read(st, "emsgsize", true);
                        offset = buf.len();
                        break;
                    }
                    _ => break,
                }
            };
            let frame = &bytes[..total];
            match ty {
                Ty::Http { bin, .. } => {
                    self.deliver(
                        st,
                        Payload::Http(frame, bin),
                        caller_proc.as_deref_mut(),
                        Some(batch_owner),
                    );
                }
                _ => {
                    let (start, len) = packet::body(ty, frame);
                    self.deliver(
                        st,
                        Payload::Bytes(&frame[start..start + len]),
                        caller_proc.as_deref_mut(),
                        Some(batch_owner),
                    );
                }
            }
            offset += total;
        }
        offset
    }

    fn deliver(
        &self,
        st: &mut State,
        payload: Payload<'_>,
        caller_proc: Option<&mut Process>,
        batch_owner: Option<&mut BatchOwner>,
    ) {
        let size = match &payload {
            Payload::Bytes(b) | Payload::Http(b, _) | Payload::Datagram(_, b) => b.len(),
            Payload::OwnedBytes(v) => v.len(),
        };
        st.recv_stat.add(size);
        if let (Some(input), Payload::Bytes(bytes)) = (&mut st.distribution, &payload) {
            let wake = input.incoming.is_empty();
            input.incoming.push_back(bytes.to_vec());
            if wake {
                scheduler::deliver_owned(
                    input.receiver,
                    heap::OwnedTerm::immediate(crate::atom!("dist_input")),
                );
            }
            return;
        }
        let binary = st.opts.binary;
        let ty = payload.tag();
        if let Some(op) = st.recv.take() {
            op.send_data(self.port, caller_proc, st, payload, binary);
            return;
        }
        let msg = OwnedTerm::build(|f| {
            if let Payload::Datagram(Address::Ip(addr), bytes) = payload {
                let ip = ip_term(f, addr);
                let data = data_term(f, bytes, binary);
                heap::make_tuple(
                    f,
                    &[
                        ty,
                        self.port,
                        ip,
                        Eterm::small(i64::from(addr.port())),
                        data,
                    ],
                )
            } else {
                let data = payload.term(f, st, binary, true);
                heap::make_tuple(f, &[ty, self.port, data])
            }
        });
        let owner = st.owner;
        if let Some(batch) = batch_owner {
            push_batched(batch, owner, msg);
            match st.opts.active {
                Active::Once => st.opts.active = Active::No,
                Active::Count(n) if n <= 1 => {
                    st.opts.active = Active::No;
                    let passive_msg = OwnedTerm::build(|f| {
                        heap::make_tuple(f, &[self.protocol.passive(), self.port])
                    });
                    push_batched(batch, owner, passive_msg);
                }
                Active::Count(n) => st.opts.active = Active::Count(n - 1),
                _ => {}
            }
        } else {
            scheduler::deliver_owned(owner, msg);
            match st.opts.active {
                Active::Once => st.opts.active = Active::No,
                Active::Count(n) if n <= 1 => {
                    st.opts.active = Active::No;
                    self.passive(owner);
                }
                Active::Count(n) => st.opts.active = Active::Count(n - 1),
                _ => {}
            }
        }
    }

    fn passive(&self, to: Eterm) {
        scheduler::send_external(to, |f| {
            heap::make_tuple(f, &[self.protocol.passive(), self.port])
        });
    }

    fn fail_read(&self, st: &mut State, reason: &'static str, notify_active: bool) {
        use std::sync::atomic::Ordering::SeqCst;
        // Dekker pair with `command_with_proc` (store `rx_fail_deferred` BEFORE loading
        // `tx_in_flight`): if an unlocked TCP `send_vectored_raw` is in flight, defer terminal
        // read-failure delivery so `inet_reply` and any write-side `econnreset` (`tcp_error`)
        // cannot be preempted by an RX EOF `tcp_closed` clearing `st.opts.active`.
        // Lock any pending passive `st.recv` and cancel its timer immediately so a concurrent
        // `timed_out()` cannot steal it and emit `timeout` ahead of the deferred terminal error.
        self.rx_fail_deferred.store(true, SeqCst);
        if self.tx_in_flight.load(SeqCst) {
            st.eof = true;
            let mut recv = st.recv.take();
            if let Some(op) = recv.as_mut() {
                op.timer = None;
            }
            match st.deferred_rx_fail.as_mut() {
                Some(d) => {
                    if d.recv.is_none() {
                        d.recv = recv;
                    }
                }
                None => {
                    st.deferred_rx_fail = Some(DeferredRxFail {
                        reason,
                        notify_active,
                        recv,
                    });
                }
            }
            return;
        }
        self.rx_fail_deferred.store(false, SeqCst);
        self.fail_read_now(st, reason, notify_active);
    }

    fn drain_deferred_rx_fail(&self, st: &mut State, deferred: DeferredRxFail) {
        if st.recv.is_none() {
            st.recv = deferred.recv;
        }
        self.fail_read_now(st, deferred.reason, deferred.notify_active);
    }

    fn fail_read_now(&self, st: &mut State, reason: &str, notify_active: bool) {
        let reason = if self.protocol == Protocol::Tcp
            && (reason == "epipe"
                || (reason == "econnreset"
                    && st.opts.numeric.get(&39).copied().unwrap_or(0) == 0))
        {
            "closed"
        } else {
            reason
        };
        st.eof = true;
        Self::disconnect_distribution(st);
        for op in st.accepts.drain(..).chain(st.recv.take()) {
            op.error(self.port, reason);
        }
        if notify_active && st.opts.active != Active::No {
            let (closed, error) = if self.protocol == Protocol::Tcp {
                (crate::atom!("tcp_closed"), crate::atom!("tcp_error"))
            } else {
                (crate::atom!("udp_closed"), crate::atom!("udp_error"))
            };
            if reason != "closed" {
                scheduler::send_external(st.owner, |f| {
                    heap::make_tuple(f, &[error, self.port, crate::atom::atom(reason)])
                });
            }
            scheduler::send_external(st.owner, |f| heap::make_tuple(f, &[closed, self.port]));
            st.opts.active = Active::No;
        }
    }

    pub(crate) fn command_with_proc(
        self: &Arc<Self>,
        who: Eterm,
        caller_proc: Option<&mut Process>,
        term: Eterm,
        nosuspend: bool,
    ) -> std::result::Result<bool, Exc> {
        let mut flat = SendScratch(Vec::new());
        let mut packed = [std::mem::MaybeUninit::uninit(); PACKED_BYTES];
        let data = if self.protocol == Protocol::Tcp {
            Iodata::borrow(term, &mut packed).filter(|data| {
                let mut size = [0; 2];
                data.copy_at(0, &mut size).is_some()
                    && usize::from(u16::from_be_bytes(size)) <= MAX_INLINE_SEND_HEADER
            })
        } else {
            None
        };
        let data = match data {
            Some(data) => data,
            None => {
                flat = SendScratch::take_tls();
                crate::binary::flatten_iolist(term, &mut flat.0).map_err(|_| Exc::badarg())?;
                Iodata::contiguous(&flat.0)
            }
        };

        let mut tx_guard = (self.protocol == Protocol::Tcp)
            .then(|| self.tx_lock.lock().unwrap_or_else(|e| e.into_inner()));
        let mut st = self.state();
        if st.phase == Phase::Closed {
            return Err(Exc::badarg());
        }
        let monitoring = crate::trace::system::port_enabled();
        let busy = (nosuspend || monitoring)
            && st.write_size() >= st.opts.numeric.get(&27).copied().unwrap_or(8192);
        if nosuspend && busy {
            return Ok(false);
        }

        let mut size = [0; 2];
        data.copy_at(0, &mut size).ok_or_else(Exc::badarg)?;
        let header_len = usize::from(u16::from_be_bytes(size));
        let mut header = [0; MAX_INLINE_SEND_HEADER];
        let header = if header_len <= header.len() {
            let header = &mut header[..header_len];
            data.copy_at(size.len(), header).ok_or_else(Exc::badarg)?;
            header
        } else {
            flat.0
                .get(size.len()..size.len() + header_len)
                .ok_or_else(Exc::badarg)?
        };
        let reference = decode_send_ref(header)?;
        let offset = size.len() + header_len;
        let immediate = st.out.is_empty() && st.connecting.is_none() && !st.sending_file();
        if self.protocol == Protocol::Tcp {
            let mut prefix = [0; 4];
            let payload_len = data.len - offset;
            let prefix_len = match packet_prefix(st.opts.packet, payload_len, &mut prefix) {
                Ok(n) => n,
                Err(reason) => {
                    drop(st);
                    drop(tx_guard);
                    write_reply_to(caller_proc, who, reference, self.port, Err(reason));
                    return Ok(true);
                }
            };
            let mut vectors = [IoSlice::new(&[]); VECTOR_COUNT];
            let count = data.vectors(offset, &prefix[..prefix_len], &mut vectors);
            let vectors = &vectors[..count];
            let stat_len = payload_len + prefix_len;
            let mut sent = 0;
            if immediate {
                if let Some(raw_fd) = st.fd.as_ref().map(|fd| fd.as_raw_fd()) {
                    use std::sync::atomic::Ordering::SeqCst;
                    // Release `state` before the kernel `send`/`sendmsg` syscall so `beamrt-io`
                    // can concurrently drain incoming RX frames on this full-duplex socket without
                    // blocking on `Mutex::lock_contended`. `tx_guard` guarantees `close()` cannot
                    // drop `raw_fd` and no other TCP sender can interleave until we finish.
                    // `tx_in_flight` (Dekker pair with `rx_fail_deferred`) defers any RX terminal
                    // `fail_read` until `inet_reply` / write-side `econnreset` has been ordered.
                    self.tx_in_flight.store(true, SeqCst);
                    drop(st);
                    let send_res = unsafe { SocketFd::send_vectored_raw(raw_fd, vectors) };
                    #[cfg(test)]
                    if let Some(hook) = self
                        .tx_after_send_hook
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .take()
                    {
                        hook();
                    }
                    match send_res {
                        Ok(n) if n == stat_len => {
                            if let Some(ref mut tx_stat) = tx_guard {
                                tx_stat.add(stat_len);
                            }
                            write_reply_to(caller_proc, who, reference, self.port, Ok(()));
                            self.tx_in_flight.store(false, SeqCst);
                            if self.rx_fail_deferred.load(SeqCst) {
                                let mut st = self.state();
                                self.rx_fail_deferred.store(false, SeqCst);
                                if let Some(deferred) = st.deferred_rx_fail.take() {
                                    self.drain_deferred_rx_fail(&mut st, deferred);
                                }
                            }
                            drop(tx_guard);
                            return Ok(true);
                        }
                        Ok(n) => {
                            sent = n;
                            st = self.state();
                            self.tx_in_flight.store(false, SeqCst);
                            self.rx_fail_deferred.store(false, SeqCst);
                            let deferred = st.deferred_rx_fail.take();
                            if st.phase == Phase::Closed {
                                drop(st);
                                drop(tx_guard);
                                write_reply_to(caller_proc, who, reference, self.port, Err("closed"));
                                return Ok(true);
                            }
                            if let Some(deferred) = deferred {
                                self.drain_deferred_rx_fail(&mut st, deferred);
                            }
                        }
                        Err(error) if would_block(&error) => {
                            st = self.state();
                            self.tx_in_flight.store(false, SeqCst);
                            self.rx_fail_deferred.store(false, SeqCst);
                            let deferred = st.deferred_rx_fail.take();
                            if st.phase == Phase::Closed {
                                drop(st);
                                drop(tx_guard);
                                write_reply_to(caller_proc, who, reference, self.port, Err("closed"));
                                return Ok(true);
                            }
                            if let Some(deferred) = deferred {
                                self.drain_deferred_rx_fail(&mut st, deferred);
                            }
                        }
                        Err(error) => {
                            st = self.state();
                            self.tx_in_flight.store(false, SeqCst);
                            self.rx_fail_deferred.store(false, SeqCst);
                            let deferred = st.deferred_rx_fail.take();
                            let err = errno(&error);
                            let reply_err = if matches!(err, "epipe" | "econnreset") {
                                if err == "econnreset"
                                    && st.opts.numeric.get(&39).copied().unwrap_or(0) != 0
                                {
                                    "econnreset"
                                } else {
                                    "closed"
                                }
                            } else {
                                err
                            };
                            // Emit `inet_reply` before `deliver_frames`/`fail_read_now` so the
                            // caller sees the write error before `tcp_error`/`tcp_closed`.
                            write_reply_to(caller_proc, who, reference, self.port, Err(reply_err));
                            if err == "econnreset" {
                                self.deliver_frames(&mut st, None);
                                if let Some(d) = deferred {
                                    if st.recv.is_none() {
                                        st.recv = d.recv;
                                    }
                                }
                                self.fail_read_now(&mut st, err, true);
                            } else {
                                Self::disconnect_distribution(&mut st);
                                if let Some(deferred) = deferred {
                                    self.drain_deferred_rx_fail(&mut st, deferred);
                                }
                            }
                            return Ok(true);
                        }
                    }
                }
            }
            let mut pending = Vec::with_capacity(stat_len - sent);
            for chunk in vectors {
                let consumed = sent.min(chunk.len());
                pending.extend_from_slice(&chunk[consumed..]);
                sent -= consumed;
            }
            st.out.push_back(Write {
                who,
                reference,
                stat_len,
                data: pending,
                sent: 0,
                destination: None,
            });
        } else {
            let mut payload = Bytes(&flat.0[offset..]);
            let destination = payload.address(st.family).map_err(|_| Exc::badarg())?;
            if payload.u32().map_err(|_| Exc::badarg())? != 0 {
                return Err(Exc::badarg());
            }
            let mut prefix = [0; 4];
            let prefix_len = match packet_prefix(st.opts.packet, payload.0.len(), &mut prefix) {
                Ok(n) => n,
                Err(reason) => {
                    write_reply(who, reference, self.port, Err(reason));
                    return Ok(true);
                }
            };
            let mut data = Vec::with_capacity(prefix_len + payload.0.len());
            data.extend_from_slice(&prefix[..prefix_len]);
            data.extend_from_slice(payload.0);
            st.out.push_back(Write {
                who,
                reference,
                stat_len: data.len(),
                data,
                sent: 0,
                destination: Some(destination),
            });
            if immediate {
                self.pump_write(&mut st);
            }
        }

        let queued = if let Err(reason) = self.schedule_write(&mut st) {
            self.fail_write(&mut st, reason);
            false
        } else if st.fd.is_none() {
            self.fail_write(&mut st, "enotconn");
            false
        } else {
            true
        };
        drop(st);
        if busy && queued {
            crate::trace::system::port_backpressure(who, self.port);
        }
        Ok(true)
    }

    fn pump_write(self: &Arc<Self>, st: &mut State) {
        let mut batch_owner: BatchOwner = None;
        if self.protocol == Protocol::Tcp {
            self.pump_write_tcp(st, &mut batch_owner);
        } else {
            self.pump_write_udp(st, &mut batch_owner);
        }
        flush_batched(&mut batch_owner);
        if st.out.is_empty() && !st.sending_file() {
            for pid in st.flush_waiters.drain(..) {
                scheduler::send_external(pid, |f| {
                    heap::make_tuple(f, &[crate::atom!("empty_out_q"), self.port])
                });
            }
        }
    }

    fn pump_write_tcp(self: &Arc<Self>, st: &mut State, batch_owner: &mut BatchOwner) {
        const WRITEV_BATCH_MAX: usize = 16;
        // Cap each vectored sendmsg at 16 KiB (always taking at least the head packet) so small
        // queued frames coalesce into one syscall while large frames on tight SO_SNDBUF sockets
        // do not provoke partial-segment TCP delayed-ACK stalls.
        const WRITEV_MAX_BYTES: usize = 16 * 1024;
        // Dual syscall/byte fairness budget per readiness callback: up to 32 vectored syscalls
        // and up to 512 KiB written, preserving full throughput for 64 B, 4 KiB, 16 KiB, and
        // 64 KiB+ frames without starving sibling sockets on the shared poller thread.
        const MAX_PUMP_SYSCALLS: usize = 32;
        const MAX_PUMP_BYTES: usize = 512 * 1024;
        let mut total_written = 0usize;
        for _ in 0..MAX_PUMP_SYSCALLS {
            if total_written >= MAX_PUMP_BYTES {
                break;
            }
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            if st.sendfile.as_ref().is_some_and(|transfer| transfer.preceding_writes == 0) {
                self.dispatch_sendfile(st);
                break;
            }
            while st
                .out
                .front()
                .is_some_and(|packet| packet.sent >= packet.data.len())
            {
                if let Some(write) = st.pop_write() {
                    st.send_stat.add(write.stat_len);
                    write.reply_batched(self.port, Ok(()), batch_owner);
                }
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                if st.sendfile.as_ref().is_some_and(|transfer| transfer.preceding_writes == 0) {
                    self.dispatch_sendfile(st);
                    return;
                }
            }
            if st.out.is_empty() || st.fd.is_none() {
                break;
            }
            let max_packets = {
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                {
                    st.sendfile
                        .as_ref()
                        .map_or(WRITEV_BATCH_MAX, |t| t.preceding_writes.min(WRITEV_BATCH_MAX))
                }
                #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                {
                    WRITEV_BATCH_MAX
                }
            };
            if max_packets == 0 {
                break;
            }
            let send_res = {
                let Some(fd) = st.fd.as_ref() else { break };
                let mut slices = [IoSlice::new(&[]); WRITEV_BATCH_MAX];
                let mut count = 0usize;
                let mut batch_bytes = 0usize;
                for packet in st.out.iter().take(max_packets) {
                    let rem = &packet.data[packet.sent..];
                    if rem.is_empty() {
                        break;
                    }
                    if count > 0 && batch_bytes.saturating_add(rem.len()) > WRITEV_MAX_BYTES {
                        break;
                    }
                    slices[count] = IoSlice::new(rem);
                    batch_bytes += rem.len();
                    count += 1;
                }
                if count == 0 {
                    break;
                }
                fd.send_vectored(&slices[..count])
            };
            match send_res {
                Ok(0) => break,
                Ok(mut written) => {
                    total_written += written;
                    while written > 0 {
                        let Some(packet) = st.out.front_mut() else {
                            break;
                        };
                        let left = packet.data.len() - packet.sent;
                        if written >= left {
                            written -= left;
                            if let Some(write) = st.pop_write() {
                                st.send_stat.add(write.stat_len);
                                write.reply_batched(self.port, Ok(()), batch_owner);
                            }
                        } else {
                            packet.sent += written;
                            written = 0;
                        }
                    }
                }
                Err(e) if would_block(&e) => break,
                Err(e) => {
                    let err = errno(&e);
                    let is_tcp_reset = matches!(err, "epipe" | "econnreset");
                    let reply_err = if is_tcp_reset {
                        if err == "econnreset"
                            && st.opts.numeric.get(&39).copied().unwrap_or(0) != 0
                        {
                            "econnreset"
                        } else {
                            "closed"
                        }
                    } else {
                        err
                    };
                    if let Some(write) = st.pop_write() {
                        write.reply_batched(self.port, Err(reply_err), batch_owner);
                    }
                    flush_batched(batch_owner);
                    if is_tcp_reset {
                        if err == "econnreset" {
                            self.deliver_frames(st, None);
                            self.fail_read(st, err, true);
                        }
                        self.fail_write(st, reply_err);
                        break;
                    } else {
                        Self::disconnect_distribution(st);
                    }
                }
            }
        }
    }

    fn pump_write_udp(self: &Arc<Self>, st: &mut State, batch_owner: &mut BatchOwner) {
        for _ in 0..32 {
            let (Some(fd), Some(packet)) = (&st.fd, st.out.front_mut()) else {
                break;
            };
            match fd.send(&packet.data[packet.sent..], 0, packet.destination.as_ref()) {
                Ok(n) => {
                    packet.sent += n;
                    if packet.sent < packet.data.len() {
                        break;
                    }
                    if let Some(write) = st.pop_write() {
                        st.send_stat.add(write.stat_len);
                        write.reply_batched(self.port, Ok(()), batch_owner);
                    }
                }
                Err(e) if would_block(&e) => break,
                Err(e) => {
                    let err = errno(&e);
                    if let Some(write) = st.pop_write() {
                        write.reply_batched(self.port, Err(err), batch_owner);
                    }
                    flush_batched(batch_owner);
                    Self::disconnect_distribution(st);
                }
            }
        }
    }

    fn fail_write(&self, st: &mut State, reason: &'static str) {
        Self::disconnect_distribution(st);
        if let Some(op) = st.connecting.take() {
            op.error(self.port, reason);
        }
        for write in st.out.drain(..) {
            write.reply(self.port, Err(reason));
        }
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = st.sendfile.take() {
            transfer.reply(self.port, Err(reason));
        }
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn begin_sendfile(self: &Arc<Self>, st: &mut State, caller: Eterm, bytes: &[u8]) -> Result<()> {
        if self.protocol != Protocol::Tcp || st.distribution.is_some() {
            return Err("enotsup");
        }
        if st.phase != Phase::Connected {
            return Err("enotconn");
        }
        if caller != st.owner {
            return Err("not_owner");
        }
        if st.sending_file() {
            return Err("ebusy");
        }

        // The native file NIF returns an opaque resource id. An fd integer
        // from before this support cannot be used safely.
        if bytes.len() != 24 {
            return Err("enotsup");
        }
        let mut args = Bytes(bytes);
        let source = u64::from_be_bytes(args.fixed()?);
        let offset = u64::from_be_bytes(args.fixed()?);
        let length = u64::from_be_bytes(args.fixed()?);
        let max = i64::MAX as u64;
        if offset > max || length > max {
            return Err("einval");
        }
        let file = socket_result(crate::prim_file::duplicate_sendfile_source(source, caller))?;
        let socket = socket_result(st.fd()?.duplicate_for_sendfile())?;
        st.sendfile = Some(Sendfile {
            caller,
            id: scheduler::new_ref_id(),
            handles: Arc::new(SendfileHandles { file, socket }),
            offset,
            remaining: if length == 0 { max } else { length },
            sent: 0,
            preceding_writes: st.out.len(),
            in_flight: false,
        });
        if st.out.is_empty() {
            self.dispatch_sendfile(st);
        }
        if let Err(reason) = self.schedule_write(st) {
            st.sendfile = None;
            return Err(reason);
        }
        Ok(())
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn dispatch_sendfile(self: &Arc<Self>, st: &mut State) {
        let transfer = st.sendfile.as_mut().expect("pending sendfile");
        if transfer.in_flight {
            return;
        }
        transfer.in_flight = true;
        let handles = Arc::clone(&transfer.handles);
        let offset = transfer.offset as i64;
        let count = transfer.remaining.min(inet_sendfile::CHUNK_SIZE);
        let id = transfer.id;
        let driver = Arc::downgrade(self);
        let pending = inet_sendfile::Pending::new();
        // Kernel I/O may wait on the source file even for nonblocking TCP.
        crate::nif::submit_dirty(crate::nif::DirtyKind::Io, move || {
            let _pending = pending;
            let step = inet_sendfile::send(
                handles.socket.as_raw_fd(),
                handles.file.as_raw_fd(),
                offset,
                count,
            );
            if let Some(driver) = driver.upgrade() {
                driver.finish_sendfile(id, step);
            }
        });
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn finish_sendfile(self: &Arc<Self>, id: u64, step: SendfileStep) {
        let mut st = self.state();
        let Some(transfer) = st.sendfile.as_mut().filter(|transfer| transfer.id == id) else {
            return;
        };
        transfer.in_flight = false;
        transfer.offset += step.bytes;
        transfer.remaining -= step.bytes;
        transfer.sent += step.bytes;
        let result = match step.result {
            Ok(SendfileStatus::Eof) => Some(Ok(transfer.sent)),
            Ok(_) if transfer.remaining == 0 => Some(Ok(transfer.sent)),
            Ok(_) => None,
            Err(error) => Some(Err(inet_sendfile::error_reason(&error, transfer.sent))),
        };
        if let Some(result) = result {
            if let Ok(sent) = result {
                st.send_stat.add(sent as usize);
            }
            let transfer = st.sendfile.take().expect("completed sendfile");
            transfer.reply(self.port, result);
            self.pump_write(&mut st);
        }
        if let Err(error) = self.schedule_write(&mut st) {
            self.fail_write(&mut st, error);
        }
    }

    fn set_option(&self, st: &mut State, b: &mut Bytes<'_>) -> Result<()> {
        let key = b.byte()?;
        let value = b.u32()?;
        match key {
            ACTIVE => {
                st.opts.active = match value {
                    0 => Active::No,
                    1 => Active::Yes,
                    2 => Active::Once,
                    3 => {
                        let next = i16::from_be_bytes(b.fixed()?);
                        let old = if let Active::Count(n) = st.opts.active {
                            n
                        } else {
                            0
                        };
                        let n = next.checked_add(old).ok_or("einval")?;
                        if n <= 0 {
                            self.passive(st.owner);
                            Active::No
                        } else {
                            Active::Count(n)
                        }
                    }
                    _ => return Err("einval"),
                }
            }
            MODE if value <= 1 => st.opts.binary = value == 1,
            PACKET if matches!(value, 0..=3 | 8 | 10 | 11 | 13 | 14) => {
                st.opts.packet = value;
                st.http_headers = matches!(value, 11 | 14);
            }
            MODE | PACKET => return Err("einval"),
            LINGER => {
                let linger = (value, b.u32()?);
                if let Some(fd) = &st.fd {
                    socket_result(fd.set_linger(linger.0 != 0, linger.1 as i32))?;
                }
                st.opts.linger = linger;
            }
            key if kernel_opt(key).is_some() || local_opt(key).is_some() => {
                if st.family == 5
                    && kernel_opt(key).is_some_and(|(lvl, _)| lvl != libc::SOL_SOCKET)
                {
                    return Ok(());
                }
                if let Some(fd) = &st.fd {
                    apply_opt(fd, key, value)?;
                }
                st.opts.numeric.insert(key, value);
                if key == 7 && self.protocol == Protocol::Udp {
                    let capped = value.min(65536);
                    let cur = st.opts.numeric.get(&20).copied().unwrap_or(8192);
                    if capped > cur {
                        st.opts.numeric.insert(20, capped);
                    }
                }
            }
            _ => return Err("einval"),
        }
        Ok(())
    }
}

impl State {
    fn fd(&self) -> Result<&SocketFd> {
        self.fd.as_ref().ok_or("exbadport")
    }

    fn can_read(&self, proto: Protocol) -> bool {
        self.phase == Phase::Connected || (self.phase == Phase::Bound && proto == Protocol::Udp)
    }

    fn packet(&self) -> Ty {
        match self.opts.packet {
            1 => Ty::P1,
            2 => Ty::P2,
            3 => Ty::P4,
            8 => Ty::Line,
            10 | 11 | 13 | 14 => Ty::Http {
                headers: self.http_headers,
                bin: self.opts.packet >= 13,
            },
            _ => Ty::Raw,
        }
    }

    fn needs_write(&self) -> bool {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = &self.sendfile {
            return !transfer.in_flight;
        }
        self.connecting.is_some() || !self.out.is_empty()
    }

    fn sending_file(&self) -> bool {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        return self.sendfile.is_some();
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        false
    }

    fn pop_write(&mut self) -> Option<Write> {
        let write = self.out.pop_front()?;
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = &mut self.sendfile {
            transfer.preceding_writes -= 1;
        }
        Some(write)
    }

    fn write_size(&self) -> u32 {
        let bytes = self.out.iter().fold(0u32, |total, p| {
            total.saturating_add((p.data.len() - p.sent).min(u32::MAX as usize) as u32)
        });
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = &self.sendfile {
            return bytes.saturating_add(transfer.remaining.min(u64::from(u32::MAX)) as u32);
        }
        bytes
    }

    fn stats(&self, keys: &[u8], out: &mut Vec<u8>) -> Result<()> {
        for &key in keys {
            out.push(key);
            let value = match key {
                1 => self.recv_stat.count,
                2 => self.recv_stat.max,
                3 => self.recv_stat.average(),
                4 => 0,
                5 => self.send_stat.count,
                6 => self.send_stat.max,
                7 => self.send_stat.average(),
                8 => self.write_size(),
                9 | 10 => {
                    let bytes = if key == 9 {
                        self.recv_stat.bytes
                    } else {
                        self.send_stat.bytes
                    };
                    out.extend(bytes.to_be_bytes());
                    continue;
                }
                _ => return Err("einval"),
            };
            out.extend(value.to_be_bytes());
        }
        Ok(())
    }

    fn option(&self, proto: Protocol, key: u8, out: &mut Vec<u8>) -> Result<()> {
        let value = match key {
            LINGER => self.opts.linger.0,
            ACTIVE => match self.opts.active {
                Active::No => 0,
                Active::Yes => 1,
                Active::Once => 2,
                Active::Count(_) => 3,
            },
            MODE => u32::from(self.opts.binary),
            PACKET => self.opts.packet,
            key => {
                if self.family == 5
                    && kernel_opt(key).is_some_and(|(lvl, _)| lvl != libc::SOL_SOCKET)
                {
                    return Ok(());
                }
                if let Some(&value) = self.opts.numeric.get(&key) {
                    value
                } else if key == 20 {
                    if proto == Protocol::Udp { 8192 } else { 1460 }
                } else if let Some(value) = local_opt(key) {
                    value
                } else if let Some((level, option)) = kernel_opt(key) {
                    self.fd
                        .as_ref()
                        .and_then(|fd| fd.get_int(level, option).ok())
                        .unwrap_or(0) as u32
                } else {
                    return Err("einval");
                }
            }
        };
        out.push(key);
        out.extend(value.to_be_bytes());
        if key == LINGER {
            out.extend(self.opts.linger.1.to_be_bytes());
        } else if key == ACTIVE {
            if let Active::Count(n) = self.opts.active {
                out.extend(n.to_be_bytes());
            }
        }
        Ok(())
    }
}

fn error_term<A: TermAlloc + ?Sized>(f: &mut A, reason: &str) -> Eterm {
    heap::make_tuple(f, &[Eterm::ERROR, crate::atom::atom(reason)])
}

fn data_term<A: TermAlloc + ?Sized>(f: &mut A, bytes: &[u8], binary: bool) -> Eterm {
    if binary {
        heap::make_binary(f, bytes)
    } else {
        heap::make_bytelist(f, bytes)
    }
}

fn ip_term<A: TermAlloc + ?Sized>(f: &mut A, address: SocketAddr) -> Eterm {
    let nums: Vec<Eterm> = match address {
        SocketAddr::V4(a) => a.ip().octets().map(|b| Eterm::small(i64::from(b))).into(),
        SocketAddr::V6(a) => a.ip().segments().map(|b| Eterm::small(i64::from(b))).into(),
    };
    heap::make_tuple(f, &nums)
}

enum Payload<'a> {
    Bytes(&'a [u8]),
    OwnedBytes(Vec<u8>),
    Http(&'a [u8], bool),
    Datagram(Address, &'a [u8]),
}

impl Payload<'_> {
    fn tag(&self) -> Eterm {
        match self {
            Self::Bytes(_) | Self::OwnedBytes(_) => crate::atom!("tcp"),
            Self::Http(..) => crate::atom!("http"),
            Self::Datagram(..) => crate::atom!("udp"),
        }
    }

    fn term<A: TermAlloc>(
        self,
        f: &mut A,
        st: &mut State,
        binary: bool,
        active: bool,
    ) -> Eterm {
        match self {
            Self::Bytes(b) => data_term(f, b, binary),
            Self::OwnedBytes(v) => {
                if binary {
                    heap::make_binary_from_vec(f, v)
                } else {
                    // Unreachable via `pump_read` (which only constructs `OwnedBytes` when
                    // `st.opts.binary` is true), kept as a defensive fallback if a future
                    // caller ever passes `OwnedBytes` with `binary == false`.
                    data_term(f, &v, false)
                }
            }
            Self::Http(b, bin) => packet::http_parse(f, b, &mut st.http_headers, bin),
            Self::Datagram(addr, bytes) => {
                let data = data_term(f, bytes, binary);
                if active {
                    return data;
                }
                let mut header = Vec::new();
                address_bytes(&addr, &mut header);
                let fields: Vec<_> = header
                    .into_iter()
                    .map(|b| Eterm::small(i64::from(b)))
                    .collect();
                heap::make_list_with_tail(f, &fields, data)
            }
        }
    }
}

fn socket_result<T>(r: io::Result<T>) -> Result<T> {
    r.map_err(|e| errno(&e))
}

fn apply_opt(fd: &SocketFd, key: u8, value: u32) -> Result<()> {
    if let Some((level, option)) = kernel_opt(key) {
        socket_result(fd.set_int(level, option, value as i32))?;
    }
    Ok(())
}

fn kernel_opt(key: u8) -> Option<(i32, i32)> {
    Some(match key {
        0 => (libc::SOL_SOCKET, libc::SO_REUSEADDR),
        1 => (libc::SOL_SOCKET, libc::SO_KEEPALIVE),
        2 => (libc::SOL_SOCKET, libc::SO_DONTROUTE),
        4 => (libc::SOL_SOCKET, libc::SO_BROADCAST),
        5 => (libc::SOL_SOCKET, libc::SO_OOBINLINE),
        6 => (libc::SOL_SOCKET, libc::SO_SNDBUF),
        7 => (libc::SOL_SOCKET, libc::SO_RCVBUF),
        #[cfg(target_os = "linux")]
        8 => (libc::SOL_SOCKET, libc::SO_PRIORITY),
        9 => (libc::IPPROTO_IP, libc::IP_TOS),
        10 => (libc::IPPROTO_TCP, libc::TCP_NODELAY),
        12 => (libc::IPPROTO_IP, libc::IP_MULTICAST_TTL),
        13 => (libc::IPPROTO_IP, libc::IP_MULTICAST_LOOP),
        16 => (libc::IPPROTO_IPV6, libc::IPV6_V6ONLY),
        17 => (libc::SOL_SOCKET, libc::SO_REUSEPORT),
        41 => (libc::IPPROTO_IPV6, libc::IPV6_TCLASS),
        #[cfg(not(target_os = "openbsd"))]
        43 => (libc::IPPROTO_IP, libc::IP_RECVTOS),
        44 => (libc::IPPROTO_IPV6, libc::IPV6_RECVTCLASS),
        46 => (libc::IPPROTO_IP, libc::IP_TTL),
        #[cfg(not(target_os = "openbsd"))]
        47 => (libc::IPPROTO_IP, libc::IP_RECVTTL),
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        51 => (libc::IPPROTO_TCP, libc::TCP_KEEPCNT),
        #[cfg(target_os = "linux")]
        52 => (libc::IPPROTO_TCP, libc::TCP_KEEPIDLE),
        #[cfg(target_os = "macos")]
        52 => (libc::IPPROTO_TCP, libc::TCP_KEEPALIVE),
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        53 => (libc::IPPROTO_TCP, libc::TCP_KEEPINTVL),
        _ => return None,
    })
}

fn local_opt(key: u8) -> Option<u32> {
    Some(match key {
        #[cfg(any(target_os = "macos", target_os = "openbsd"))]
        8 => 0,
        20 => 1460,
        21 | 28 | 31 | 32 | 35 | 39 | 49 | 50 | 99 => 0,
        25 | 26 => 1,
        27 | 36 => 8192,
        37 => 4096,
        30 => u32::MAX,
        33 => 5,
        40 => 10,
        _ => return None,
    })
}

struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n).ok_or("einval")?;
        self.0 = tail;
        Ok(head)
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N]> {
        self.take(N)?.try_into().map_err(|_| "einval")
    }

    fn byte(&mut self) -> Result<u8> {
        let [byte] = self.fixed()?;
        Ok(byte)
    }

    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_be_bytes(self.fixed()?))
    }

    fn address(&mut self, domain: u8) -> Result<Address> {
        let family = self.byte()?;
        if family == 5 {
            let size = self.byte()?;
            return Ok(Address::Local(self.take(usize::from(size))?.to_vec()));
        }
        let port = u16::from_be_bytes(self.fixed()?);
        let addr = match family {
            1 => SocketAddr::new(Ipv4Addr::from(self.fixed::<4>()?).into(), port),
            2 => SocketAddrV6::new(
                Ipv6Addr::from(self.fixed::<16>()?),
                port,
                self.u32()?,
                self.u32()?,
            )
            .into(),
            3 if domain == 1 => SocketAddr::new(Ipv4Addr::UNSPECIFIED.into(), port),
            3 if domain == 2 => SocketAddr::new(Ipv6Addr::UNSPECIFIED.into(), port),
            4 if domain == 1 => SocketAddr::new(Ipv4Addr::LOCALHOST.into(), port),
            4 if domain == 2 => SocketAddr::new(Ipv6Addr::LOCALHOST.into(), port),
            _ => return Err("eafnosupport"),
        };
        Ok(Address::Ip(addr))
    }
}

fn address_bytes(address: &Address, out: &mut Vec<u8>) {
    match address {
        Address::Ip(SocketAddr::V4(a)) => {
            out.push(1);
            out.extend(a.port().to_be_bytes());
            out.extend(a.ip().octets());
        }
        Address::Ip(SocketAddr::V6(a)) => {
            out.push(2);
            out.extend(a.port().to_be_bytes());
            out.extend(a.ip().octets());
        }
        Address::Local(path) => {
            out.extend([5, path.len() as u8]);
            out.extend_from_slice(path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    #[test]
    fn tcp_sendfile_control_reports_enotsup_for_file_fallback() {
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        let reply = driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + TCP_SENDFILE, &[]);
        assert_eq!(reply, b"\x00enotsup");
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn native_sendfile_preserves_queued_tcp_writes_and_source_position() {
        use std::fs::OpenOptions;
        use std::io::{Read, Seek, SeekFrom, Write as _};
        use std::net::{TcpListener, TcpStream};

        let path = std::env::temp_dir().join(format!(
            "beamrt-sendfile-{}-{}",
            std::process::id(),
            scheduler::new_ref_id()
        ));
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        std::fs::remove_file(path).unwrap();
        const SIZE: usize = 256 * 1024;
        let source = vec![b'f'; SIZE];
        file.write_all(b"skip").unwrap();
        file.write_all(&source).unwrap();
        file.seek(SeekFrom::Start(2)).unwrap();

        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        fd.set_int(libc::SOL_SOCKET, libc::SO_SNDBUF, 4096).unwrap();
        let socket = fd.duplicate_for_sendfile().unwrap();
        let mut file_position = file.try_clone().unwrap();
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        let prefix = vec![b'p'; SIZE];
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            for data in [&prefix[..], b"suffix"] {
                st.out.push_back(Write {
                    who: Eterm::NIL,
                    reference: 0,
                    data: data.to_vec(),
                    sent: 0,
                    stat_len: data.len(),
                    destination: None,
                });
            }
            st.sendfile = Some(Sendfile {
                caller: Eterm::NIL,
                id: scheduler::new_ref_id(),
                handles: Arc::new(SendfileHandles { file, socket }),
                offset: 4,
                remaining: SIZE as u64,
                sent: 0,
                preceding_writes: 1,
                in_flight: false,
            });
            driver.pump_write(&mut st);
            driver.schedule_write(&mut st).unwrap();
        }
        let mut received = vec![0; SIZE * 2 + 6];
        peer.read_exact(&mut received).unwrap();
        assert_eq!(&received[..SIZE], &prefix);
        assert_eq!(&received[SIZE..2 * SIZE], &source);
        assert_eq!(&received[2 * SIZE..], b"suffix");
        assert_eq!(file_position.stream_position().unwrap(), 2);
        driver.close();
    }

    #[test]
    fn send_ref_fast_path_agrees_with_etf_and_checks_the_whole_header() {
        let mut heap = HeapFrag::new();
        let id = 0xfeed_1234_9876_aaaa;
        let term = heap::make_ref(&mut heap, id, 0);
        let bytes = etf::encode(term.0).unwrap();
        assert_eq!(read_local_ref_id(&bytes), Some(id));
        assert_eq!(decode_send_ref(&bytes).unwrap(), id);
        assert!(read_local_ref_id(&bytes[..bytes.len() - 1]).is_none());
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(decode_send_ref(&trailing).is_err());

        let mut mismatched = bytes.clone();
        let name_start = 6;
        mismatched[name_start] = if mismatched[name_start] == b'a' { b'b' } else { b'a' };
        assert!(read_local_ref_id(&mismatched).is_none());

        let words = [7, 9, 11];
        let three_word = crate::term::make_local_ref_words(&mut heap, &words);
        let bytes = etf::encode(three_word.0).unwrap();
        assert!(read_local_ref_id(&bytes).is_none());
        assert_eq!(decode_send_ref(&bytes).unwrap(), 7 | (9 << 32));
    }

    #[test]
    fn active_once_reads_available_raw_bytes_without_arming_readiness() {
        use std::io::Write;
        use std::net::{TcpListener, TcpStream};

        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        let mut readable = libc::pollfd {
            fd: fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        peer.write_all(b"x").unwrap();
        // SAFETY: readable is one initialized pollfd, valid during poll.
        assert_eq!(unsafe { libc::poll(&mut readable, 1, 5000) }, 1);
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
        }

        let reply = driver.control_with_proc(
            Eterm::NIL,
            None,
            CONTROL_MAGIC + SETOPTS,
            &[ACTIVE, 0, 0, 0, 2],
        );
        assert_eq!(reply, [1]);
        let st = driver.state();
        assert!(st.opts.active == Active::No);
        assert!(st.armed[Interest::Read as usize].is_none());
        assert_eq!(st.inbuf.capacity(), 0);
        assert_eq!(st.recv_stat.bytes, 1);
    }

    #[test]
    fn tcp_read_exposes_only_the_received_prefix_and_reports_eof() {
        use std::io::Write;
        use std::mem::MaybeUninit;
        use std::net::{Shutdown, TcpListener, TcpStream};

        let listen = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listen.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listen.accept().unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        let mut buffer = [MaybeUninit::uninit(); 64];
        assert!(fd.recv_into_uninit(&mut buffer).is_err_and(|e| would_block(&e)));

        let wait_readable = || {
            let mut event = libc::pollfd {
                fd: fd.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            // SAFETY: event points to a live, writable pollfd.
            assert_eq!(unsafe { libc::poll(&mut event, 1, 5000) }, 1);
        };
        peer.write_all(b"x").unwrap();
        wait_readable();
        assert_eq!(fd.recv_into_uninit(&mut buffer).unwrap(), b"x");

        peer.shutdown(Shutdown::Write).unwrap();
        wait_readable();
        assert!(fd.recv_into_uninit(&mut buffer).unwrap().is_empty());
    }

    #[test]
    fn short_tcp_write_sends_only_the_unsent_suffix_before_next_frame() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};

        let listen = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listen.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listen.accept().unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();

        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        fd.set_int(libc::SOL_SOCKET, libc::SO_SNDBUF, 4096).unwrap();
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.packet = 3;
        }

        let mut heap = HeapFrag::new();
        let reference = heap::make_ref(&mut heap, 42, 0);
        let reference = etf::encode(reference.0).unwrap();
        let header_length = (reference.len() as u16).to_be_bytes();
        let first = Eterm::small(i64::from(header_length[0]));
        let second = heap::make_binary(&mut heap, &header_length[1..]);
        let ref_first = heap::make_binary(&mut heap, &reference[..3]);
        let ref_rest = heap::make_binary(&mut heap, &reference[3..]);
        let large = vec![b'x'; 512 * 1024];
        let body = heap::make_binary(&mut heap, &large);
        let inner = heap::make_list(&mut heap, &[ref_first, ref_rest, body]);
        let command = heap::make_list(&mut heap, &[first, second, inner]);
        assert!(driver
            .command_with_proc(Eterm::NIL, None, command, false)
            .unwrap());
        {
            let st = driver.state();
            let first = st.out.front().expect("the receiver has not read any data");
            assert_eq!(first.stat_len, large.len() + 4);
            assert!(first.data.len() < first.stat_len);
        }

        let tail = heap::make_binary(&mut heap, b"tail");
        let command = heap::make_list(&mut heap, &[first, second, ref_first, ref_rest, tail]);
        assert!(driver
            .command_with_proc(Eterm::NIL, None, command, false)
            .unwrap());

        let mut wire = vec![0; large.len() + 12];
        peer.read_exact(&mut wire).unwrap();
        assert_eq!(&wire[..4], &(large.len() as u32).to_be_bytes());
        assert_eq!(&wire[4..4 + large.len()], &large);
        assert_eq!(&wire[4 + large.len()..], b"\0\0\0\x04tail");
        let st = driver.state();
        assert_eq!(st.send_stat.count, 2);
        assert_eq!(st.send_stat.bytes, wire.len() as u64);
    }

    #[test]
    fn cancelled_callback_cannot_consume_the_rearmed_interest() {
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        let slot = Interest::Write as usize;
        driver.state().armed[slot] = Some(2);
        driver.ready(Interest::Write, 1);
        assert_eq!(driver.state().armed[slot], Some(2));
        driver.ready(Interest::Write, 2);
        assert_eq!(driver.state().armed[slot], None);
    }

    #[test]
    fn fdopen_ignorefd_and_unix_getopts_behave_like_otp() {
        use std::net::{TcpListener, TcpStream, UdpSocket};

        let listen = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listen.local_addr().unwrap()).unwrap();
        let _peer = listen.accept().unwrap();
        let dup_fd = unsafe { libc::fcntl(client.as_raw_fd(), libc::F_DUPFD_CLOEXEC, 0) };
        assert!(dup_fd >= 0);

        // [P1-1] FDOPEN + IGNOREFD must still close its private dup_fd on close(),
        // while keeping the caller's original raw fd open.
        let driver1 = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        let mut payload = vec![1u8, Protocol::Tcp.kind() as u8];
        payload.extend(dup_fd.to_be_bytes());
        payload.extend(1u32.to_be_bytes());
        assert_eq!(
            driver1.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + FDOPEN, &payload),
            [1]
        );
        assert!(driver1.state().phase == Phase::Connected);
        let private_fd = driver1.state().fd.as_ref().unwrap().as_raw_fd();
        assert_ne!(private_fd, dup_fd);
        assert_eq!(
            driver1.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + IGNOREFD, &[1]),
            [1]
        );
        #[cfg(target_os = "linux")]
        let st_before = {
            let mut st: libc::stat = unsafe { std::mem::zeroed() };
            assert_eq!(unsafe { libc::fstat(private_fd, &mut st) }, 0);
            st
        };
        #[cfg(not(target_os = "linux"))]
        let addr_before = {
            let mut addr: libc::sockaddr_in = unsafe { std::mem::zeroed() };
            let mut len = std::mem::size_of::<libc::sockaddr_in>() as libc::socklen_t;
            assert_eq!(
                unsafe { libc::getsockname(private_fd, (&raw mut addr).cast(), &mut len) },
                0
            );
            (addr.sin_family, addr.sin_port, addr.sin_addr.s_addr)
        };
        driver1.close();
        // Parallel tests in the same process may immediately reuse the closed integer fd
        // number, but `dup_fd` keeps the original socket alive so neither its Linux inode
        // `(st_dev, st_ino)` nor its bound local TCP endpoint can be reused while `dup_fd`
        // remains open. (macOS/BSD `fstat` returns `st_dev = st_ino = 0` for inet sockets,
        // so non-Linux verifies via `getsockname` instead.)
        #[cfg(target_os = "linux")]
        {
            let mut st_after: libc::stat = unsafe { std::mem::zeroed() };
            let still_same_socket = unsafe { libc::fstat(private_fd, &mut st_after) } == 0
                && (st_after.st_dev, st_after.st_ino) == (st_before.st_dev, st_before.st_ino);
            assert!(
                !still_same_socket,
                "driver1.close() must close private_fd={private_fd}"
            );
        }
        #[cfg(not(target_os = "linux"))]
        {
            let mut addr_after: libc::sockaddr_in = unsafe { std::mem::zeroed() };
            let mut len = std::mem::size_of::<libc::sockaddr_in>() as libc::socklen_t;
            let still_same_socket = unsafe {
                libc::getsockname(private_fd, (&raw mut addr_after).cast(), &mut len)
            } == 0
                && (addr_after.sin_family, addr_after.sin_port, addr_after.sin_addr.s_addr)
                    == addr_before;
            assert!(
                !still_same_socket,
                "driver1.close() must close private_fd={private_fd}"
            );
        }
        assert_ne!(unsafe { libc::fcntl(dup_fd, libc::F_GETFD) }, -1);

        // [P1-1] FDOPEN rejects mismatched SO_TYPE (UDP fd passed to TCP driver).
        let udp = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let mut bad_payload = vec![1u8, Protocol::Tcp.kind() as u8];
        bad_payload.extend(udp.as_raw_fd().to_be_bytes());
        bad_payload.extend(1u32.to_be_bytes());
        let bad_driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        assert_eq!(
            bad_driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + FDOPEN, &bad_payload),
            b"\x00einval"
        );
        bad_driver.close();

        // [P1-1] OPEN + IGNOREFD(1) + close() relinquishes the opened fd without closing it.
        let owned_driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        assert_eq!(
            owned_driver.control_with_proc(
                Eterm::NIL,
                None,
                CONTROL_MAGIC + OPEN,
                &[1, Protocol::Tcp.kind() as u8, 1],
            ),
            [1]
        );
        let opened_fd = owned_driver.state().fd.as_ref().unwrap().as_raw_fd();
        assert_eq!(
            owned_driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + IGNOREFD, &[1]),
            [1]
        );
        owned_driver.close();
        assert_ne!(unsafe { libc::fcntl(opened_fd, libc::F_GETFD) }, -1);
        unsafe {
            libc::close(opened_fd);
            libc::close(dup_fd);
        }

        // [P1-3] AF_UNIX SETOPTS/GETOPTS ignores TCP_NODELAY (10) both before and after OPEN.
        let unix_driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        assert_eq!(
            unix_driver.control_with_proc(
                Eterm::NIL,
                None,
                CONTROL_MAGIC + SETOPTS,
                &[10, 0, 0, 0, 1],
            ),
            [1]
        );
        assert_eq!(
            unix_driver.control_with_proc(
                Eterm::NIL,
                None,
                CONTROL_MAGIC + OPEN,
                &[5, Protocol::Tcp.kind() as u8, 0],
            ),
            [1]
        );
        assert_eq!(
            unix_driver.control_with_proc(
                Eterm::NIL,
                None,
                CONTROL_MAGIC + SETOPTS,
                &[10, 0, 0, 0, 1],
            ),
            [1]
        );
        let opts_reply =
            unix_driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + GETOPTS, &[10, 1]);
        assert_eq!(opts_reply.len(), 6);
        assert_eq!(opts_reply[0], 1);
        assert_eq!(opts_reply[1], 1);
        unix_driver.close();
    }

    #[test]
    fn epipe_on_tcp_write_preserves_half_closed_read_channel() {
        use std::net::{Shutdown, TcpListener, TcpStream};

        let listen = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listen.local_addr().unwrap()).unwrap();
        let (peer, _) = listen.accept().unwrap();
        // Shut down our own write side so send() returns EPIPE while read half remains open.
        client.shutdown(Shutdown::Write).unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.out.push_back(Write {
                who: Eterm::NIL,
                reference: 0,
                data: b"ping".to_vec(),
                sent: 0,
                stat_len: 4,
                destination: None,
            });
            driver.pump_write(&mut st);
            assert!(!st.eof, "EPIPE must not kill half-closed read channel");
            assert!(st.out.is_empty());
        }
        drop(peer);
        driver.close();
    }

    #[test]
    fn active_http_bin_multi_frame_updates_header_state_per_frame() {
        use std::io::Write;
        use std::net::{TcpListener, TcpStream};

        let owner = scheduler::TestProcGuard::register(990_101);
        let port = Eterm::from_port(990_101);
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();

        // Single TCP write containing:
        // 1) request line (headers: false -> true)
        // 2) folded Host header (obs-fold requires headers == true)
        // 3) empty line -> http_eoh (headers: true -> false)
        // 4) pipelined second request line at buffer tail (must not stall as More)
        let wire = b"GET / HTTP/1.1\r\nHost: a\r\n b\r\n\r\nGET /next HTTP/1.1\r\n";
        peer.write_all(wire).unwrap();
        let mut readable = libc::pollfd {
            fd: fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        assert_eq!(unsafe { libc::poll(&mut readable, 1, 5000) }, 1);

        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.active = Active::Yes;
            st.opts.packet = 13; // http_bin
            st.opts.binary = true;
            driver.pump_read(&mut st, None);
            assert!(
                st.inbuf.is_empty(),
                "all 4 HTTP frames (incl. trailing pipelined request) must be consumed"
            );
            assert!(
                st.http_headers,
                "second request line must flip http_headers back to true"
            );
        }

        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let mut frames = Vec::new();
        while let Some(msg) = p.mbox.peek() {
            let elems = msg.tuple_elems();
            assert_eq!(elems.len(), 3);
            assert_eq!(elems[0], crate::atom!("http"));
            assert_eq!(elems[1], port);
            frames.push(elems[2]);
            let _ = p.mbox.remove();
        }
        assert_eq!(frames.len(), 4, "expected request, folded header, eoh, 2nd request");

        // Frame 1: {http_request, 'GET', {abs_path, <<"/">>}, {1, 1}}
        let f0 = frames[0].tuple_elems();
        assert_eq!(f0[0], crate::atom!("http_request"));
        assert_eq!(f0[1], crate::atom!("GET"));
        assert_eq!(crate::binary::as_bytes(f0[2].tuple_elems()[1]), Some(&b"/"[..]));

        // Frame 2: {http_header, _, 'Host', _, <<"a\r\n b">>} (folded header)
        let f1 = frames[1].tuple_elems();
        assert_eq!(f1[0], crate::atom!("http_header"));
        assert_eq!(f1[2], crate::atom!("Host"));
        let host_val = crate::binary::as_bytes(f1[4]).expect("binary header value");
        assert!(
            host_val.starts_with(b"a") && host_val.ends_with(b"b"),
            "folded header value mismatch: {:?}",
            String::from_utf8_lossy(host_val)
        );

        // Frame 3: http_eoh
        assert_eq!(frames[2], crate::atom!("http_eoh"));

        // Frame 4: {http_request, 'GET', {abs_path, <<"/next">>}, {1, 1}}
        let f3 = frames[3].tuple_elems();
        assert_eq!(f3[0], crate::atom!("http_request"));
        assert_eq!(f3[1], crate::atom!("GET"));
        assert_eq!(
            crate::binary::as_bytes(f3[2].tuple_elems()[1]),
            Some(&b"/next"[..])
        );

        drop(peer);
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_active_true_persistent_read_delivers_data_and_disarms_on_eof() {
        use std::io::Write;
        use std::net::{Shutdown, TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_310);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let raw_fd = fd.as_raw_fd();
        let port = Eterm::from_port(990_310);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
            driver.schedule_read(&mut st).unwrap();
        }
        assert!(io_poller::for_fd(raw_fd).unwrap().has_entry(raw_fd));

        // Deliver two separate writes through the real epoll_wait -> ready_persistent path.
        peer.write_all(b"ping1").unwrap();
        peer.flush().unwrap();
        let wait_msg = |expected_tag: Eterm| -> Vec<Eterm> {
            let deadline = Instant::now() + Duration::from_secs(2);
            let p = unsafe { owner.cell.proc_mut() };
            loop {
                scheduler::fetch_signals(p);
                if let Some(msg) = p.mbox.peek() {
                    let elems = msg.tuple_elems().to_vec();
                    let _ = p.mbox.remove();
                    assert_eq!(elems[0], expected_tag);
                    return elems;
                }
                assert!(Instant::now() < deadline, "timed out waiting for message");
                std::thread::sleep(Duration::from_millis(2));
            }
        };

        let m1 = wait_msg(crate::atom!("tcp"));
        assert_eq!(crate::binary::as_bytes(m1[2]), Some(&b"ping1"[..]));
        assert!(io_poller::for_fd(raw_fd).unwrap().has_entry(raw_fd));

        peer.write_all(b"ping2").unwrap();
        peer.flush().unwrap();
        let m2 = wait_msg(crate::atom!("tcp"));
        assert_eq!(crate::binary::as_bytes(m2[2]), Some(&b"ping2"[..]));

        // Close peer (EOF): ready_persistent must deliver tcp_closed and remove the epoll entry.
        peer.shutdown(Shutdown::Both).unwrap();
        drop(peer);
        let closed = wait_msg(crate::atom!("tcp_closed"));
        assert_eq!(closed[1], port);

        let deadline = Instant::now() + Duration::from_secs(2);
        while io_poller::for_fd(raw_fd).unwrap().has_entry(raw_fd) {
            assert!(
                Instant::now() < deadline,
                "persistent epoll entry was not removed after EOF"
            );
            std::thread::sleep(Duration::from_millis(2));
        }
        {
            let st = driver.state();
            assert!(st.eof);
            assert!(st.armed[Interest::Read as usize].is_none());
        }
        driver.close();
    }

    #[test]
    fn pump_write_tcp_batches_multiple_writes_and_preserves_order() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};
        use std::time::Duration;

        let owner = crate::scheduler::TestProcGuard::register(990_311);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_311);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        let mut expected = Vec::new();
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            // Queue 20 writes (> WRITEV_BATCH_MAX = 16) plus a 0-byte write in the middle.
            for i in 0..20u64 {
                let data = if i == 10 {
                    Vec::new()
                } else {
                    format!("frame-{i:02}-payload;").into_bytes()
                };
                let stat_len = data.len();
                expected.extend_from_slice(&data);
                st.out.push_back(Write {
                    who: owner.pid(),
                    reference: 700 + i,
                    data,
                    sent: 0,
                    stat_len,
                    destination: None,
                });
            }
            driver.pump_write(&mut st);
            assert!(st.out.is_empty(), "all 20 queued writes should flush");
            assert_eq!(st.send_stat.bytes as usize, expected.len());
        }

        let mut received = vec![0u8; expected.len()];
        peer.read_exact(&mut received).unwrap();
        assert_eq!(received, expected);

        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let mut replies = 0usize;
        while let Some(msg) = p.mbox.peek() {
            let elems = msg.tuple_elems();
            assert_eq!(elems[0], crate::atom!("inet_reply"));
            assert_eq!(elems[1], port);
            assert_eq!(elems[2], Eterm::OK);
            let _ = p.mbox.remove();
            replies += 1;
        }
        assert_eq!(replies, 20, "each queued write must emit an inet_reply");
        driver.close();
    }

    #[test]
    fn pump_read_drains_multi_chunk_raw_stream_in_order() {
        use std::io::Write as _;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_312);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_312);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
        }

        let payload: Vec<u8> = (0..(80 * 1024)).map(|i| (i % 251) as u8).collect();
        peer.write_all(&payload).unwrap();
        peer.flush().unwrap();

        // Wait until all 80 KiB are queued in the kernel recv buffer, then verify a SINGLE
        // `pump_read` invocation drains all 3 chunks (32 KiB + 32 KiB + 16 KiB) in order.
        let deadline = Instant::now() + Duration::from_secs(2);
        let raw_fd = server.as_raw_fd();
        loop {
            let mut avail: libc::c_int = 0;
            let rc = unsafe { libc::ioctl(raw_fd, libc::FIONREAD, &mut avail) };
            if rc == 0 && (avail as usize) >= payload.len() {
                break;
            }
            assert!(Instant::now() < deadline, "timed out waiting for FIONREAD");
            std::thread::sleep(Duration::from_millis(1));
        }

        {
            let mut st = driver.state();
            driver.pump_read(&mut st, None);
        }

        let mut collected = Vec::with_capacity(payload.len());
        let mut msg_count = 0usize;
        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        while let Some(msg) = p.mbox.peek() {
            let elems = msg.tuple_elems();
            assert_eq!(elems[0], crate::atom!("tcp"));
            assert_eq!(elems[1], port);
            collected.extend_from_slice(crate::binary::as_bytes(elems[2]).unwrap());
            let _ = p.mbox.remove();
            msg_count += 1;
        }
        assert_eq!(collected, payload);
        assert!(
            msg_count >= 3,
            "single pump_read should drain multiple 32 KiB chunks, got {msg_count} messages"
        );
        driver.close();
    }

    #[test]
    fn pump_read_active_once_and_count_stop_after_exact_chunk() {
        use std::io::Write as _;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_313);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_313);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        let payload: Vec<u8> = (0..(96 * 1024)).map(|i| (i % 241) as u8).collect();
        let peer_payload = payload.clone();
        let writer = std::thread::spawn(move || {
            peer.write_all(&peer_payload).unwrap();
            peer.flush().unwrap();
            peer
        });

        let raw_fd = server.as_raw_fd();
        let wait_avail = |min_bytes: usize| {
            let deadline = Instant::now() + Duration::from_secs(2);
            loop {
                let mut avail: libc::c_int = 0;
                let rc = unsafe { libc::ioctl(raw_fd, libc::FIONREAD, &mut avail) };
                if rc == 0 && (avail as usize) >= min_bytes {
                    break;
                }
                assert!(
                    Instant::now() < deadline,
                    "timed out waiting for {min_bytes} bytes in FIONREAD (got {avail})"
                );
                std::thread::sleep(Duration::from_millis(1));
            }
        };

        // 1. Active::Once must stop after exactly one 32 KiB chunk even with >32 KiB buffered.
        wait_avail(32768 + 1024);
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Once;
            driver.pump_read(&mut st, None);
            assert!(st.opts.active == Active::No);
        }
        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let first = p.mbox.peek().expect("first 32 KiB chunk");
        let elems = first.tuple_elems();
        assert_eq!(elems[0], crate::atom!("tcp"));
        assert_eq!(
            crate::binary::as_bytes(elems[2]).unwrap(),
            &payload[..32768]
        );
        let _ = p.mbox.remove();
        assert!(
            p.mbox.peek().is_none(),
            "Active::Once must not deliver more than one chunk"
        );

        // 2. Active::Count(1) must deliver exactly one more 32 KiB chunk + tcp_passive,
        // leaving the remaining data unread in the kernel buffer.
        wait_avail(32768 + 1024);
        {
            let mut st = driver.state();
            st.opts.active = Active::Count(1);
            driver.pump_read(&mut st, None);
            assert!(st.opts.active == Active::No);
        }
        scheduler::fetch_signals(p);
        let second = p.mbox.peek().expect("second 32 KiB chunk");
        let elems = second.tuple_elems();
        assert_eq!(elems[0], crate::atom!("tcp"));
        assert_eq!(
            crate::binary::as_bytes(elems[2]).unwrap(),
            &payload[32768..65536]
        );
        let _ = p.mbox.remove();
        let passive = p.mbox.peek().expect("tcp_passive after Count(1)");
        assert_eq!(passive.tuple_elems()[0], crate::atom!("tcp_passive"));
        let _ = p.mbox.remove();
        assert!(
            p.mbox.peek().is_none(),
            "Active::Count(1) must not read the remaining chunk"
        );
        driver.close();
        let _ = writer.join();
    }

    #[test]
    fn pump_write_tcp_advances_across_partial_short_write() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_314);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        // Constrain SO_SNDBUF on server and SO_RCVBUF on peer so a 256 KiB burst forces a
        // partial/EAGAIN short write reliably on both Linux and macOS.
        let buf_sz: libc::c_int = 16384;
        unsafe {
            libc::setsockopt(
                server.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_SNDBUF,
                (&buf_sz as *const libc::c_int).cast(),
                std::mem::size_of::<libc::c_int>() as libc::socklen_t,
            );
            libc::setsockopt(
                peer.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_RCVBUF,
                (&buf_sz as *const libc::c_int).cast(),
                std::mem::size_of::<libc::c_int>() as libc::socklen_t,
            );
        }

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_314);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        let mut expected = Vec::new();
        let n_writes = 64u64;
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            for i in 0..n_writes {
                let mut data = vec![((i * 17 + 3) % 251) as u8; 4096];
                data[0] = i as u8;
                data[4095] = (i ^ 0xA5) as u8;
                expected.extend_from_slice(&data);
                st.out.push_back(Write {
                    who: owner.pid(),
                    reference: 900 + i,
                    data,
                    sent: 0,
                    stat_len: 4096,
                    destination: None,
                });
            }
            driver.pump_write(&mut st);
            assert!(
                !st.out.is_empty(),
                "constrained SO_SNDBUF should leave unsent writes after first pump"
            );
            assert!(
                st.out.len() < n_writes as usize || st.out.front().is_some_and(|w| w.sent > 0),
                "first pump should make partial forward progress"
            );
        }

        let total_len = expected.len();
        let reader = std::thread::spawn(move || {
            let mut buf = vec![0u8; total_len];
            peer.read_exact(&mut buf).unwrap();
            buf
        });

        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            let mut st = driver.state();
            driver.pump_write(&mut st);
            if st.out.is_empty() {
                assert_eq!(st.send_stat.bytes as usize, total_len);
                break;
            }
            drop(st);
            assert!(Instant::now() < deadline, "timed out flushing remaining writes");
            std::thread::sleep(Duration::from_millis(1));
        }

        let received = reader.join().unwrap();
        assert_eq!(received, expected);

        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let mut replies = 0usize;
        while let Some(msg) = p.mbox.peek() {
            let elems = msg.tuple_elems();
            assert_eq!(elems[0], crate::atom!("inet_reply"));
            assert_eq!(elems[1], port);
            assert_eq!(elems[2], Eterm::OK);
            let _ = p.mbox.remove();
            replies += 1;
        }
        assert_eq!(replies, n_writes as usize);
        driver.close();
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn pump_write_tcp_respects_sendfile_preceding_writes_barrier() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};
        use std::time::Duration;

        let owner = crate::scheduler::TestProcGuard::register(990_315);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_315);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        let dev_null = std::fs::File::open("/dev/null").unwrap();
        let dup_sock: std::os::fd::OwnedFd = server.try_clone().unwrap().into();

        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            for i in 0..4u64 {
                let data = format!("pkt-{i};").into_bytes();
                let stat_len = data.len();
                st.out.push_back(Write {
                    who: owner.pid(),
                    reference: 1100 + i,
                    data,
                    sent: 0,
                    stat_len,
                    destination: None,
                });
            }
            // Mark sendfile as in_flight so dispatch_sendfile is a no-op once the 2 preceding
            // writes finish; writes 2 and 3 MUST stay queued behind the sendfile barrier.
            st.sendfile = Some(Sendfile {
                caller: owner.pid(),
                id: 1,
                handles: Arc::new(SendfileHandles {
                    file: dev_null,
                    socket: dup_sock,
                }),
                offset: 0,
                remaining: 16,
                sent: 0,
                preceding_writes: 2,
                in_flight: true,
            });
            driver.pump_write(&mut st);
            assert_eq!(st.out.len(), 2, "writes after sendfile barrier must not flush");
            assert_eq!(
                st.sendfile.as_ref().unwrap().preceding_writes,
                0,
                "preceding_writes must decrement to 0"
            );
            assert_eq!(st.out[0].data, b"pkt-2;");
            assert_eq!(st.out[1].data, b"pkt-3;");
            // Clear sendfile before close so it doesn't emit an unexpected reply.
            st.sendfile = None;
        }

        let mut received = vec![0u8; b"pkt-0;pkt-1;".len()];
        peer.read_exact(&mut received).unwrap();
        assert_eq!(&received, b"pkt-0;pkt-1;");
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_duplex_persistent_write_eagain_drains_and_stops_spinning() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_316);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let buf_sz: libc::c_int = 16384;
        unsafe {
            libc::setsockopt(
                server.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_SNDBUF,
                (&buf_sz as *const libc::c_int).cast(),
                std::mem::size_of::<libc::c_int>() as libc::socklen_t,
            );
            libc::setsockopt(
                peer.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_RCVBUF,
                (&buf_sz as *const libc::c_int).cast(),
                std::mem::size_of::<libc::c_int>() as libc::socklen_t,
            );
        }

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let raw_fd = fd.as_raw_fd();
        let port = Eterm::from_port(990_316);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        let n_writes = 64u64;
        let total_len = (n_writes as usize) * 4096;
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
            driver.schedule_read(&mut st).unwrap();
            for i in 0..n_writes {
                let data = vec![(i % 251) as u8; 4096];
                st.out.push_back(Write {
                    who: owner.pid(),
                    reference: 1200 + i,
                    data,
                    sent: 0,
                    stat_len: 4096,
                    destination: None,
                });
            }
            driver.pump_write(&mut st);
            assert!(
                !st.out.is_empty(),
                "constrained buffers must force EAGAIN with unsent writes"
            );
            driver.schedule_write(&mut st).unwrap();
        }

        let poller = io_poller::for_fd(raw_fd).unwrap();
        let reader = std::thread::spawn(move || {
            let mut buf = vec![0u8; total_len];
            peer.read_exact(&mut buf).unwrap();
            peer
        });

        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            let empty = driver.state().out.is_empty();
            if empty {
                break;
            }
            assert!(Instant::now() < deadline, "timed out draining via epoll_wait");
            std::thread::sleep(Duration::from_millis(2));
        }
        let _peer = reader.join().unwrap();

        // Once drained, Write must be disarmed while Read remains persistently armed.
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            if poller.entry_snapshot(raw_fd) == Some((1 << (Interest::Read as u8), true)) {
                break;
            }
            assert!(
                Instant::now() < deadline,
                "expected persistent Read-only after write drain, got {:?}",
                poller.entry_snapshot(raw_fd)
            );
            std::thread::sleep(Duration::from_millis(1));
        }

        // Verify zero busy-spinning on epoll_wait for this fd after draining.
        let w0 = poller.entry_wakeups(raw_fd);
        std::thread::sleep(Duration::from_millis(30));
        let w1 = poller.entry_wakeups(raw_fd);
        assert_eq!(
            w0, w1,
            "poller spun on raw_fd after duplex write drain: wakeups {w0} -> {w1}"
        );
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_duplex_peer_half_close_eof_with_pending_write_converges_without_spin() {
        use std::io::Read;
        use std::net::{Shutdown, TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_317);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let buf_sz: libc::c_int = 16384;
        unsafe {
            libc::setsockopt(
                server.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_SNDBUF,
                (&buf_sz as *const libc::c_int).cast(),
                std::mem::size_of::<libc::c_int>() as libc::socklen_t,
            );
            libc::setsockopt(
                peer.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_RCVBUF,
                (&buf_sz as *const libc::c_int).cast(),
                std::mem::size_of::<libc::c_int>() as libc::socklen_t,
            );
        }

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let raw_fd = fd.as_raw_fd();
        let port = Eterm::from_port(990_317);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        let n_writes = 64u64;
        let total_len = (n_writes as usize) * 4096;
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
            driver.schedule_read(&mut st).unwrap();
            for i in 0..n_writes {
                let data = vec![(i % 251) as u8; 4096];
                st.out.push_back(Write {
                    who: owner.pid(),
                    reference: 1300 + i,
                    data,
                    sent: 0,
                    stat_len: 4096,
                    destination: None,
                });
            }
            driver.pump_write(&mut st);
            assert!(!st.out.is_empty());
            driver.schedule_write(&mut st).unwrap();
        }

        // Peer half-closes its write side (FIN -> server gets Read EOF) while not reading yet.
        peer.shutdown(Shutdown::Write).unwrap();

        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            if driver.state().eof {
                break;
            }
            assert!(Instant::now() < deadline, "timed out observing Read EOF");
            std::thread::sleep(Duration::from_millis(2));
        }

        // Now peer drains all bytes written by server; pending writes must finish cleanly and
        // remove the epoll registration without spinning.
        let reader = std::thread::spawn(move || {
            let mut buf = vec![0u8; total_len];
            peer.read_exact(&mut buf).unwrap();
            peer
        });
        let _peer = reader.join().unwrap();

        let poller = io_poller::for_fd(raw_fd).unwrap();
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            let disarmed = poller
                .entry_snapshot(raw_fd)
                .is_none_or(|(mask, armed)| mask == 0 && !armed);
            if driver.state().out.is_empty() && disarmed {
                break;
            }
            assert!(
                Instant::now() < deadline,
                "half-close write did not converge: out_len={} snap={:?}",
                driver.state().out.len(),
                poller.entry_snapshot(raw_fd)
            );
            std::thread::sleep(Duration::from_millis(2));
        }

        // Verify zero busy-spinning on epoll_wait for raw_fd after half-close convergence.
        let w0 = poller.entry_wakeups(raw_fd);
        std::thread::sleep(Duration::from_millis(30));
        let w1 = poller.entry_wakeups(raw_fd);
        assert_eq!(
            w0, w1,
            "poller spun on raw_fd after half-close convergence: wakeups {w0} -> {w1}"
        );
        driver.close();
        assert!(!poller.has_entry(raw_fd));
    }

    #[test]
    fn tcp_owned_bytes_recv_supports_inplace_binary_append() {
        // Exercises the `Payload::OwnedBytes` (`RcBinary::from_vec`) path when a raw binary
        // TCP recv delivers a chunk >= 16 KiB and < 32 KiB (leaving spare Vec capacity), then
        // verifies `binary::bs_create` appends in place into the spare capacity while keeping
        // the original received binary immutable.
        let mut frag = heap::HeapFrag::new();
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        let mut st = driver.state();
        let payload_len = 20_000usize;
        let mut vec = Vec::with_capacity(32_768);
        vec.extend((0..payload_len).map(|i| (i % 251) as u8));
        assert!(vec.len() < vec.capacity());

        let recv_bin = Payload::OwnedBytes(vec).term(&mut frag, &mut st, true, true);
        let orig_rc = recv_bin.word(1);
        let orig_bytes = crate::binary::as_bytes(recv_bin).unwrap().to_vec();
        assert_eq!(orig_bytes.len(), payload_len);

        let segs = [
            crate::binary::BsSegment {
                kind: crate::binary::BS_BINARY,
                flags: 0,
                value: recv_bin.0,
                size: crate::atom!("all").0,
                unit: 8,
                _pad: 0,
            },
            crate::binary::BsSegment {
                kind: crate::binary::BS_INTEGER,
                flags: 0,
                value: Eterm::small(0x5A).0,
                size: Eterm::small(8).0,
                unit: 1,
                _pad: 0,
            },
        ];
        let appended = crate::binary::bs_create(&mut frag, &segs).unwrap();
        assert_eq!(
            appended.word(1),
            orig_rc,
            "OwnedBytes RcBinary with spare capacity must append in place"
        );
        assert_eq!(
            crate::binary::as_bytes(recv_bin).unwrap(),
            &orig_bytes[..],
            "original received binary must remain immutable"
        );
        let mut expected = orig_bytes;
        expected.push(0x5A);
        assert_eq!(crate::binary::as_bytes(appended).unwrap(), &expected[..]);
    }

    #[test]
    fn tcp_send_scratch_reuses_and_caps_oversized_buffers() {
        // Clear any leftover TLS buffer on this test thread first.
        TCP_SEND_VEC.with(|cell| cell.borrow_mut().clear());
        TCP_SEND_VEC.with(|cell| cell.borrow_mut().shrink_to_fit());

        let ptr1;
        let cap1;
        {
            let mut s = SendScratch::take_tls();
            s.0.extend_from_slice(&[0xAB; 4096]);
            ptr1 = s.0.as_ptr();
            cap1 = s.0.capacity();
            assert!((4096..=SEND_SCRATCH_MAX_CAP).contains(&cap1));
        }

        // Second borrow must reuse the exact same backing allocation with len == 0.
        {
            let s = SendScratch::take_tls();
            assert!(s.0.is_empty());
            assert_eq!(s.0.capacity(), cap1);
            assert_eq!(s.0.as_ptr(), ptr1);
        }

        // An oversized buffer (> SEND_SCRATCH_MAX_CAP) must be dropped instead of pinned in TLS.
        {
            let mut s = SendScratch::take_tls();
            s.0.resize(SEND_SCRATCH_MAX_CAP + 4096, 0xCD);
            assert!(s.0.capacity() > SEND_SCRATCH_MAX_CAP);
        }
        TCP_SEND_VEC.with(|cell| {
            assert_eq!(
                cell.borrow().capacity(),
                0,
                "oversized SendScratch buffer must not be retained in TLS"
            );
        });
    }

    #[test]
    fn concurrent_tcp_tx_send_distribution_getstat_and_close_preserve_order() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};
        use std::sync::atomic::{AtomicBool, Ordering};

        // Phase 1: concurrent command_with_proc + send_distribution + GETSTAT + SUBSCRIBE
        // must preserve strict 4-byte packet framing with zero torn/interleaved frames.
        const FRAMES_PER_WRITER: usize = 200;
        const PAYLOAD_LEN: usize = 24;
        fn build_send_frame(fill: u8) -> Vec<u8> {
            let (local, creation) = etf::local_node();
            let name = nh::atom_text(local).unwrap().as_bytes();
            let mut hdr = Vec::with_capacity(6 + name.len() + 12);
            hdr.extend_from_slice(&[
                etf::VERSION,
                etf::NEWER_REFERENCE_EXT,
                0,
                2,
                etf::SMALL_ATOM_UTF8_EXT,
                name.len() as u8,
            ]);
            hdr.extend_from_slice(name);
            hdr.extend_from_slice(&creation.to_be_bytes());
            hdr.extend_from_slice(&1u32.to_be_bytes());
            hdr.extend_from_slice(&0u32.to_be_bytes());
            let mut raw = Vec::with_capacity(2 + hdr.len() + PAYLOAD_LEN);
            raw.extend_from_slice(&(hdr.len() as u16).to_be_bytes());
            raw.extend_from_slice(&hdr);
            raw.resize(2 + hdr.len() + PAYLOAD_LEN, fill);
            raw
        }

        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        drop(client);

        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.packet = 3; // 4-byte big-endian length prefix
            st.distribution = Some(DistributionInput {
                receiver: Eterm::NIL,
                incoming: VecDeque::new(),
                closed: false,
            });
        }

        let reader = std::thread::spawn(move || {
            let mut count_a = 0usize;
            let mut count_b = 0usize;
            let mut len_buf = [0u8; 4];
            let mut body = vec![0u8; PAYLOAD_LEN];
            for _ in 0..(FRAMES_PER_WRITER * 2) {
                peer.read_exact(&mut len_buf).unwrap();
                let len = u32::from_be_bytes(len_buf) as usize;
                assert_eq!(len, PAYLOAD_LEN, "corrupted TCP frame length");
                peer.read_exact(&mut body).unwrap();
                if body.iter().all(|&b| b == 0xA1) {
                    count_a += 1;
                } else if body.iter().all(|&b| b == 0xB2) {
                    count_b += 1;
                } else {
                    panic!("torn or interleaved TCP frame payload: {:02x?}", &body[..16]);
                }
            }
            (count_a, count_b)
        });

        let done = Arc::new(AtomicBool::new(false));
        let d_cmd = Arc::clone(&driver);
        let t_cmd = std::thread::spawn(move || {
            let raw = build_send_frame(0xA1);
            let mut frag = heap::HeapFrag::new();
            let (bin, dst) = crate::binary::alloc_heap_binary(&mut frag, raw.len());
            unsafe { std::ptr::copy_nonoverlapping(raw.as_ptr(), dst, raw.len()) };
            for _ in 0..FRAMES_PER_WRITER {
                assert!(d_cmd.command_with_proc(Eterm::NIL, None, bin, false).unwrap());
            }
        });

        let d_dist = Arc::clone(&driver);
        let t_dist = std::thread::spawn(move || {
            for _ in 0..FRAMES_PER_WRITER {
                assert!(d_dist.send_distribution(vec![0xB2; PAYLOAD_LEN]));
            }
        });

        let d_ctl = Arc::clone(&driver);
        let done_ctl = Arc::clone(&done);
        let t_ctl = std::thread::spawn(move || {
            let mut prev_oct = 0u64;
            while !done_ctl.load(Ordering::Relaxed) {
                // GETSTAT: send_oct (key 10, u64) + send_cnt (key 5, u32)
                let rep = d_ctl.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + GETSTAT, &[10, 5]);
                assert_eq!(rep[0], 1, "GETSTAT must succeed");
                assert_eq!(rep.len(), 1 + 9 + 5);
                let send_oct = u64::from_be_bytes(rep[2..10].try_into().unwrap());
                assert!(send_oct >= prev_oct, "send_oct regressed: {send_oct} < {prev_oct}");
                prev_oct = send_oct;

                let sub = d_ctl.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + SUBSCRIBE, &[1]);
                assert_eq!(sub[0], 1, "SUBSCRIBE must succeed");
                std::thread::yield_now();
            }
        });

        t_cmd.join().unwrap();
        t_dist.join().unwrap();
        done.store(true, Ordering::Relaxed);
        t_ctl.join().unwrap();
        let (count_a, count_b) = reader.join().unwrap();
        assert_eq!((count_a, count_b), (FRAMES_PER_WRITER, FRAMES_PER_WRITER));
        driver.close();

        // Phase 2: concurrent command_with_proc + send_distribution + close must not deadlock or panic.
        let listener2 = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let client2 = TcpStream::connect(listener2.local_addr().unwrap()).unwrap();
        let (_peer2, _) = listener2.accept().unwrap();
        let fd2 = SocketFd::from_existing(client2.as_raw_fd(), true).unwrap();
        drop(client2);

        let driver2 = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver2.state();
            st.fd = Some(fd2);
            st.phase = Phase::Connected;
            st.opts.packet = 3;
            st.distribution = Some(DistributionInput {
                receiver: Eterm::NIL,
                incoming: VecDeque::new(),
                closed: false,
            });
        }

        let d2_cmd = Arc::clone(&driver2);
        let t2_cmd = std::thread::spawn(move || {
            let raw = build_send_frame(0xC3);
            let mut frag = heap::HeapFrag::new();
            let (bin, dst) = crate::binary::alloc_heap_binary(&mut frag, raw.len());
            unsafe { std::ptr::copy_nonoverlapping(raw.as_ptr(), dst, raw.len()) };
            for _ in 0..100 {
                let _ = d2_cmd.command_with_proc(Eterm::NIL, None, bin, false);
            }
        });

        let d2_dist = Arc::clone(&driver2);
        let t2_dist = std::thread::spawn(move || {
            for _ in 0..100 {
                let _ = d2_dist.send_distribution(vec![0xD4; PAYLOAD_LEN]);
            }
        });

        std::thread::yield_now();
        driver2.close();
        t2_cmd.join().unwrap();
        t2_dist.join().unwrap();
    }

    #[test]
    fn tcp_tx_stat_merge_saturates_near_u32_max() {
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver.state();
            st.phase = Phase::Connected;
            st.send_stat = Counters {
                count: u32::MAX - 1,
                max: 64,
                bytes: u64::MAX - 10,
            };
        }
        {
            let mut tx = driver.tx_lock.lock().unwrap();
            tx.add(128);
            tx.add(256);
            tx.add(32);
        }
        // GETSTAT must merge tx_lock counters using saturating arithmetic without wrapping.
        let rep = driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + GETSTAT, &[5, 6, 10]);
        assert_eq!(rep[0], 1);
        assert_eq!(rep.len(), 1 + 5 + 5 + 9);
        assert_eq!(u32::from_be_bytes(rep[2..6].try_into().unwrap()), u32::MAX);
        assert_eq!(u32::from_be_bytes(rep[7..11].try_into().unwrap()), 256);
        assert_eq!(u64::from_be_bytes(rep[12..20].try_into().unwrap()), u64::MAX);
        // tx_lock counters must be zeroed after merge (idempotent second flush).
        driver.flush_tx_stat();
        let st = driver.state();
        assert_eq!(st.send_stat.count, u32::MAX);
        assert_eq!(st.send_stat.max, 256);
        assert_eq!(st.send_stat.bytes, u64::MAX);
    }

    #[test]
    fn active_tcp_econnreset_preserves_inet_reply_tcp_error_tcp_closed_order() {
        use std::net::{TcpListener, TcpStream};

        fn build_send_frame(payload: &[u8]) -> Vec<u8> {
            let (local, creation) = etf::local_node();
            let name = nh::atom_text(local).unwrap().as_bytes();
            let mut hdr = Vec::with_capacity(6 + name.len() + 12);
            hdr.extend_from_slice(&[
                etf::VERSION,
                etf::NEWER_REFERENCE_EXT,
                0,
                2,
                etf::SMALL_ATOM_UTF8_EXT,
                name.len() as u8,
            ]);
            hdr.extend_from_slice(name);
            hdr.extend_from_slice(&creation.to_be_bytes());
            hdr.extend_from_slice(&1u32.to_be_bytes());
            hdr.extend_from_slice(&0u32.to_be_bytes());
            let mut raw = Vec::with_capacity(2 + hdr.len() + payload.len());
            raw.extend_from_slice(&(hdr.len() as u16).to_be_bytes());
            raw.extend_from_slice(&hdr);
            raw.extend_from_slice(payload);
            raw
        }

        // Case A: peer resets connection (SO_LINGER(1,0)) + show_econnreset=true + active=true.
        // While TX is in flight (between send_vectored_raw returning ECONNRESET and TX re-acquiring
        // state), simulate `beamrt-io` observing EOF and calling `fail_read("closed", true)`.
        // Owner must receive strictly 3 messages in exact order:
        //   1. {inet_reply, Port, {error, econnreset}}
        //   2. {tcp_error, Port, econnreset}
        //   3. {tcp_closed, Port}
        {
            let owner = scheduler::TestProcGuard::register(990_317);
            let port = Eterm::small(701);
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
            let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (peer, _) = listener.accept().unwrap();

            let peer_fd = SocketFd::from_existing(peer.as_raw_fd(), true).unwrap();
            peer_fd.set_linger(true, 0).unwrap();
            drop(peer_fd);
            drop(peer); // sends RST on loopback

            let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
            let raw_fd = fd.as_raw_fd();
            drop(client);
            let mut pfd = libc::pollfd {
                fd: raw_fd,
                events: libc::POLLIN | libc::POLLERR | libc::POLLHUP,
                revents: 0,
            };
            assert_eq!(unsafe { libc::poll(&mut pfd, 1, 5000) }, 1);

            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            {
                let mut st = driver.state();
                st.fd = Some(fd);
                st.phase = Phase::Connected;
                st.opts.active = Active::Yes;
                st.opts.numeric.insert(39, 1); // show_econnreset = true
            }
            let d_hook = Arc::clone(&driver);
            *driver.tx_after_send_hook.lock().unwrap() = Some(Box::new(move || {
                // Simulates concurrent `beamrt-io` EOF arrival while `tx_in_flight == true`.
                let mut st = d_hook.state();
                d_hook.fail_read(&mut st, "closed", true);
            }));

            let raw = build_send_frame(b"ping");
            let mut frag = heap::HeapFrag::new();
            let (bin, dst) = crate::binary::alloc_heap_binary(&mut frag, raw.len());
            unsafe { std::ptr::copy_nonoverlapping(raw.as_ptr(), dst, raw.len()) };
            assert!(driver.command_with_proc(owner.pid(), None, bin, false).unwrap());

            let p = unsafe { owner.cell.proc_mut() };
            scheduler::fetch_signals(p);
            let mut msgs: Vec<OwnedTerm> = Vec::new();
            while p.mbox.peek().is_some() {
                msgs.push(p.mbox.remove().unwrap());
            }
            assert_eq!(msgs.len(), 3, "expected exactly inet_reply, tcp_error, tcp_closed");
            let m0 = msgs[0].term().tuple_elems();
            assert_eq!(m0[0], crate::atom!("inet_reply"));
            assert_eq!(m0[1], port);
            assert_eq!(m0[2].tuple_elems(), [Eterm::ERROR, crate::atom!("econnreset")]);
            let m1 = msgs[1].term().tuple_elems();
            assert_eq!(m1, [crate::atom!("tcp_error"), port, crate::atom!("econnreset")]);
            let m2 = msgs[2].term().tuple_elems();
            assert_eq!(m2, [crate::atom!("tcp_closed"), port]);
            driver.close();
        }

        // Case B: full immediate send succeeds while RX EOF arrives mid-flight ->
        // Dekker fast-path drain delivers strictly {inet_reply, Port, ok} then {tcp_closed, Port}.
        {
            let owner = scheduler::TestProcGuard::register(990_318);
            let port = Eterm::small(702);
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
            let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (_peer, _) = listener.accept().unwrap();
            let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
            drop(client);

            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            {
                let mut st = driver.state();
                st.fd = Some(fd);
                st.phase = Phase::Connected;
                st.opts.active = Active::Yes;
            }
            let d_hook = Arc::clone(&driver);
            *driver.tx_after_send_hook.lock().unwrap() = Some(Box::new(move || {
                let mut st = d_hook.state();
                d_hook.fail_read(&mut st, "closed", true);
            }));

            let raw = build_send_frame(b"ok!");
            let mut frag = heap::HeapFrag::new();
            let (bin, dst) = crate::binary::alloc_heap_binary(&mut frag, raw.len());
            unsafe { std::ptr::copy_nonoverlapping(raw.as_ptr(), dst, raw.len()) };
            assert!(driver.command_with_proc(owner.pid(), None, bin, false).unwrap());

            let p = unsafe { owner.cell.proc_mut() };
            scheduler::fetch_signals(p);
            let mut msgs: Vec<OwnedTerm> = Vec::new();
            while p.mbox.peek().is_some() {
                msgs.push(p.mbox.remove().unwrap());
            }
            assert_eq!(msgs.len(), 2, "expected exactly inet_reply(ok) then tcp_closed");
            let m0 = msgs[0].term().tuple_elems();
            assert_eq!(&m0[..3], [crate::atom!("inet_reply"), port, Eterm::OK]);
            assert_eq!(msgs[1].term().tuple_elems(), [crate::atom!("tcp_closed"), port]);
            driver.close();
        }

        // Case C: `emsgsize` deferred during in-flight TX halts subsequent RX delivery and locks
        // passive `st.recv` (cancelling its timer) so `timed_out()` cannot steal it with `timeout`.
        {
            let owner = scheduler::TestProcGuard::register(990_319);
            let port = Eterm::small(703);
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
            let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (_peer, _) = listener.accept().unwrap();
            let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
            drop(client);

            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            let recv_serial = 42_424u64;
            {
                let mut st = driver.state();
                st.fd = Some(fd);
                st.phase = Phase::Connected;
                st.opts.active = Active::No;
                st.opts.packet = 3; // 4-byte length prefix
                st.opts.numeric.insert(PACKET_SIZE, 4); // max 4-byte payload
                st.recv = Some(Operation {
                    reference: 7,
                    serial: recv_serial,
                    caller: owner.pid(),
                    length: 0,
                    timer: None,
                });
            }
            let d_hook = Arc::clone(&driver);
            *driver.tx_after_send_hook.lock().unwrap() = Some(Box::new(move || {
                // Feed an oversized 4-byte frame (len=100 > packet_size=4) followed by a valid
                // frame while `tx_in_flight == true`. `emsgsize` must defer and lock `st.recv`,
                // and a concurrent `timed_out(recv_serial)` must be a no-op (no `timeout`).
                {
                    let mut st = d_hook.state();
                    st.inbuf.extend_from_slice(&100u32.to_be_bytes());
                    st.inbuf.extend_from_slice(&2u32.to_be_bytes());
                    st.inbuf.extend_from_slice(b"hi");
                    d_hook.deliver_frames(&mut st, None);
                    assert!(st.deferred_rx_fail.is_some());
                    assert!(st.recv.is_none(), "passive recv must be locked into deferred_rx_fail");
                }
                d_hook.timed_out(recv_serial);
            }));

            let raw = build_send_frame(b"ok");
            let mut frag = heap::HeapFrag::new();
            let (bin, dst) = crate::binary::alloc_heap_binary(&mut frag, raw.len());
            unsafe { std::ptr::copy_nonoverlapping(raw.as_ptr(), dst, raw.len()) };
            assert!(driver.command_with_proc(owner.pid(), None, bin, false).unwrap());

            let p = unsafe { owner.cell.proc_mut() };
            scheduler::fetch_signals(p);
            let mut msgs: Vec<OwnedTerm> = Vec::new();
            while p.mbox.peek().is_some() {
                msgs.push(p.mbox.remove().unwrap());
            }
            assert_eq!(msgs.len(), 2, "expected inet_reply(ok) then inet_async(emsgsize), no timeout");
            let m0 = msgs[0].term().tuple_elems();
            assert_eq!(&m0[..3], [crate::atom!("inet_reply"), port, Eterm::OK]);
            let m1 = msgs[1].term().tuple_elems();
            assert_eq!(m1[0], crate::atom!("inet_async"));
            assert_eq!(m1[1], port);
            assert_eq!(m1[2], Eterm::small(7));
            assert_eq!(m1[3].tuple_elems(), [Eterm::ERROR, crate::atom!("emsgsize")]);
            driver.close();
        }
    }
}
