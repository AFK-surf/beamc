//! Driver control bytes and asynchronous messages used by OTP 29 prim_inet.
//! The stock Erlang module owns the public API; this driver owns its fd,
//! framing and pending operations.

use super::inet_iodata::{Iodata, PACKED_BYTES, VECTOR_COUNT};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use super::inet_sendfile::{self, Status as SendfileStatus, Step as SendfileStep};
#[cfg(target_arch = "wasm32")]
use super::libc;
use super::{errno, would_block, Address, SocketFd};
use crate::bif::Exc;
use crate::dist::etf;
use crate::heap::{self, HeapFrag, OwnedTerm, TermAlloc};
use crate::io_poller::{self, Interest, Timer};
use crate::nif::heap as nh;
use crate::packet::{self, Length, Ty};
use crate::process::{MonEntry, Process};
use crate::{scheduler, Eterm};
use std::collections::{HashMap, VecDeque};
use std::io::{self, IoSlice};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV6};
#[cfg(not(target_arch = "wasm32"))]
use std::os::fd::AsRawFd;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, Weak};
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
const GETIFLIST: u32 = 21;
const IFGET: u32 = 22;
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
/// `exit_on_close` (`INET_LOPT_EXITONCLOSE`): on by default, as `desc->exitf` in ERTS.
const EXIT_ON_CLOSE: u8 = 26;
/// `send_timeout` (`INET_LOPT_SEND_TIMEOUT`): `u32::MAX` (`infinity`) by default.
const SEND_TIMEOUT: u8 = 30;
/// `delay_send` (`INET_LOPT_DELAY_SEND`): `0` (`false`) by default.
const DELAY_SEND: u8 = 31;

pub(crate) static NEXT_DRIVER_SERIAL: AtomicU64 = AtomicU64::new(1);

/// A port to end after an active close with `exit_on_close`.
enum PortExit {
    /// `(port, driver serial, exit reason)`: `driver_exit` as in ERTS.
    Port(Eterm, u64, Eterm),
    /// A flushing driver, already out of the port table: ERTS's `driver_failure_term`
    /// terminates a `ERTS_PORT_SFLG_CLOSING` port at once, its queue unwritten.
    Flushing(Arc<Driver>),
}

impl PortExit {
    fn run(self) {
        match self {
            Self::Port(port, serial, reason) => crate::port::driver_exit(port, serial, reason),
            Self::Flushing(driver) => driver.close(),
        }
    }
}

/// The ports to end after an active close with `exit_on_close`: ended by one long-lived
/// thread, off the driver's locks. `None` if it could not start (the drivers then only
/// answer as closed ports).
#[cfg(not(target_arch = "wasm32"))]
fn port_exits() -> Option<&'static std::sync::mpsc::Sender<PortExit>> {
    static EXITS: std::sync::OnceLock<Option<std::sync::mpsc::Sender<PortExit>>> = std::sync::OnceLock::new();
    EXITS
        .get_or_init(|| {
            let (tx, rx) = std::sync::mpsc::channel::<PortExit>();
            crate::sys::thread::Builder::new()
                .name("inet-exit".into())
                .spawn(move || {
                    for exit in rx {
                        exit.run();
                    }
                })
                .ok()
                .map(|_| tx)
        })
        .as_ref()
}

/// The ports to end after an active close with `exit_on_close`: ended by the scheduler loop
/// ([`run_port_exits`]), off the driver's locks.
#[cfg(target_arch = "wasm32")]
struct PortExits(Mutex<VecDeque<PortExit>>);

#[cfg(target_arch = "wasm32")]
static PORT_EXITS: PortExits = PortExits(Mutex::new(VecDeque::new()));

#[cfg(target_arch = "wasm32")]
impl PortExits {
    fn queue(&self) -> MutexGuard<'_, VecDeque<PortExit>> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn send(&self, exit: PortExit) -> std::result::Result<(), PortExit> {
        self.queue().push_back(exit);
        Ok(())
    }
}

#[cfg(target_arch = "wasm32")]
fn port_exits() -> Option<&'static PortExits> {
    Some(&PORT_EXITS)
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn run_port_exits() {
    loop {
        let exit = PORT_EXITS.queue().pop_front();
        let Some(exit) = exit else { break };
        exit.run();
    }
}

/// From this length on, a passive raw `recv(N)` reads into the binary it returns.
fn fill_min() -> usize {
    #[cfg(not(target_arch = "wasm32"))]
    return crate::sys::memory::binary_carriers().page();
    #[cfg(target_arch = "wasm32")]
    65_536
}
const PACKET_SIZE: u8 = 32;
/// `INET_LOPT_BUFFER`.
const BUFFER: u8 = 20;
const SNDBUF: u8 = 6;
/// `INET_OPT_RCVBUF`.
const RCVBUF: u8 = 7;
#[cfg(not(target_arch = "wasm32"))]
const MULTICAST_IF: u8 = 11;
const MULTICAST_TTL: u8 = 12;
const MULTICAST_LOOP: u8 = 13;
#[cfg(not(target_arch = "wasm32"))]
const ADD_MEMBERSHIP: u8 = 14;
#[cfg(not(target_arch = "wasm32"))]
const DROP_MEMBERSHIP: u8 = 15;
/// `INET_OPT_REUSEPORT`.
const REUSEPORT: u8 = 17;
/// `INET_LOPT_TCP_HIWTRMRK` / `INET_LOPT_TCP_LOWTRMRK`: the send queue makes the port busy
/// at the high mark and frees it at the low one (`INET_HIGH_WATERMARK` / `_LOW_`).
const HIGH_WATERMARK: u8 = 27;
const LOW_WATERMARK: u8 = 28;
const UDP_READ_PACKETS: u8 = 33;
const SHOW_ECONNRESET: u8 = 39;
const READ_AHEAD: u8 = 49;
const DEFAULT_HIGH_WATERMARK: u32 = 8192;
const DEFAULT_LOW_WATERMARK: u32 = 4096;
/// inet_drv's limit on a TCP_REQ_RECV with an explicit length.
const MAX_TCP_RECV_LEN: u32 = 64 * 1024 * 1024;
/// `INET_LOPT_TCP_SEND_TIMEOUT_CLOSE`.
const SEND_TIMEOUT_CLOSE: u8 = 35;
/// `INET_BUFFER_TCP_DEFAULT`: what `getopts(buffer)` reports while unset. Reads do not
/// shrink to it: an unset buffer keeps this runtime's larger read size.
const DEFAULT_TCP_BUFFER: u32 = 9216;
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
    /// Passive EOF closed the descriptor. The Erlang port can still be made active.
    Disconnected,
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
    packet_size: u32,
    line_delim: u8,
    binary: bool,
    linger: (u32, u32),
    /// The `buffer` that `recbuf` implies while `buffer` is unset.
    auto_buffer: Option<u32>,
}

impl Options {
    fn exit_on_close(&self) -> bool {
        self.numeric.get(&EXIT_ON_CLOSE).copied().unwrap_or(1) != 0
    }

    /// Updates `numeric` and keeps inline hot-path option caches (`packet_size`, `line_delim`)
    /// synchronized. All writes to `Options.numeric` should go through this helper.
    #[inline]
    fn set_numeric(&mut self, key: u8, value: u32) {
        self.numeric.insert(key, value);
        if key == PACKET_SIZE {
            self.packet_size = value;
        } else if key == LINE_DELIMITER {
            self.line_delim = value as u8;
        }
    }
}

impl Default for Options {
    fn default() -> Self {
        Self {
            numeric: HashMap::new(),
            active: Active::No,
            packet: 0,
            packet_size: 0,
            line_delim: b'\n',
            binary: false,
            linger: (0, 0),
            auto_buffer: None,
        }
    }
}

struct Operation {
    reference: u16,
    serial: u64,
    caller: Eterm,
    length: usize,
    timer: Option<Timer>,
    accept_monitor: Option<Eterm>,
}

impl Operation {
    fn stop_accept_monitor(&mut self) {
        if let Some(port) = self.accept_monitor.take() {
            scheduler::demonitor_from_port(self.caller, port, self.serial);
        }
    }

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

    fn error(mut self, port: Eterm, reason: &str) {
        self.stop_accept_monitor();
        self.send(port, |f| error_term(f, reason));
    }
}

impl Drop for Operation {
    fn drop(&mut self) {
        self.stop_accept_monitor();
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

/// The caller tag of a send (the `prim_inet:send` header): any term in the external format,
/// handed back in `{inet_reply, Port, Status, Tag}`. OTP's `inet_drv` keeps the bytes as they
/// came (`init_caller`) and decodes them into the reply (`ERL_DRV_EXT2TERM`), whatever the
/// term is and whichever node it names; a reference of the local node, the form `prim_inet`
/// sends, is kept as its id (no allocation).
#[derive(Clone)]
enum SendTag {
    Ref(u64),
    Ext(Box<[u8]>),
}

struct Write {
    who: Eterm,
    reference: SendTag,
    data: Vec<u8>,
    sent: usize,
    stat_len: usize,
    destination: Option<Address>,
}

struct BatchState {
    target: Eterm,
    frag: HeapFrag,
    first: Option<Eterm>,
    rest: Vec<Eterm>,
}

type BatchOwner = Option<BatchState>;

fn push_batched_with(
    batch: &mut BatchOwner,
    target: Eterm,
    cap_words: usize,
    build: impl FnOnce(&mut HeapFrag) -> Eterm,
) {
    let entry = match batch {
        Some(entry) if entry.target == target => entry,
        slot => {
            flush_batched(slot);
            let frag = if cap_words > 0 {
                HeapFrag::with_capacity(cap_words)
            } else {
                HeapFrag::new()
            };
            slot.insert(BatchState {
                target,
                frag,
                first: None,
                rest: Vec::new(),
            })
        }
    };
    let term = build(&mut entry.frag);
    if let Some(first) = entry.first {
        if entry.rest.is_empty() {
            entry.rest.reserve(8);
            entry.rest.push(first);
        }
        entry.rest.push(term);
    } else {
        entry.first = Some(term);
    }
}

fn flush_batched(batch: &mut BatchOwner) {
    let Some(state) = batch.take() else {
        return;
    };
    if state.rest.is_empty() {
        if let Some(term) = state.first {
            let msg = OwnedTerm {
                term,
                frag: state.frag,
            };
            scheduler::deliver_owned(state.target, msg);
        }
    } else {
        scheduler::deliver_owned_batch(state.target, state.frag, state.rest);
    }
}

impl Write {
    fn reply(self, port: Eterm, result: Result<()>) {
        write_reply(self.who, &self.reference, port, result);
    }

    fn reply_batched(self, port: Eterm, result: Result<()>, batch: &mut BatchOwner) {
        if self.who == Eterm::NIL {
            return;
        }
        let reference = self.reference;
        push_batched_with(batch, self.who, 8, |f| {
            build_write_reply(f, &reference, port, result)
        });
    }
}

fn build_write_reply<A: TermAlloc + ?Sized>(
    alloc: &mut A,
    tag: &SendTag,
    port: Eterm,
    result: Result<()>,
) -> Eterm {
    let reference = match tag {
        SendTag::Ref(id) => heap::make_ref(alloc, *id, 0),
        SendTag::Ext(bytes) => {
            let mut heap = nh::Heap::new();
            let term = etf::decode(bytes, &mut heap)
                .expect("a send tag is decoded once when the send is taken");
            Eterm(nh::copy_term(term, alloc))
        }
    };
    let result = match result {
        Ok(()) => Eterm::OK,
        Err(reason) => error_term(alloc, reason),
    };
    heap::make_tuple(alloc, &[crate::atom!("inet_reply"), port, result, reference])
}

fn write_reply(who: Eterm, tag: &SendTag, port: Eterm, result: Result<()>) {
    write_reply_to(None, who, tag, port, result);
}

/// Drains already-queued inbound signals onto `caller_proc`'s mailbox strictly outside
/// driver locks so a subsequent synchronous [`scheduler::try_deliver_self_direct`] preserves
/// FIFO signal ordering without falling back to `HeapFrag` + `SignalQueue`.
#[inline]
fn drain_inbound_for_self_direct(caller_proc: Option<&mut Process>, dest: Eterm) {
    if let Some(p) = caller_proc {
        if p.pid() == dest
            && p.mbox.data() == crate::mailbox::MessageQueueData::OnHeap
            && p.pending_exit.is_none()
            && !p.shared().inbound.is_empty()
        {
            scheduler::fetch_signals(p);
        }
    }
}

fn write_reply_to(
    caller_proc: Option<&mut Process>,
    who: Eterm,
    tag: &SendTag,
    port: Eterm,
    result: Result<()>,
) {
    if who == Eterm::NIL {
        return;
    }
    if let Some(p) = caller_proc {
        if p.pid() == who
            && scheduler::try_deliver_self_direct(p, |alloc| {
                build_write_reply(alloc, tag, port, result)
            })
        {
            return;
        }
    }
    scheduler::send_external(who, |f| build_write_reply(f, tag, port, result));
}

/// The send's caller tag: the id of a two-word reference of the local node (the form the
/// runtime's encoder emits for `make_ref()`), otherwise the header's bytes, which must be one
/// term in the external format (`badarg` if not), decoded again into the reply. A reference of
/// another node or creation (the local node renamed since the reference was made), a
/// reference of more words, or any other term comes back as it was sent, as in OTP.
fn decode_send_tag(header: &[u8]) -> std::result::Result<SendTag, Exc> {
    if let Some(id) = read_local_ref_id(header) {
        return Ok(SendTag::Ref(id));
    }
    etf::decode(header, &mut nh::Heap::new()).map_err(|_| Exc::badarg())?;
    Ok(SendTag::Ext(header.into()))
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

    fn average(&self) -> u32 {
        self.bytes.checked_div(u64::from(self.count)).unwrap_or(0) as u32
    }
}

struct DistributionInput {
    receiver: Eterm,
    incoming: VecDeque<Vec<u8>>,
    closed: bool,
}

struct State {
    fd: Option<Arc<SocketFd>>,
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
    inbuf: Vec<u8>,
    inbuf_pos: usize,
    /// The head of the unread input while a passive raw `recv(N)` of at least a page waits:
    /// the binary it will return, read into in place (`Driver::pump_fill`). While it holds
    /// bytes, `inbuf` is empty; anything else that reads the input first moves them to
    /// `inbuf` (`State::spill`).
    fill: Option<Fill>,
    http_headers: bool,
    eof: bool,
    /// A passive TCP write failure is reported once after buffered frames are read.
    delayed_close_recv: Option<&'static str>,
    /// `{tcp_closed, Port}` was sent (ERTS `TCP_ADDF_CLOSE_SENT`): it is sent once.
    close_sent: bool,
    /// Tracks whether one passive level-triggered readiness wakeup has already been observed
    /// since the last active/recv read; lets a single stale duplicate wakeup after a concurrent
    /// `SETOPTS`/`TCP_RECV` drain skip `poll(0)` while a truly passive readable fd disarms on
    /// the immediate next wakeup.
    #[cfg(target_os = "linux")]
    passive_wake_seen: bool,
    recv_stat: Counters,
    distribution: Option<DistributionInput>,
}

/// Write-side state protected by `Driver::wr`, decoupled from `Driver::state` so full-duplex
/// TCP `send_vectored()` and `ready_persistent(Write)` never contend with `pump_read()`.
struct WriteState {
    fd: Option<Arc<SocketFd>>,
    closed: bool,
    connecting: bool,
    /// A datagram socket has a peer (`connect`): what it sends goes there, and the
    /// address a send names is ignored, as in ERTS's `inet_drv` (`INET_F_ACTIVE`).
    datagram_peer: bool,
    delayed_close_send: Option<&'static str>,
    saw_econnreset: bool,
    family: u8,
    packet: u32,
    show_econnreset: bool,
    delay_send: bool,
    has_send_timeout: bool,
    /// `send_timeout` in milliseconds, `u32::MAX` for `infinity`.
    send_timeout: u32,
    send_timeout_close: bool,
    high_watermark: u32,
    low_watermark: u32,
    /// The port is busy (`INET_F_BUSY`): a send took the queue to the high watermark, and
    /// sends wait until it drains to the low one.
    busy: bool,
    /// The senders waiting for their `inet_reply` while the port is busy, oldest first: the
    /// first made it busy, the others would be suspended in `port_command` in ERTS.
    blocked: VecDeque<(Eterm, SendTag)>,
    /// The `send_timeout` timer of the first blocked sender, with its serial.
    send_timer: Option<(u64, Timer)>,
    next_watch: u64,
    armed: Option<u64>,
    out: VecDeque<Write>,
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    sendfile: Option<Sendfile>,
    flush_waiters: Vec<Eterm>,
    send_stat: Counters,
    /// `shutdown(2)` asked for while output was queued: made when the queue empties, as
    /// ERTS's `TCP_ADDF_PENDING_SHUT_WR` / `_RDWR`, so queued data still goes out first.
    pending_shutdown: Option<i32>,
    /// The port ended with output still queued ([`Driver::flush_then_close`]): the driver
    /// keeps itself alive here, writes the queue out and closes when it is empty (ERTS
    /// `ERTS_PORT_SFLG_CLOSING` after `flush_port`).
    flushing: Option<Arc<Driver>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SendSyncOutcome {
    Ok,
    Error(&'static str),
    Fallback,
}

fn send_sync_bif(p: &mut Process, sock: Eterm, data: Eterm, nosuspend: bool) -> crate::bif::BifResult {
    if !sock.is_local_port() || crate::trace::system::port_enabled() {
        return Err(Exc::fallback());
    }
    let Some(outcome) = crate::port::with_inet_driver_cached(p, sock, |_p, driver| {
        driver.send_sync(data, nosuspend)
    }) else {
        return Err(Exc::fallback());
    };
    match outcome {
        SendSyncOutcome::Ok => {
            crate::bif::charge(p, 1);
            Ok(Eterm::OK)
        }
        SendSyncOutcome::Error(reason) => {
            crate::bif::charge(p, 1);
            Ok(error_term(p, reason))
        }
        SendSyncOutcome::Fallback => Err(Exc::fallback()),
    }
}

pub(crate) fn bif_send2(p: &mut Process, x: &[Eterm]) -> crate::bif::BifResult {
    send_sync_bif(p, x[0], x[1], false)
}

pub(crate) fn bif_send3(p: &mut Process, x: &[Eterm]) -> crate::bif::BifResult {
    let opts = x[2];
    let nosuspend = if opts == Eterm::NIL {
        false
    } else if opts.is_list()
        && opts.head() == crate::atom!("nosuspend")
        && opts.tail() == Eterm::NIL
    {
        true
    } else {
        return Err(Exc::fallback());
    };
    send_sync_bif(p, x[0], x[1], nosuspend)
}

enum WriteErrorNotify {
    /// A TCP reset may still need a send reply if no caller observed the failed write.
    ConnReset {
        reason: &'static str,
        delayed_send: bool,
    },
    /// `EPIPE` or other fatal write error: disconnect distribution input if attached.
    DisconnectDist,
}

/// A dirty sendfile job can wake a process even with no armed socket waiter.
pub(crate) fn sendfile_may_deliver() -> bool {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    return inet_sendfile::may_deliver();
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    false
}

enum ReadWatchAction {
    None,
    Arm {
        fd: Weak<SocketFd>,
        id: u64,
        persistent: bool,
    },
    Cancel {
        fd: Weak<SocketFd>,
    },
}

enum ReadWatchFailure {
    /// Async readiness callback (`ready*`): mark `eof` and fail all waiters + active owner.
    Async,
    /// Synchronous `control_inner` call: caller receives `INET_REP_ERROR`, so silently drop
    /// `caller_serial` (avoiding an orphaned `inet_async`), fail any other concurrent waiters,
    /// and leave `st.eof` unchanged so a transient failure remains retryable.
    Sync { caller_serial: Option<u64> },
}

/// Per-socket inet driver with full-duplex read/write lock separation.
///
/// # Lock Ordering Invariant (strictly acyclic — NEVER reversed)
/// `self.state` -> `self.wr`
/// `self.read_arm_lock` is NEVER nested with `self.state` or `self.wr` (acquired strictly outside
/// both locks to serialize `io_poller` read arm/cancel/detach syscalls without holding `state`).
///
/// - Read / control / lifecycle paths acquire `state`, and only acquire `wr` when syncing
///   write-side fields (`fd`, `opts`, `connecting`, `sendfile`, `close`, `getstat`, `subscribe`).
/// - Write paths (`command_with_proc`, `ready_persistent(Write)`, non-connecting `ready(Write)`,
///   `finish_sendfile`) acquire ONLY `wr`, allowing concurrent `send_vectored()` and `pump_read()`
///   on full-duplex TCP connections with zero mutex serialization.
/// - Read-side `epoll_ctl` (`watch_inet` / `watch_inet_persistent` / `cancel(Read)`) is prepared
///   under `state` (updating `st.armed[Read]` and `read_arm_wanted`) and executed AFTER dropping
///   `state`, serialized by `read_arm_lock`. `ReadWatchAction` holds only `Weak<SocketFd>` outside
///   `read_arm_lock` and upgrades/drops the strong `Arc<SocketFd>` strictly inside `read_arm_lock`.
/// - When a write-side syscall error must notify the read/distribution side, `wr` is released
///   BEFORE acquiring `state`.
/// - **FD lifecycle / close safety**: `close()` locks `state` then `wr`, clears `read_arm_wanted`
///   to `0`, takes `st.fd`, clears `wr.fd`, and drains all pending operations in that single lock
///   acquisition, drops `wr` and `st`, then acquires `read_arm_lock` where `Arc::try_unwrap(fd_arc)`
///   is guaranteed exclusive ownership (since no `ReadWatchAction` holds a strong `Arc<SocketFd>`
///   outside `read_arm_lock`) to detach/relinquish/shutdown/close the fd before sending `"closed"`
///   errors. Any late `apply_read_watch` observes `read_arm_wanted == 0` (or `Weak::upgrade == None`)
///   and exits without re-arming.
pub(crate) struct Driver {
    port: Eterm,
    protocol: Protocol,
    /// Unique per driver for the life of the program (port numbers are reused).
    serial: u64,
    /// Mirrors whether `Interest::Read` is currently armed in persistent mode on Linux so
    /// `WriteState::wants_persistent_write` can decide EPOLLOUT persistence without locking `state`.
    read_persistent: AtomicBool,
    /// The port ends after an active close with `exit_on_close` (ERTS `driver_exit`); from
    /// then on it takes no more control requests.
    exiting: AtomicBool,
    /// Set when the port is removed from `PortTable`, invalidating per-process driver caches.
    port_removed: AtomicBool,
    /// The reason it ends with, set before `exiting`: `normal` for a close, the POSIX error
    /// of a read error (`tcp_recv_error`: `driver_exit(port, err)`).
    exit_reason: AtomicU64,
    /// Latest desired read-watch id (`0` when disarmed or closed). Written ONLY under `state`;
    /// checked under `read_arm_lock` before invoking `io_poller` read arm/cancel so out-of-order
    /// deferred actions never overwrite a newer arm or re-arm a cancelled/closed socket.
    read_arm_wanted: AtomicU64,
    /// Serializes deferred read-side `io_poller` mutations (`watch_inet*`, `cancel(Read)`,
    /// and `close()` detach) strictly outside `state` and `wr`.
    read_arm_lock: Mutex<()>,
    state: Mutex<State>,
    wr: Mutex<WriteState>,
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
            read_persistent: AtomicBool::new(false),
            exiting: AtomicBool::new(false),
            port_removed: AtomicBool::new(false),
            exit_reason: AtomicU64::new(Eterm::NORMAL.0),
            serial: NEXT_DRIVER_SERIAL.fetch_add(1, Ordering::Relaxed),
            read_arm_wanted: AtomicU64::new(0),
            read_arm_lock: Mutex::new(()),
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
                inbuf: Vec::new(),
                inbuf_pos: 0,
                fill: None,
                http_headers: false,
                eof: false,
                delayed_close_recv: None,
                close_sent: false,
                #[cfg(target_os = "linux")]
                passive_wake_seen: false,
                recv_stat: Counters::default(),
                distribution: None,
            }),
            wr: Mutex::new(WriteState {
                fd: None,
                closed: false,
                connecting: false,
                datagram_peer: false,
                delayed_close_send: None,
                saw_econnreset: false,
                family: 0,
                packet: 0,
                show_econnreset: false,
                delay_send: false,
                has_send_timeout: false,
                send_timeout: u32::MAX,
                send_timeout_close: false,
                high_watermark: DEFAULT_HIGH_WATERMARK,
                low_watermark: DEFAULT_LOW_WATERMARK,
                busy: false,
                blocked: VecDeque::new(),
                send_timer: None,
                next_watch: 0,
                armed: None,
                out: VecDeque::new(),
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                sendfile: None,
                flush_waiters: Vec::new(),
                pending_shutdown: None,
                flushing: None,
                send_stat: Counters::default(),
            }),
        })
    }

    #[inline]
    pub(crate) fn mark_port_removed(&self) {
        self.port_removed.store(true, Ordering::Release);
    }

    #[inline]
    pub(crate) fn is_port_removed(&self) -> bool {
        self.port_removed.load(Ordering::Acquire)
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn wr(&self) -> MutexGuard<'_, WriteState> {
        self.wr.lock().unwrap_or_else(|e| e.into_inner())
    }

    #[cold]
    fn eof_reason(&self) -> &'static str {
        // Strictly obeys `state -> wr`: waits for any in-flight `sendmsg` under `wr` to finish
        // and observes `saw_econnreset` deterministically on the once-per-connection EOF path.
        if self.wr().saw_econnreset {
            "econnreset"
        } else {
            "closed"
        }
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
        let mut st = self.state();
        let Ok(size) = u32::try_from(frame.len()) else {
            return false;
        };
        if st.fd.is_none() || st.distribution.as_ref().is_none_or(|input| input.closed) {
            return false;
        }
        let mut data = Vec::from(size.to_be_bytes());
        data.extend(frame);
        let mut wr = self.wr();
        wr.out.push_back(Write {
            who: Eterm::NIL,
            reference: SendTag::Ref(0),
            stat_len: data.len(),
            data,
            sent: 0,
            destination: None,
        });
        let notify = if wr.out.len() == 1 {
            self.pump_write_wr(&mut wr)
        } else {
            None
        };
        let sched_ok = self.schedule_write_wr(&mut wr).is_ok();
        drop(wr);
        if let Some(n) = notify {
            self.notify_write_error(&mut st, n);
        }
        sched_ok && st.distribution.as_ref().is_some_and(|input| !input.closed)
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

    /// The port ends (its owner or a linked process exited, `port_close`, `driver_exit`)
    /// while TCP output is still queued: as ERTS's `erts_deliver_port_exit`, for any reason
    /// but `kill` the port flushes first (`flush_port`, `tcp_inet_flush`) and its descriptor
    /// closes only once the queue is written out (or a write fails). `tcp_inet_flush`
    /// discards the queue instead when the socket is not waiting to write (OTP-7615), with
    /// `{linger, {true, 0}}`, and during a `sendfile`; then this returns `false` and the
    /// caller closes now. Data a send has answered `ok` for is therefore never dropped by
    /// the end of its owner. The caller has already taken the port out of the port table
    /// and told its links, as ERTS does before flushing.
    ///
    /// Nothing else of the socket changes while it flushes, as nothing does for a
    /// `ERTS_PORT_SFLG_CLOSING` port in ERTS: an active socket goes on reading (what it
    /// reads goes to the owner, which is gone), so data the peer sends meanwhile does not
    /// make the final close a reset; a passive one reads nothing, as in OTP 29.1.2. A
    /// `send_timeout` armed by a busy send still runs and, with `send_timeout_close`,
    /// closes the socket (`tcp_inet_send_timeout`), which bounds a flush to a peer that
    /// stops reading.
    pub(crate) fn flush_then_close(self: &Arc<Self>) -> bool {
        {
            let mut st = self.state();
            let mut wr = self.wr();
            if self.protocol != Protocol::Tcp
                || wr.closed
                || wr.flushing.is_some()
                || wr.fd.is_none()
                || wr.out.is_empty()
                || wr.sending_file()
                || wr.armed.is_none()
                || (st.opts.linger.0 != 0 && st.opts.linger.1 == 0)
            {
                return false;
            }
            wr.flushing = Some(Arc::clone(self));
            Self::disconnect_distribution(&mut st);
        }
        // The queue may have drained (or failed) between the caller's decision and here.
        self.finish_flush();
        true
    }

    /// Closes a flushing port once its queue is empty ([`Self::flush_then_close`]).
    fn finish_flush(&self) {
        let done = {
            let wr = self.wr();
            wr.flushing.is_some() && wr.out.is_empty() && !wr.sending_file()
        };
        if done {
            self.close();
        }
    }

    pub(crate) fn close(&self) {
        // Strict lock order: `state` -> `wr`; `read_arm_lock` is NEVER nested with `state`/`wr`.
        // Drain all pending operations in this first lock acquisition so concurrent `timed_out()`
        // or other callers observe `Phase::Closed` with no leftover ops.
        let mut st = self.state();
        let mut wr = self.wr();
        st.phase = Phase::Closed;
        st.eof = true;
        // Unread input (and a fill's run) go with the port, as OTP frees `i_buf` on close.
        st.inbuf_clear();
        st.opts.active = Active::No;
        st.armed = [None; 3];
        wr.closed = true;
        wr.connecting = false;
        wr.datagram_peer = false;
        wr.armed = None;
        self.read_persistent.store(false, Ordering::Release);
        self.read_arm_wanted.store(0, Ordering::Release);
        wr.fd = None;
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let sendfile = wr.sendfile.take();
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let sendfile_in_flight = sendfile.as_ref().is_some_and(|transfer| transfer.in_flight);
        let ignore_fd = st.ignore_fd && !st.from_fdopen;
        let linger_dirty = st.opts.linger.0 != 0 && st.opts.linger.1 != 0;
        let fd_arc = st.fd.take();
        Self::disconnect_distribution(&mut st);
        let accepts = std::mem::take(&mut st.accepts);
        let recv = st.recv.take();
        let connecting = st.connecting.take();
        let out_writes = std::mem::take(&mut wr.out);
        let blocked = std::mem::take(&mut wr.blocked);
        wr.busy = false;
        let send_timer = wr.send_timer.take();
        wr.flush_waiters.clear();
        let flushing = wr.flushing.take();
        drop(wr);
        drop(send_timer);
        drop(st);
        drop(flushing);
        if let Some(fd_arc) = fd_arc {
            let _arm_guard = self.read_arm_lock.lock().unwrap_or_else(|e| e.into_inner());
            match Arc::try_unwrap(fd_arc) {
                Ok(mut fd) => {
                    fd.detach();
                    if ignore_fd {
                        fd.relinquish();
                    } else {
                        #[cfg(any(target_os = "linux", target_os = "macos"))]
                        if sendfile_in_flight {
                            // A worker still owns a duplicate. Shutdown stops writes on
                            // that duplicate as well, including a worker about to start.
                            let _ = fd.shutdown(libc::SHUT_RDWR);
                        }
                        if linger_dirty {
                            crate::nif::submit_dirty(crate::nif::DirtyKind::Io, move || drop(fd));
                        }
                    }
                }
                Err(fd_arc) => {
                    fd_arc.detach_shared();
                }
            }
        }
        for op in accepts.into_iter().chain(recv).chain(connecting) {
            op.error(self.port, "closed");
        }
        for write in out_writes {
            write.reply(self.port, Err("closed"));
        }
        for (who, reference) in blocked {
            write_reply(who, &reference, self.port, Err("closed"));
        }
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = sendfile {
            transfer.reply(self.port, Err("closed"));
        }
    }
}

/// Inline-optimized `port_control` reply buffer. Common replies such as `INET_REP_OK` (`[1]`),
/// `GETFD`, `PEERNAME`, and `SOCKNAME` stay on the stack with zero heap allocation; larger
/// replies (> 32 bytes) spill transparently to `Vec<u8>`.
#[derive(Debug)]
pub(crate) enum ControlReply {
    Inline { buf: [u8; 32], len: u8 },
    Heap(Vec<u8>),
}

impl ControlReply {
    #[inline]
    fn empty() -> Self {
        Self::Inline {
            buf: [0u8; 32],
            len: 0,
        }
    }

    #[inline]
    fn ok() -> Self {
        let mut buf = [0u8; 32];
        buf[0] = 1; // INET_REP_OK
        Self::Inline { buf, len: 1 }
    }

    #[inline]
    fn clear(&mut self) {
        match self {
            Self::Inline { len, .. } => *len = 0,
            Self::Heap(v) => v.clear(),
        }
    }

    #[inline]
    fn push(&mut self, b: u8) {
        match self {
            Self::Inline { buf, len } if (*len as usize) < buf.len() => {
                buf[*len as usize] = b;
                *len += 1;
            }
            Self::Inline { buf, len } => {
                let mut v = Vec::with_capacity(buf.len() * 2);
                v.extend_from_slice(&buf[..*len as usize]);
                v.push(b);
                *self = Self::Heap(v);
            }
            Self::Heap(v) => v.push(b),
        }
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        match self {
            Self::Inline { buf, len } if (*len as usize) + bytes.len() <= buf.len() => {
                let start = *len as usize;
                buf[start..start + bytes.len()].copy_from_slice(bytes);
                *len = (start + bytes.len()) as u8;
            }
            Self::Inline { buf, len } => {
                let start = *len as usize;
                let mut v = Vec::with_capacity((start + bytes.len()).max(64));
                v.extend_from_slice(&buf[..start]);
                v.extend_from_slice(bytes);
                *self = Self::Heap(v);
            }
            Self::Heap(v) => v.extend_from_slice(bytes),
        }
    }
}

impl Extend<u8> for ControlReply {
    fn extend<T: IntoIterator<Item = u8>>(&mut self, iter: T) {
        let it = iter.into_iter();
        if let Self::Heap(v) = self {
            v.extend(it);
            return;
        }
        for b in it {
            self.push(b);
        }
    }
}

impl core::ops::Deref for ControlReply {
    type Target = [u8];
    #[inline]
    fn deref(&self) -> &[u8] {
        match self {
            Self::Inline { buf, len } => &buf[..*len as usize],
            Self::Heap(v) => v.as_slice(),
        }
    }
}

impl PartialEq<[u8]> for ControlReply {
    fn eq(&self, other: &[u8]) -> bool {
        &**self == other
    }
}

impl<const N: usize> PartialEq<[u8; N]> for ControlReply {
    fn eq(&self, other: &[u8; N]) -> bool {
        &**self == other.as_slice()
    }
}

impl<const N: usize> PartialEq<&[u8; N]> for ControlReply {
    fn eq(&self, other: &&[u8; N]) -> bool {
        &**self == other.as_slice()
    }
}

impl PartialEq<Vec<u8>> for ControlReply {
    fn eq(&self, other: &Vec<u8>) -> bool {
        &**self == other.as_slice()
    }
}

impl Driver {
    pub(crate) fn control_with_proc(
        self: &Arc<Self>,
        caller: Eterm,
        caller_proc: Option<&mut Process>,
        command: u32,
        bytes: &[u8],
    ) -> ControlReply {
        let mut out = ControlReply::ok();
        if self.exiting.load(Ordering::Acquire) {
            // The port is ending (`driver_exit`): as a request on a closed port.
            out.clear();
            out.push(0); // INET_REP_ERROR
            out.extend_from_slice(b"einval");
            return out;
        }
        let result = command
            .checked_sub(CONTROL_MAGIC)
            .ok_or("einval")
            .and_then(|command| self.control_inner(caller, caller_proc, command, bytes, &mut out));
        if let Err(error) = result {
            out.clear();
            out.push(0); // INET_REP_ERROR
            out.extend_from_slice(error.as_bytes());
        }
        out
    }

    fn control_inner(
        self: &Arc<Self>,
        caller: Eterm,
        mut caller_proc: Option<&mut Process>,
        command: u32,
        bytes: &[u8],
        out: &mut ControlReply,
    ) -> Result<()> {
        if matches!(command, SETOPTS | TCP_RECV | UDP_RECV) {
            drain_inbound_for_self_direct(caller_proc.as_deref_mut(), caller);
        }
        let mut b = Bytes(bytes);
        let mut read_watch = ReadWatchAction::None;
        let mut caller_op_serial: Option<u64> = None;
        {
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
                        apply_family_opt(&fd, family, key, val)?;
                    }
                    socket_result(fd.set_linger(st.opts.linger.0 != 0, st.opts.linger.1 as i32))?;
                    let fd = Arc::new(fd);
                    let mut wr = self.wr();
                    wr.fd = Some(Arc::clone(&fd));
                    wr.family = family;
                    drop(wr);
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
                        apply_family_opt(&fd, family, key, val)?;
                    }
                    if st.opts.linger.0 != 0 || st.opts.linger.1 != 0 {
                        socket_result(
                            fd.set_linger(st.opts.linger.0 != 0, st.opts.linger.1 as i32),
                        )?;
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
                    let fd = Arc::new(fd);
                    let mut wr = self.wr();
                    wr.fd = Some(Arc::clone(&fd));
                    wr.family = family;
                    drop(wr);
                    st.fd = Some(fd);
                    st.from_fdopen = true;
                    st.phase = phase;
                    st.family = family;
                    read_watch = self.prepare_schedule_read(&mut st);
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
                    read_watch = self.prepare_schedule_read(&mut st);
                }
                LISTEN => {
                    socket_result(st.fd()?.listen(i32::from(u16::from_be_bytes(b.fixed()?))))?;
                    st.phase = Phase::Listen;
                }
                CONNECT => {
                    let time = b.u32()?;
                    let address = b.address(st.family)?;
                    let fd = st.fd()?;
                    if st.connecting.is_some() {
                        return Err("ealready");
                    }
                    // Block concurrent immediate writes before calling connect() so a racing
                    // sendmsg cannot steal SO_ERROR (e.g. ECONNREFUSED) before connect completes.
                    if self.protocol == Protocol::Tcp {
                        self.wr().connecting = true;
                    }
                    // Linux keeps a connected datagram socket's source address when it is
                    // connected anew; ERTS dissolves the association first.
                    #[cfg(target_os = "linux")]
                    if self.protocol == Protocol::Udp && self.wr().datagram_peer {
                        fd.disassociate();
                    }
                    match fd.connect(&address) {
                        Ok(()) => {
                            let mut wr = self.wr();
                            match self.protocol {
                                Protocol::Tcp => wr.connecting = false,
                                Protocol::Udp => wr.datagram_peer = true,
                            }
                            drop(wr);
                            st.phase = Phase::Connected;
                            read_watch = self.prepare_schedule_read(&mut st);
                        }
                        Err(e) if would_block(&e) && self.protocol == Protocol::Tcp => {
                            let op = match self.operation(&mut st, caller, 0, time) {
                                Ok(op) => op,
                                Err(reason) => {
                                    self.wr().connecting = false;
                                    return Err(reason);
                                }
                            };
                            out.extend(op.reference.to_be_bytes());
                            st.connecting = Some(op);
                            st.phase = Phase::Connecting;
                            let mut wr = self.wr();
                            if let Err(reason) = self.schedule_write_wr(&mut wr) {
                                wr.connecting = false;
                                st.connecting = None;
                                st.phase = Phase::Bound;
                                return Err(reason);
                            }
                        }
                        Err(e) => {
                            match self.protocol {
                                Protocol::Tcp => self.wr().connecting = false,
                                // A failed connect leaves the socket with no peer, as in ERTS:
                                // its sends go to the address named again, not the old peer.
                                Protocol::Udp => {
                                    fd.disassociate();
                                    self.wr().datagram_peer = false;
                                    if st.phase == Phase::Connected {
                                        st.phase = Phase::Bound;
                                    }
                                }
                            }
                            return Err(errno(&e));
                        }
                    }
                }
                NAME | PEER | GETLADDRS | GETPADDRS => {
                    let peer = matches!(command, PEER | GETPADDRS);
                    if peer && st.phase == Phase::Disconnected {
                        return Err("enotconn");
                    }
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
                        Phase::Unopened | Phase::Disconnected | Phase::Closed => 0,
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
                    let mut sync_wr = false;
                    let mut opt_err: Result<()> = Ok(());
                    while let Some(&key) = b.0.first() {
                        if let Err(e) = self.set_option(&mut st, &mut b) {
                            opt_err = Err(e);
                            break;
                        }
                        set_active |= key == ACTIVE;
                        sync_wr |= matches!(
                            key,
                            PACKET
                                | HIGH_WATERMARK
                                | LOW_WATERMARK
                                | SEND_TIMEOUT
                                | DELAY_SEND
                                | SEND_TIMEOUT_CLOSE
                                | SHOW_ECONNRESET
                        );
                    }
                    // Always sync any earlier write-side options applied before a later option failed.
                    if sync_wr {
                        self.wr().sync_opts(&st.opts);
                    }
                    opt_err?;
                    let active_requested = st.opts.active != Active::No;
                    if set_active
                        && self.protocol == Protocol::Tcp
                        && matches!(st.phase, Phase::Connected | Phase::Disconnected)
                        && active_requested
                    {
                        if st.eof {
                            if st.delayed_close_recv.take() == Some("econnreset") {
                                scheduler::send_external(st.owner, |f| {
                                    heap::make_tuple(
                                        f,
                                        &[
                                            crate::atom!("tcp_error"),
                                            self.port,
                                            crate::atom!("econnreset"),
                                        ],
                                    )
                                });
                            }
                            self.send_closed(&mut st, crate::atom!("tcp_closed"), Eterm::NORMAL);
                        } else {
                            self.pump_read(&mut st, caller_proc);
                        }
                    }
                    read_watch = if set_active && !active_requested {
                        self.prepare_schedule_read(&mut st)
                    } else {
                        self.prepare_schedule_read_lazy(&mut st)
                    };
                }
                GETIFLIST | IFGET => {
                    let fd = st.fd()?.as_raw_fd();
                    let mut reply = Vec::new();
                    if command == GETIFLIST {
                        super::inet_ifreq::getiflist(fd, &mut reply)?;
                    } else {
                        super::inet_ifreq::ifget(fd, bytes, &mut reply)?;
                    }
                    out.extend(reply);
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
                    let mut wr = self.wr();
                    for &key in bytes {
                        if key != 1 {
                            return Err("einval");
                        }
                        let remaining = wr.write_size();
                        if remaining != 0 && !wr.flush_waiters.contains(&caller) {
                            wr.flush_waiters.push(caller);
                        }
                        out.push(key);
                        out.extend(remaining.to_be_bytes());
                    }
                }
                GETSTAT => {
                    let wr = self.wr();
                    st.stats(&wr, bytes, out)?;
                }
                ACCEPT => {
                    if st.phase != Phase::Listen {
                        return Err("einval");
                    }
                    let time = b.u32()?;
                    let try_now = st.accepts.is_empty();
                    let mut op = Self::reserve_operation(&mut st, caller, 0)?;
                    let serial = op.serial;
                    out.extend(op.reference.to_be_bytes());
                    caller_op_serial = Some(serial);
                    // Backlogged connections can complete without a monitor, timer or read watch.
                    if try_now {
                        st.accepts.push_back(op);
                        self.accept_ready(&mut st);
                        if let Some(op) = st.accepts.back_mut() {
                            if let Err(reason) = self.arm_accept(op, time, caller_proc) {
                                st.accepts.pop_back();
                                return Err(reason);
                            }
                        }
                    } else {
                        self.arm_accept(&mut op, time, caller_proc)?;
                        st.accepts.push_back(op);
                        if time == 0 {
                            self.accept_ready(&mut st);
                        }
                    }
                    read_watch = self.prepare_schedule_read(&mut st);
                }
                TCP_RECV | UDP_RECV => {
                    if !st.can_read(self.protocol) {
                        if command != TCP_RECV || st.delayed_close_recv.is_none() {
                            return Err("enotconn");
                        }
                        if st.inbuf_empty() {
                            return Err(self.take_delayed_close_recv(&mut st).unwrap_or("enotconn"));
                        }
                    }
                    if st.opts.active != Active::No || bytes.len() != 8 {
                        return Err("einval");
                    }
                    let time = b.u32()?;
                    let length = b.u32()?;
                    if command == TCP_RECV {
                        if st.packet() != Ty::Raw && length != 0 {
                            return Err("einval");
                        }
                        if length > MAX_TCP_RECV_LEN {
                            return Err("enomem");
                        }
                    }
                    if st.recv.is_some() {
                        return Err("ealready");
                    }
                    let op = Self::reserve_operation(&mut st, caller, length as usize)?;
                    out.extend(op.reference.to_be_bytes());
                    caller_op_serial = Some(op.serial);
                    st.recv = Some(op);
                    // Buffered frames and the nonblocking read can complete the
                    // receive without touching the timer or readiness queues.
                    self.pump_read(&mut st, caller_proc);
                    if command == TCP_RECV && time == 0 {
                        if let Some(op) = st.recv.take() {
                            op.error(self.port, "timeout");
                        }
                    } else if let Some(op) = st.recv.as_mut() {
                        if let Err(reason) = self.arm_timeout(op, time) {
                            st.recv = None;
                            return Err(reason);
                        }
                    }
                    read_watch = self.prepare_schedule_read_lazy(&mut st);
                }
                TCP_UNRECV => {
                    if st.phase != Phase::Connected {
                        return Err("enotconn");
                    }
                    st.inbuf_prepend(bytes);
                    read_watch = self.prepare_schedule_read(&mut st);
                }
                TCP_SHUTDOWN => {
                    if st.phase == Phase::Disconnected {
                        return Err("enotconn");
                    }
                    let how = i32::from(b.byte()?);
                    if !(0..=2).contains(&how) {
                        return Err("einval");
                    }
                    let fd = st.fd()?;
                    let mut wr = self.wr();
                    if how != libc::SHUT_RD && (!wr.out.is_empty() || wr.sending_file()) {
                        // ERTS `TCP_REQ_SHUTDOWN`: wait for the queue to empty. A pending
                        // write-only shutdown is kept over a later read-and-write one.
                        if wr.pending_shutdown != Some(libc::SHUT_WR) {
                            wr.pending_shutdown = Some(how);
                        }
                    } else {
                        drop(wr);
                        socket_result(fd.shutdown(how))?;
                    }
                }
                TCP_SENDFILE => {
                    #[cfg(any(target_os = "linux", target_os = "macos"))]
                    self.begin_sendfile(&mut st, caller, bytes)?;
                    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                    return Err("enotsup");
                }
                _ => return Err("einval"),
            }
        }
        self.apply_read_watch(
            read_watch,
            ReadWatchFailure::Sync {
                caller_serial: caller_op_serial,
            },
        )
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
            accept_monitor: None,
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

    fn arm_accept(
        self: &Arc<Self>,
        op: &mut Operation,
        time: u32,
        caller: Option<&mut Process>,
    ) -> Result<()> {
        // port_control runs in the caller. Install the incoming monitor on that
        // process before releasing the listener state and exposing the operation.
        let caller = caller.ok_or("einval")?;
        debug_assert_eq!(caller.pid(), op.caller);
        self.arm_timeout(op, time)?;
        caller.monitors.push(MonEntry::In {
            ref_id: op.serial,
            watcher: self.port,
            priority: false,
        });
        op.accept_monitor = Some(self.port);
        Ok(())
    }

    fn remove_accept(
        &self,
        st: &mut State,
        serial: u64,
    ) -> Option<(Operation, Option<Weak<SocketFd>>)> {
        let index = st.accepts.iter().position(|op| op.serial == serial)?;
        let op = st.accepts.remove(index)?;
        let cancel_fd = if st.accepts.is_empty() {
            self.prepare_cancel_read_watch(st)
        } else {
            None
        };
        Some((op, cancel_fd))
    }

    pub(crate) fn accept_caller_exited(&self, serial: u64) {
        let removed = self.remove_accept(&mut self.state(), serial);
        if let Some((mut op, cancel_fd)) = removed {
            // The exiting process owns this monitor and will release it.
            op.accept_monitor = None;
            drop(op);
            if let Some(fd) = cancel_fd {
                self.apply_cancel_read_watch(fd);
            }
        }
    }

    pub(crate) fn timed_out(self: &Arc<Self>, serial: u64) {
        if self.send_timed_out(serial) {
            return;
        }
        let mut cancel_fd = None;
        {
            let mut st = self.state();
            if st.phase == Phase::Closed {
                return;
            }
            if st.recv.as_ref().is_some_and(|x| x.serial == serial) {
                if let Some(op) = st.recv.take() {
                    op.error(self.port, "timeout");
                }
                cancel_fd = self.prepare_cancel_read_watch(&mut st);
            } else if st.connecting.as_ref().is_some_and(|x| x.serial == serial) {
                if let Some(op) = st.connecting.take() {
                    op.error(self.port, "timeout");
                }
                st.phase = Phase::Bound;
                let mut wr = self.wr();
                wr.connecting = false;
                Self::cancel_write_watch(&mut wr);
            } else if let Some((op, fd)) = self.remove_accept(&mut st, serial) {
                op.error(self.port, "timeout");
                cancel_fd = fd;
            }
        }
        if let Some(fd) = cancel_fd {
            self.apply_cancel_read_watch(fd);
        }
    }

    fn prepare_schedule_read(&self, st: &mut State) -> ReadWatchAction {
        let listen = st.phase == Phase::Listen;
        let ready = if listen {
            !st.accepts.is_empty()
        } else {
            st.can_read(self.protocol)
                && !st.eof
                && (st.recv.is_some() || st.opts.active != Active::No)
        };
        // A previous active read may have buffered additional frames after
        // active:once or active:N became passive.
        if ready && !listen && !st.inbuf_empty() {
            self.deliver_frames(st, None);
        }
        let ready = ready && (listen || st.recv.is_some() || st.opts.active != Active::No);
        self.prepare_watch_read(st, ready)
    }

    fn schedule_write_wr(self: &Arc<Self>, wr: &mut WriteState) -> Result<()> {
        self.watch_write(wr, wr.needs_write())
    }

    fn prepare_cancel_read_watch(&self, st: &mut State) -> Option<Weak<SocketFd>> {
        self.read_persistent.store(false, Ordering::Release);
        self.read_arm_wanted.store(0, Ordering::Release);
        #[cfg(target_os = "linux")]
        {
            st.passive_wake_seen = false;
        }
        if st.armed[Interest::Read as usize].take().is_some() {
            st.fd.as_ref().map(Arc::downgrade)
        } else {
            None
        }
    }

    fn apply_cancel_read_watch(&self, fd: Weak<SocketFd>) {
        let _arm_guard = self.read_arm_lock.lock().unwrap_or_else(|e| e.into_inner());
        if self.read_arm_wanted.load(Ordering::Acquire) == 0 {
            if let Some(fd) = fd.upgrade() {
                fd.cancel(Interest::Read);
                drop(fd);
            }
        }
    }

    fn cancel_write_watch(wr: &mut WriteState) {
        if wr.armed.take().is_some() {
            if let Some(fd) = &wr.fd {
                fd.cancel(Interest::Write);
            }
        }
    }

    fn wants_persistent_read(&self, st: &State) -> bool {
        st.phase != Phase::Listen
            && st.can_read(self.protocol)
            && !st.eof
            && (st.opts.active != Active::No || st.recv.is_some())
    }

    /// Like `prepare_schedule_read`, but on Linux if a persistent read watch is already armed
    /// and the socket is still open/readable without EOF, keeps it armed across a satisfied
    /// `{active, once}` / `gen_tcp:recv` turnaround (lazy disarm if kernel fires while passive).
    fn prepare_schedule_read_lazy(&self, st: &mut State) -> ReadWatchAction {
        if cfg!(target_os = "linux")
            && st.recv.is_none()
            && st.opts.active == Active::No
            && st.armed[Interest::Read as usize].is_some()
            && self.read_persistent.load(Ordering::Acquire)
            && st.phase != Phase::Listen
            && st.phase != Phase::Closed
            && st.can_read(self.protocol)
            && !st.eof
        {
            return ReadWatchAction::None;
        }
        self.prepare_schedule_read(st)
    }

    fn wants_persistent_write(&self, wr: &WriteState) -> bool {
        // Persistent EPOLLOUT avoids downgrading an already-armed persistent Read back to
        // EPOLLONESHOT on full-duplex sockets. Write-only (`{active, false}`) sockets stay on
        // EPOLLONESHOT so finishing a burst disarms with zero `epoll_ctl` (avoiding DEL+ADD).
        self.read_persistent.load(Ordering::Acquire)
            && !wr.connecting
            && !wr.sending_file()
            && !wr.out.is_empty()
    }

    fn prepare_watch_read(&self, st: &mut State, needed: bool) -> ReadWatchAction {
        if !needed {
            return match self.prepare_cancel_read_watch(st) {
                Some(fd) => ReadWatchAction::Cancel { fd },
                None => ReadWatchAction::None,
            };
        }
        let slot = Interest::Read as usize;
        if st.armed[slot].is_some() {
            return ReadWatchAction::None;
        }
        let persistent = self.wants_persistent_read(st);
        let Some(fd) = st.fd.as_ref().map(Arc::downgrade) else {
            return ReadWatchAction::None;
        };
        st.next_watch = st.next_watch.wrapping_add(1);
        if st.next_watch == 0 {
            st.next_watch = 1;
        }
        let id = st.next_watch;
        st.armed[slot] = Some(id);
        self.read_persistent.store(persistent, Ordering::Release);
        self.read_arm_wanted.store(id, Ordering::Release);
        ReadWatchAction::Arm { fd, id, persistent }
    }

    fn apply_read_watch(
        self: &Arc<Self>,
        action: ReadWatchAction,
        failure: ReadWatchFailure,
    ) -> Result<()> {
        match action {
            ReadWatchAction::None => Ok(()),
            ReadWatchAction::Arm { fd, id, persistent } => {
                let res = {
                    let _arm_guard = self.read_arm_lock.lock().unwrap_or_else(|e| e.into_inner());
                    if self.read_arm_wanted.load(Ordering::Acquire) != id {
                        return Ok(());
                    }
                    let Some(fd) = fd.upgrade() else {
                        return Ok(());
                    };
                    let res = if persistent {
                        socket_result(fd.watch_inet_persistent(
                            Interest::Read,
                            Arc::downgrade(self),
                            id,
                        ))
                    } else {
                        socket_result(fd.watch_inet(Interest::Read, Arc::downgrade(self), id))
                    };
                    if res.is_err() {
                        // Unconditionally cancel any prior read registration (e.g. a persistent
                        // watch whose deferred Cancel was skipped by this newer generation) so it
                        // cannot spin-wake in `io_poller`.
                        fd.cancel(Interest::Read);
                    }
                    drop(fd);
                    res
                };
                if let Err(reason) = res {
                    let mut st = self.state();
                    if st.armed[Interest::Read as usize] != Some(id) {
                        return Ok(());
                    }
                    st.armed[Interest::Read as usize] = None;
                    self.read_persistent.store(false, Ordering::Release);
                    self.read_arm_wanted.store(0, Ordering::Release);
                    match failure {
                        ReadWatchFailure::Async => {
                            self.fail_read(&mut st, reason, true);
                        }
                        ReadWatchFailure::Sync { caller_serial } => {
                            let mut removed_caller = false;
                            let recv = st.recv.take();
                            for op in st.accepts.drain(..).chain(recv) {
                                if caller_serial == Some(op.serial) {
                                    removed_caller = true;
                                } else {
                                    op.error(self.port, reason);
                                }
                            }
                            if st.opts.active != Active::No {
                                let error = if self.protocol == Protocol::Tcp {
                                    crate::atom!("tcp_error")
                                } else {
                                    crate::atom!("udp_error")
                                };
                                scheduler::send_external(st.owner, |f| {
                                    heap::make_tuple(
                                        f,
                                        &[error, self.port, crate::atom::atom(reason)],
                                    )
                                });
                                st.opts.active = Active::No;
                            }
                            if caller_serial.is_some() && !removed_caller {
                                return Ok(());
                            }
                        }
                    }
                    return Err(reason);
                }
                Ok(())
            }
            ReadWatchAction::Cancel { fd } => {
                self.apply_cancel_read_watch(fd);
                Ok(())
            }
        }
    }

    fn watch_write(self: &Arc<Self>, wr: &mut WriteState, needed: bool) -> Result<()> {
        if !needed {
            Self::cancel_write_watch(wr);
            return Ok(());
        }
        if wr.armed.is_some() {
            return Ok(());
        }
        let persistent = self.wants_persistent_write(wr);
        let Some(fd) = wr.fd.as_ref() else {
            return Ok(());
        };
        wr.next_watch = wr.next_watch.wrapping_add(1);
        let id = wr.next_watch;
        if persistent {
            socket_result(fd.watch_inet_persistent(Interest::Write, Arc::downgrade(self), id))?;
        } else {
            socket_result(fd.watch_inet(Interest::Write, Arc::downgrade(self), id))?;
        }
        wr.armed = Some(id);
        Ok(())
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn ready_persistent(self: &Arc<Self>, interest: Interest, id: u64) {
        if matches!(interest, Interest::Read) {
            enum PassiveCheck {
                ProbeThenDisarm(Arc<SocketFd>),
                Apply(Option<std::sync::Weak<SocketFd>>, ReadWatchAction),
            }
            let step = {
                let mut st = self.state();
                if st.armed[Interest::Read as usize] != Some(id) {
                    return;
                }
                let wanted_before = st.recv.is_some() || st.opts.active != Active::No;
                if !wanted_before {
                    if !st.passive_wake_seen {
                        st.passive_wake_seen = true;
                        return;
                    }
                    match st.fd.as_ref().cloned() {
                        Some(fd) => PassiveCheck::ProbeThenDisarm(fd),
                        None => PassiveCheck::Apply(
                            self.prepare_cancel_read_watch(&mut st),
                            ReadWatchAction::None,
                        ),
                    }
                } else {
                    self.pump_read(&mut st, None);
                    if st.phase != Phase::Closed && st.can_read(self.protocol) && !st.eof {
                        // Stay persistently armed across `{active, true/N/once}` and
                        // `gen_tcp:recv` turnarounds with zero `epoll_ctl` syscalls.
                        return;
                    }
                    // Transitioned out of readable state (EOF, error, or closed):
                    // disarm the persistent registration, then schedule one-shot if still needed.
                    let cancel_fd = self.prepare_cancel_read_watch(&mut st);
                    let next_action = self.prepare_schedule_read(&mut st);
                    PassiveCheck::Apply(cancel_fd, next_action)
                }
            };
            let (cancel_fd, next_action) = match step {
                PassiveCheck::ProbeThenDisarm(fd) => {
                    // Run nonblocking `poll(0)` OUTSIDE `self.state()` so a CFS preemption
                    // during the syscall can never stall the owner process in `setopts`/`recv`.
                    let mut pfd = libc::pollfd {
                        fd: fd.as_raw_fd(),
                        events: libc::POLLIN,
                        revents: 0,
                    };
                    let still_readable = loop {
                        let rc = unsafe { libc::poll(&mut pfd, 1, 0) };
                        if rc < 0
                            && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR)
                        {
                            continue;
                        }
                        break rc != 0;
                    };
                    if !still_readable {
                        return;
                    }
                    let mut st = self.state();
                    if st.armed[Interest::Read as usize] != Some(id)
                        || st.recv.is_some()
                        || st.opts.active != Active::No
                    {
                        return;
                    }
                    // Lazy disarm: kernel reported readiness (pipelined data, EOF, or RST)
                    // while the socket is passive. Disarm without calling `recv()` so any
                    // pending bytes or `ECONNRESET` are preserved for the next `recv`/`setopts`.
                    (self.prepare_cancel_read_watch(&mut st), ReadWatchAction::None)
                }
                PassiveCheck::Apply(cancel_fd, next_action) => (cancel_fd, next_action),
            };
            if let Some(fd) = cancel_fd {
                if matches!(next_action, ReadWatchAction::None) {
                    self.apply_cancel_read_watch(fd);
                }
            }
            let _ = self.apply_read_watch(next_action, ReadWatchFailure::Async);
        } else if matches!(interest, Interest::Write) {
            let mut wr = self.wr();
            if wr.armed != Some(id) {
                return;
            }
            let notify = self.pump_write_wr(&mut wr);
            if self.wants_persistent_write(&wr) {
                // More queued writes remain (either EAGAIN or per-callback fairness cap): keep
                // the persistent EPOLLOUT registration armed with zero `epoll_ctl` syscalls.
                drop(wr);
                if let Some(n) = notify {
                    let mut st = self.state();
                    self.notify_write_error(&mut st, n);
                }
                return;
            }
            Self::cancel_write_watch(&mut wr);
            let mut dist_disc = false;
            if let Err(reason) = self.schedule_write_wr(&mut wr) {
                self.fail_write_wr(&mut wr, reason);
                dist_disc = true;
            }
            drop(wr);
            if let Some(n) = notify {
                let mut st = self.state();
                self.notify_write_error(&mut st, n);
            } else if dist_disc {
                let mut st = self.state();
                Self::disconnect_distribution(&mut st);
            }
            self.finish_flush();
        }
    }

    pub(crate) fn ready(self: &Arc<Self>, interest: Interest, id: u64) {
        if matches!(interest, Interest::Read) {
            let action = {
                let mut st = self.state();
                let armed = &mut st.armed[Interest::Read as usize];
                // Cancellation may race with a callback already taken by the poller.
                // A stale callback cannot clear or consume a newer registration.
                if *armed != Some(id) {
                    return;
                }
                *armed = None;
                self.read_persistent.store(false, Ordering::Release);
                self.read_arm_wanted.store(0, Ordering::Release);
                if st.phase == Phase::Listen {
                    self.accept_ready(&mut st);
                } else {
                    self.pump_read(&mut st, None);
                }
                self.prepare_schedule_read(&mut st)
            };
            let _ = self.apply_read_watch(action, ReadWatchFailure::Async);
            return;
        }
        // Write readiness: fast path locks only `wr` when no async connect is pending.
        let mut wr = self.wr();
        if wr.armed != Some(id) {
            return;
        }
        if wr.connecting {
            drop(wr);
            let read_watch = {
                let mut st = self.state();
                let mut wr = self.wr();
                if wr.armed != Some(id) {
                    return;
                }
                wr.armed = None;
                let mut read_watch = ReadWatchAction::None;
                if let Some(op) = st.connecting.take() {
                    wr.connecting = false;
                    let result = st.fd().and_then(|fd| socket_result(fd.connect_result()));
                    if result.is_ok() {
                        st.phase = Phase::Connected;
                        read_watch = self.prepare_schedule_read(&mut st);
                    } else {
                        st.phase = Phase::Bound;
                    }
                    match result {
                        Ok(()) => op.send(self.port, |_| Eterm::OK),
                        Err(reason) => op.error(self.port, reason),
                    }
                }
                let notify = self.pump_write_wr(&mut wr);
                if let Err(reason) = self.schedule_write_wr(&mut wr) {
                    self.fail_write_wr(&mut wr, reason);
                    Self::disconnect_distribution(&mut st);
                }
                drop(wr);
                if let Some(n) = notify {
                    self.notify_write_error(&mut st, n);
                }
                read_watch
            };
            let _ = self.apply_read_watch(read_watch, ReadWatchFailure::Async);
            self.finish_flush();
            return;
        }
        wr.armed = None;
        let notify = self.pump_write_wr(&mut wr);
        let mut dist_disc = false;
        if let Err(reason) = self.schedule_write_wr(&mut wr) {
            self.fail_write_wr(&mut wr, reason);
            dist_disc = true;
        }
        drop(wr);
        if let Some(n) = notify {
            let mut st = self.state();
            self.notify_write_error(&mut st, n);
        } else if dist_disc {
            let mut st = self.state();
            Self::disconnect_distribution(&mut st);
        }
        self.finish_flush();
    }

    fn accept_ready(&self, st: &mut State) {
        // A bounded batch lets other readable fds and timers make progress.
        for _ in 0..32 {
            // A scheduler may have marked the caller dead but still be waiting
            // for this lock to cancel the request. Leave its connection in the backlog.
            let Some(front) = st.accepts.front() else {
                break;
            };
            if front.accept_monitor.is_some()
                && scheduler::lookup(front.caller.pid_id())
                    .is_none_or(|proc| !proc.sh.alive.load(Ordering::Acquire))
            {
                st.accepts.pop_front();
                continue;
            }
            let Some(fd) = st.fd.as_ref() else { break };
            let accepted = fd.accept();
            if accepted.as_ref().is_err_and(would_block) {
                break;
            }
            let Some(mut op) = st.accepts.pop_front() else {
                break;
            };
            op.stop_accept_monitor();
            match accepted {
                Ok(fd) => {
                    let owner = op.caller;
                    let port = crate::port::accept_inet(owner, |tag| {
                        let driver = Self::new(tag, owner, self.protocol);
                        let mut child = driver.state();
                        let mut child_wr = driver.wr();
                        let fd = Arc::new(fd);
                        child.fd = Some(Arc::clone(&fd));
                        child_wr.fd = Some(fd);
                        child.phase = Phase::Connected;
                        child.family = st.family;
                        child_wr.family = st.family;
                        // prim_inet:accept_opts/3 installs active and socket
                        // options after receiving the newly accepted port.
                        child.opts = st.opts.clone();
                        child.opts.active = Active::No;
                        child_wr.sync_opts(&child.opts);
                        drop(child_wr);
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
        #[cfg(target_os = "linux")]
        {
            st.passive_wake_seen = false;
        }
        self.deliver_frames(st, caller_proc.as_deref_mut());
        if st.recv.is_none() && st.opts.active == Active::No {
            return;
        }
        if st.eof {
            if let Some(reason) = self.take_delayed_close_recv(st) {
                if let Some(op) = st.recv.take() {
                    op.error(self.port, reason);
                }
            } else {
                self.fail_read(st, "closed", true);
            }
            return;
        }
        if self.protocol == Protocol::Udp {
            self.pump_udp(st, caller_proc);
            return;
        }
        // Drain up to `MAX_TCP_READ_ITERS` (4) full 32 KiB TCP chunks (128 KiB cap for
        // cross-socket fairness) under one driver lock and one batched owner wakeup; break
        // immediately on any short read so light/uncontended traffic pays zero extra `recv`
        // syscalls. Use a 1-slot thread-local read buffer, an empty carrier-backed binary
        // (`ReadBuf`; re-entry/teardown falls back to `pump_read_tcp_fallback` with a 16 KiB
        // stack buffer): a large raw binary chunk (at least half the buffer) is handed over as
        // it is, zero-copy, a binary with the buffer's spare room for in-place appends; smaller
        // chunks are copied out and the buffer is kept for the next read.
        const READ_BUF_LEN: usize = 32768;
        thread_local! {
            static TCP_READ_BUF: std::cell::RefCell<Option<ReadBuf>> =
                const { std::cell::RefCell::new(None) };
        }
        let read_limit = st.read_limit();
        let mut batch_owner: BatchOwner = None;
        let used_tls = TCP_READ_BUF
            .try_with(|cell| {
                let Ok(mut slot) = cell.try_borrow_mut() else {
                    return false;
                };
                for _ in 0..MAX_TCP_READ_ITERS {
                    if st.recv.is_none() && st.opts.active == Active::No {
                        break;
                    }
                    if st.fd.is_none() {
                        break;
                    }
                    if let Some(want) = st.fill_length(fill_min()) {
                        match self.pump_fill(st, want, read_limit, caller_proc.as_deref_mut(), &mut batch_owner) {
                            FillRead::More => continue,
                            FillRead::Stop => break,
                        }
                    }
                    let Some(fd) = st.fd.as_ref() else { break };
                    let mut buf = slot.take().unwrap_or_else(|| ReadBuf::new(READ_BUF_LEN));
                    let cap = buf.capacity().min(read_limit);
                    let res = fd.recv_into_uninit(buf.spare(cap)).map(|b| b.len());
                    match res {
                        Ok(0) => {
                            *slot = Some(buf);
                            flush_batched(&mut batch_owner);
                            self.fail_read(st, self.eof_reason(), true);
                            break;
                        }
                        Ok(n) => {
                            let full = n == cap;
                            let raw_bin = st.inbuf_empty()
                                && st.packet() == Ty::Raw
                                && st.recv.as_ref().is_none_or(|op| op.length == 0);
                            if raw_bin
                                && st.opts.binary
                                && st.distribution.is_none()
                                && n >= buf.capacity() / 2
                            {
                                self.deliver(
                                    st,
                                    Payload::Owned(buf.filled(n)),
                                    caller_proc.as_deref_mut(),
                                    Some(&mut batch_owner),
                                );
                            } else {
                                // SAFETY: `recv_into_uninit` initialized the first `n` bytes.
                                let bytes = unsafe { buf.read(n) };
                                self.deliver_tcp_slice(
                                    st,
                                    bytes,
                                    raw_bin,
                                    caller_proc.as_deref_mut(),
                                    &mut batch_owner,
                                );
                                *slot = Some(buf);
                            }
                            if !full {
                                break;
                            }
                        }
                        Err(e) if would_block(&e) => {
                            *slot = Some(buf);
                            break;
                        }
                        Err(e) => {
                            *slot = Some(buf);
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

    /// A passive read of a TCP socket that only notes EOF (as `gen_tcp:recv` would see it).
    #[cfg(test)]
    fn pump_read_eof_probe(&self, st: &mut State) {
        let mut byte = [std::mem::MaybeUninit::uninit()];
        if let Some(fd) = st.fd.as_ref() {
            if let Ok(b) = fd.recv_into_uninit(&mut byte) {
                if b.is_empty() {
                    self.fail_read(st, "closed", false);
                }
            }
        }
    }

    /// One read of a passive raw `recv(want)` into its [`Fill`], which becomes the reply
    /// once full (no copy). A short read waits for more; EOF and errors end the read as
    /// any read does, the bytes so far staying unread input (`State::spill`).
    fn pump_fill(
        &self,
        st: &mut State,
        want: usize,
        read_limit: usize,
        caller_proc: Option<&mut Process>,
        batch_owner: &mut BatchOwner,
    ) -> FillRead {
        if st.fill.as_ref().is_some_and(|f| f.want != want) {
            st.spill();
            return FillRead::More;
        }
        let fill = st.fill.get_or_insert_with(|| Fill {
            buf: ReadBuf::new(want),
            filled: 0,
            want,
        });
        let Some(fd) = st.fd.as_ref() else {
            return FillRead::Stop;
        };
        let cap = (fill.want - fill.filled).min(read_limit);
        match fd.recv_into_uninit(fill.buf.spare_at(fill.filled, cap)).map(|b| b.len()) {
            Ok(0) => {
                flush_batched(batch_owner);
                self.fail_read(st, self.eof_reason(), true);
                FillRead::Stop
            }
            Ok(n) => {
                fill.filled += n;
                if fill.filled == fill.want {
                    let fill = st.fill.take().expect("the fill just read into");
                    self.deliver(st, Payload::Owned(fill.buf.filled(want)), caller_proc, Some(batch_owner));
                }
                if n == cap {
                    FillRead::More
                } else {
                    FillRead::Stop
                }
            }
            Err(e) if would_block(&e) => FillRead::Stop,
            Err(e) => {
                flush_batched(batch_owner);
                self.fail_read(st, errno(&e), true);
                FillRead::Stop
            }
        }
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
        } else if st.inbuf_empty() {
            // Frame directly from the recv buffer without copying into `st.inbuf`;
            // only a trailing partial frame (if any) is buffered.
            let consumed = self.deliver_slice_batched(st, bytes, caller_proc, batch_owner);
            if consumed < bytes.len() {
                st.inbuf_append(&bytes[consumed..]);
            }
        } else {
            st.inbuf_append(bytes);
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
        let buf_len = fallback.len().min(st.read_limit());
        for _ in 0..MAX_TCP_READ_ITERS {
            if st.recv.is_none() && st.opts.active == Active::No {
                break;
            }
            let Some(fd) = st.fd.as_ref() else { break };
            match fd.recv_into_uninit(&mut fallback[..buf_len]) {
                Ok([]) => {
                    flush_batched(batch_owner);
                    self.fail_read(st, self.eof_reason(), true);
                    break;
                }
                Ok(bytes) => {
                    let full = bytes.len() == buf_len;
                    let raw_bin = st.inbuf_empty()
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
        // A fill that the pending recv still reads into stays a fill (its bytes are the head
        // of that recv's reply, nothing to deliver yet); any other fill is unread input now.
        let page = fill_min();
        if st.fill.as_ref().is_some_and(|f| st.fill_length(page) == Some(f.want)) {
            return;
        }
        st.spill();
        if st.inbuf_empty() {
            return;
        }
        let mut remaining = std::mem::take(&mut st.inbuf);
        let pos = std::mem::replace(&mut st.inbuf_pos, 0);
        let offset = self.deliver_slice_batched(st, &remaining[pos..], caller_proc, batch_owner);
        let new_pos = pos + offset;
        if new_pos >= remaining.len() {
            if remaining.capacity() > 65536 {
                remaining = Vec::new();
            } else {
                remaining.clear();
            }
            st.inbuf = remaining;
            st.inbuf_pos = 0;
        } else {
            st.inbuf = remaining;
            st.inbuf_pos = new_pos;
        }
    }

    fn deliver_slice_batched(
        &self,
        st: &mut State,
        buf: &[u8],
        mut caller_proc: Option<&mut Process>,
        batch_owner: &mut BatchOwner,
    ) -> usize {
        let mut offset = 0;
        let packet_size = st.opts.packet_size;
        let line_delim = st.opts.line_delim;
        while offset < buf.len() && (st.recv.is_some() || st.opts.active != Active::No) {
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
        mut payload: Payload<'_>,
        caller_proc: Option<&mut Process>,
        batch_owner: Option<&mut BatchOwner>,
    ) {
        let size = match &payload {
            Payload::Bytes(b) | Payload::Http(b, _) | Payload::Datagram(_, b) => b.len(),
            Payload::Owned(b) => b.len(),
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
        let owner = st.owner;
        if batch_owner.as_ref().is_none_or(|b| b.is_none()) {
            if let Some(p) = caller_proc {
                if p.pid() == owner {
                    let mut payload_opt = Some(payload);
                    if scheduler::try_deliver_self_direct(p, |alloc| {
                        let payload = payload_opt.take().expect("payload");
                        if let Payload::Datagram(Address::Ip(addr), bytes) = payload {
                            let ip = ip_term(alloc, addr);
                            let data = data_term(alloc, bytes, binary);
                            heap::make_tuple(
                                alloc,
                                &[
                                    ty,
                                    self.port,
                                    ip,
                                    Eterm::small(i64::from(addr.port())),
                                    data,
                                ],
                            )
                        } else {
                            let data = payload.term(alloc, st, binary, true);
                            heap::make_tuple(alloc, &[ty, self.port, data])
                        }
                    }) {
                        match st.opts.active {
                            Active::Once => st.opts.active = Active::No,
                            Active::Count(n) if n <= 1 => {
                                st.opts.active = Active::No;
                                if !scheduler::try_deliver_self_direct(p, |alloc| {
                                    heap::make_tuple(alloc, &[self.protocol.passive(), self.port])
                                }) {
                                    if let Some(batch) = batch_owner {
                                        let passive_tag = self.protocol.passive();
                                        let port = self.port;
                                        push_batched_with(batch, owner, 4, |f| {
                                            heap::make_tuple(f, &[passive_tag, port])
                                        });
                                    } else {
                                        self.passive(owner);
                                    }
                                }
                            }
                            Active::Count(n) => st.opts.active = Active::Count(n - 1),
                            _ => {}
                        }
                        return;
                    }
                    payload = payload_opt.expect("payload");
                }
            }
        }
        let cap_words = match &payload {
            Payload::Bytes(b) if binary => {
                // 4 words for `{tcp, Port, Data}` + either HeapBin (<=64B) or ProcBin (3 words).
                4 + if b.len() <= 64 {
                    2 + b.len().div_ceil(8)
                } else {
                    3
                }
            }
            // `{tcp, Port, Data}` + a ProcBin (an owned chunk is at least half a read buffer).
            Payload::Owned(_) if binary => 4 + 3,
            _ => 0,
        };
        let port = self.port;
        let build_msg = |f: &mut HeapFrag| {
            if let Payload::Datagram(Address::Ip(addr), bytes) = payload {
                let ip = ip_term(f, addr);
                let data = data_term(f, bytes, binary);
                heap::make_tuple(
                    f,
                    &[
                        ty,
                        port,
                        ip,
                        Eterm::small(i64::from(addr.port())),
                        data,
                    ],
                )
            } else {
                let data = payload.term(f, st, binary, true);
                heap::make_tuple(f, &[ty, port, data])
            }
        };
        if let Some(batch) = batch_owner {
            push_batched_with(batch, owner, cap_words, build_msg);
            match st.opts.active {
                Active::Once => st.opts.active = Active::No,
                Active::Count(n) if n <= 1 => {
                    st.opts.active = Active::No;
                    let passive_tag = self.protocol.passive();
                    push_batched_with(batch, owner, 4, |f| {
                        heap::make_tuple(f, &[passive_tag, port])
                    });
                }
                Active::Count(n) => st.opts.active = Active::Count(n - 1),
                _ => {}
            }
        } else {
            let msg = OwnedTerm::build_with_capacity(cap_words, build_msg);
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

    fn fail_read(&self, st: &mut State, reason: &str, notify_active: bool) {
        let reason = if self.protocol == Protocol::Tcp
            && (reason == "epipe"
                || (reason == "econnreset"
                    && st.opts.numeric.get(&SHOW_ECONNRESET).copied().unwrap_or(0) == 0))
        {
            "closed"
        } else {
            reason
        };
        st.eof = true;
        Self::disconnect_distribution(st);
        if self.should_disconnect_passive_tcp(st) {
            st.inbuf_clear();
            let mut wr = self.wr();
            wr.delayed_close_send =
                (reason == "closed" && !wr.busy && !wr.sending_file()).then_some("closed");
            self.disconnect_passive_tcp(st, &mut wr);
        }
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
            // `tcp_recv_error`: the port ends with the error, a close with `normal`.
            let exit = if reason == "closed" { Eterm::NORMAL } else { crate::atom::atom(reason) };
            self.send_closed(st, closed, exit);
        }
    }

    fn should_disconnect_passive_tcp(&self, st: &State) -> bool {
        self.protocol == Protocol::Tcp
            && st.opts.active == Active::No
            && st.phase == Phase::Connected
            && st.opts.exit_on_close()
            && st.distribution.is_none()
            && (!st.ignore_fd || st.from_fdopen)
    }

    fn take_delayed_close_recv(&self, st: &mut State) -> Option<&'static str> {
        let reason = st.delayed_close_recv.take()?;
        // An incomplete final frame cannot be delivered after the descriptor closes.
        st.inbuf_clear();
        self.wr().delayed_close_send = None;
        Some(reason)
    }

    fn disconnect_passive_tcp(&self, st: &mut State, wr: &mut WriteState) {
        st.phase = Phase::Disconnected;
        let _ = self.prepare_cancel_read_watch(st);
        Self::cancel_write_watch(wr);
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let interrupt_sendfile = wr.sendfile.as_ref().is_some_and(|transfer| transfer.in_flight);
        self.fail_write_wr(wr, "closed");
        wr.pending_shutdown = None;
        wr.fd = None;
        self.notify_empty_out_q(wr);
        let Some(fd) = st.fd.take() else { return };
        // Retire this fd before replying to the passive receive. No driver holds
        // a strong reference after this transition. A running read arm retires
        // its remaining reference after completing the stale registration.
        fd.detach_shared();
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if interrupt_sendfile {
            let _ = fd.shutdown(libc::SHUT_RDWR);
        }
        if st.opts.linger.0 != 0 && st.opts.linger.1 != 0 {
            crate::nif::submit_dirty(crate::nif::DirtyKind::Io, move || drop(fd));
        }
    }

    pub(crate) fn serial(&self) -> u64 {
        self.serial
    }

    /// Whether the port is ending after an active close with `exit_on_close` (`driver_exit`,
    /// with [`Self::exit_reason`]: `normal` after a close, the POSIX error after a read
    /// error). Set under the same `state` lock that marks the distribution input closed, so
    /// the connection's reader, which reads that under `state`, sees this too.
    pub(crate) fn exiting(&self) -> bool {
        self.exiting.load(Ordering::Acquire)
    }

    /// The reason the port ends with once [`Self::exiting`]: `normal`, or a read error's.
    pub(crate) fn exit_reason(&self) -> Eterm {
        Eterm(self.exit_reason.load(Ordering::Acquire))
    }

    /// `{tcp_closed, Port}` (or `udp_closed`) to the owner, once per socket as ERTS's
    /// `tcp_closed_message` sends it. A TCP port with `exit_on_close` (the default) then
    /// ends with `reason`, as `driver_exit` ends it in ERTS (`normal` after a close, the POSIX
    /// error after a read error): later requests on it fail (`{error, einval}`), and its owner
    /// gets no exit signal, also when trapping exits (other linked processes get
    /// `{'EXIT', Port, Reason}`; see `port::driver_exit`). SSL relies on that: after a `tcp_closed` that came while it was
    /// passive, it learns of the close from `setopts(Socket, [{active, N}])` failing.
    fn send_closed(&self, st: &mut State, closed: Eterm, reason: Eterm) {
        st.opts.active = Active::No;
        if self.protocol == Protocol::Tcp {
            if st.close_sent {
                return;
            }
            st.close_sent = true;
        }
        scheduler::send_external(st.owner, |f| heap::make_tuple(f, &[closed, self.port]));
        // A distribution port ends here too, as in ERTS (`driver_exit` after `tcp_closed`);
        // the connection goes down with it (`port::close_distribution`).
        // The check and the two stores are one step: every caller holds the `state` lock
        // (`st`), and only `send_closed` sets `exiting`.
        if self.protocol == Protocol::Tcp && st.opts.exit_on_close() && !self.exiting() {
            self.exit_reason.store(reason.0, Ordering::Release);
            self.exiting.store(true, Ordering::Release);
            // Ending the port takes this driver's locks, which the caller holds: one shared
            // thread ends it. Until then the driver answers as a closed port.
            if let Some(exits) = port_exits() {
                let exit = match self.wr().flushing.clone() {
                    Some(driver) => PortExit::Flushing(driver),
                    None => PortExit::Port(self.port, self.serial, reason),
                };
                let _ = exits.send(exit);
            }
        }
    }

    pub(crate) fn command_with_proc(
        self: &Arc<Self>,
        who: Eterm,
        mut caller_proc: Option<&mut Process>,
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

        // Preserve OTP `nosuspend` precedence: reject busy or closed ports before parsing the
        // send header. The normal `nosuspend == false` fast path skips this entirely.
        if nosuspend {
            let wr = self.wr();
            if wr.closed {
                return Err(Exc::badarg());
            }
            if wr.busy || wr.write_size() >= wr.high_watermark {
                return Ok(false);
            }
        }

        // Parse header & reference before locking `wr` so the critical section only covers the
        // write queue and `send_vectored` syscall (zero contention with concurrent `pump_read`).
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
        let reference = decode_send_tag(header)?;
        let offset = size.len() + header_len;

        let mut wr = self.wr();
        if wr.closed {
            return Err(Exc::badarg());
        }
        if self.protocol == Protocol::Tcp && wr.fd.is_none() {
            let reason = wr.delayed_close_send.take().unwrap_or("enotconn");
            drop(wr);
            write_reply_to(caller_proc, who, &reference, self.port, Err(reason));
            return Ok(true);
        }
        let monitoring = crate::trace::system::port_enabled();
        let busy = (nosuspend || monitoring) && (wr.busy || wr.write_size() >= wr.high_watermark);
        if nosuspend && busy {
            return Ok(false);
        }

        let immediate = wr.out.is_empty() && !wr.connecting && !wr.sending_file();
        let mut notify: Option<WriteErrorNotify> = None;
        // The answer to this send once it is queued; `None` while it waits on a busy port.
        let mut reply: Option<Result<()>> = None;
        if self.protocol == Protocol::Tcp {
            let mut prefix = [0; 4];
            let payload_len = data.len - offset;
            let prefix_len = match packet_prefix(wr.packet, payload_len, &mut prefix) {
                Ok(n) => n,
                Err(reason) => {
                    drop(wr);
                    write_reply_to(caller_proc, who, &reference, self.port, Err(reason));
                    return Ok(true);
                }
            };
            let mut vectors = [IoSlice::new(&[]); VECTOR_COUNT];
            let count = data.vectors(offset, &prefix[..prefix_len], &mut vectors);
            let vectors = &vectors[..count];
            let stat_len = payload_len + prefix_len;
            let mut sent = 0;
            if immediate {
                if let Some(fd) = &wr.fd {
                    match fd.send_vectored(vectors) {
                        Ok(n) if n == stat_len => {
                            wr.send_stat.add(stat_len);
                            drop(wr);
                            drain_inbound_for_self_direct(caller_proc.as_deref_mut(), who);
                            write_reply_to(caller_proc, who, &reference, self.port, Ok(()));
                            return Ok(true);
                        }
                        Ok(n) => sent = n,
                        Err(error) if would_block(&error) => {}
                        Err(error) => {
                            let err = errno(&error);
                            let reply_err = if matches!(err, "epipe" | "econnreset") {
                                if err == "econnreset" && wr.show_econnreset {
                                    "econnreset"
                                } else {
                                    "closed"
                                }
                            } else {
                                err
                            };
                            if err == "econnreset" {
                                wr.saw_econnreset = true;
                            }
                            // Emit `inet_reply` while still holding `wr` so any racing `pump_read`
                            // EOF (which locks `state -> wr`) cannot deliver `tcp_error`/`tcp_closed`
                            // before `inet_reply`; `write_reply_to` takes no driver locks.
                            write_reply_to(caller_proc, who, &reference, self.port, Err(reply_err));
                            // Release `wr` BEFORE acquiring `state` (strict `state -> wr` order).
                            drop(wr);
                            let mut st = self.state();
                            self.notify_write_error(
                                &mut st,
                                if err == "econnreset" {
                                    WriteErrorNotify::ConnReset {
                                        reason: reply_err,
                                        delayed_send: false,
                                    }
                                } else {
                                    WriteErrorNotify::DisconnectDist
                                },
                            );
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
            // As `tcp_sendv`: a send that is queued is answered at once (a write error after
            // that reaches the next send or receive), unless it takes a queue that was not
            // empty to the high watermark. The port is then busy and this sender waits for
            // the queue to drain to the low watermark, or for `send_timeout`. A write queued
            // behind a connect still gets its answer when it is written.
            let answered_now = !wr.connecting;
            wr.out.push_back(Write {
                who: if answered_now { Eterm::NIL } else { who },
                reference: reference.clone(),
                stat_len,
                data: pending,
                sent: 0,
                destination: None,
            });
            if answered_now {
                reply = if wr.busy {
                    wr.blocked.push_back((who, reference.clone()));
                    None
                } else if !immediate && wr.queued_size() >= wr.high_watermark {
                    if wr.send_timeout == 0 {
                        Some(Err("timeout"))
                    } else {
                        wr.busy = true;
                        wr.blocked.push_back((who, reference.clone()));
                        self.arm_send_timeout(&mut wr);
                        None
                    }
                } else {
                    Some(Ok(()))
                };
            }
        } else {
            let mut payload = Bytes(&flat.0[offset..]);
            // Every datagram send names an address, also `gen_udp:send/2` on a connected
            // socket, which names `{any, 0}`. Like `inet_drv`, a connected socket ignores
            // it and sends to its peer (`send`); only an unconnected one sends to the
            // address (`sendto`), whatever the address is. Handing a connected socket the
            // address is an error for the kernel (`0.0.0.0:0`: EINVAL on Linux; any
            // address: EISCONN on the BSDs).
            let named = payload.address(wr.family).map_err(|_| Exc::badarg())?;
            let destination = (!wr.datagram_peer).then_some(named);
            if payload.u32().map_err(|_| Exc::badarg())? != 0 {
                return Err(Exc::badarg());
            }
            let mut prefix = [0; 4];
            let prefix_len = match packet_prefix(wr.packet, payload.0.len(), &mut prefix) {
                Ok(n) => n,
                Err(reason) => {
                    drop(wr);
                    write_reply(who, &reference, self.port, Err(reason));
                    return Ok(true);
                }
            };
            let mut data = Vec::with_capacity(prefix_len + payload.0.len());
            data.extend_from_slice(&prefix[..prefix_len]);
            data.extend_from_slice(payload.0);
            wr.out.push_back(Write {
                who,
                reference: reference.clone(),
                stat_len: data.len(),
                data,
                sent: 0,
                destination,
            });
            if immediate {
                notify = self.pump_write_wr(&mut wr);
            }
        }

        let mut dist_disc = false;
        let queued = if let Err(reason) = self.schedule_write_wr(&mut wr) {
            self.fail_write_wr(&mut wr, reason);
            reply = reply.map(|_| Err(reason));
            dist_disc = true;
            false
        } else if wr.fd.is_none() {
            self.fail_write_wr(&mut wr, "enotconn");
            reply = reply.map(|_| Err("enotconn"));
            dist_disc = true;
            false
        } else {
            true
        };
        drop(wr);
        if let Some(result) = reply {
            drain_inbound_for_self_direct(caller_proc.as_deref_mut(), who);
            write_reply_to(caller_proc, who, &reference, self.port, result);
        }
        if let Some(n) = notify {
            let mut st = self.state();
            self.notify_write_error(&mut st, n);
        } else if dist_disc {
            let mut st = self.state();
            Self::disconnect_distribution(&mut st);
        }
        if busy && queued {
            crate::trace::system::port_backpressure(who, self.port);
        }
        Ok(true)
    }

    /// Synchronous TCP fast path for `prim_inet:send/2,3`: avoids `erlang:monitor/3`,
    /// `port_command` header encode/decode, `{inet_reply}` mailbox roundtrip, and `demonitor/2`
    /// when the socket is idle, non-traced, and accepts the payload synchronously.
    ///
    /// On a partial kernel write (`0 < n < stat_len`), the remainder is queued under the same
    /// `wr` lock with `who = Eterm::NIL` (no stray `{inet_reply}`) and never falls back to resend.
    fn send_sync(self: &Arc<Self>, data_term: Eterm, nosuspend: bool) -> SendSyncOutcome {
        if self.protocol != Protocol::Tcp || self.exiting.load(Ordering::Acquire) {
            return SendSyncOutcome::Fallback;
        }

        let mut flat;
        let mut packed = [std::mem::MaybeUninit::uninit(); PACKED_BYTES];
        let data = match Iodata::borrow(data_term, &mut packed) {
            Some(data) => data,
            None => {
                flat = SendScratch::take_tls();
                if crate::binary::flatten_iolist(data_term, &mut flat.0).is_err() {
                    return SendSyncOutcome::Fallback;
                }
                Iodata::contiguous(&flat.0)
            }
        };

        let mut wr = self.wr();
        if wr.closed || self.exiting.load(Ordering::Acquire) {
            return SendSyncOutcome::Fallback;
        }
        if wr.pending_shutdown.is_some()
            || wr.delay_send
            || wr.has_send_timeout
            || wr.busy
            || wr.connecting
            || wr.sending_file()
            || !wr.out.is_empty()
            || !matches!(wr.packet, 0 | 1 | 2 | 3 | 8)
            || (nosuspend && wr.write_size() >= wr.high_watermark)
        {
            return SendSyncOutcome::Fallback;
        }
        let Some(fd) = wr.fd.as_ref() else {
            return SendSyncOutcome::Fallback;
        };

        let mut prefix = [0u8; 4];
        let prefix_len = match packet_prefix(wr.packet, data.len, &mut prefix) {
            Ok(n) => n,
            Err(_) => return SendSyncOutcome::Fallback,
        };
        let mut vectors = [IoSlice::new(&[]); VECTOR_COUNT];
        let count = data.vectors(0, &prefix[..prefix_len], &mut vectors);
        let vectors = &vectors[..count];
        let stat_len = data.len + prefix_len;

        match fd.send_vectored(vectors) {
            Ok(n) if n == stat_len => {
                wr.send_stat.add(stat_len);
                SendSyncOutcome::Ok
            }
            Ok(0) => SendSyncOutcome::Fallback,
            Err(error) if would_block(&error) => SendSyncOutcome::Fallback,
            Ok(mut sent) => {
                // Bytes [0..sent) are already in the kernel socket buffer; never fall back to
                // Erlang `prim_inet:send`, which would resend from byte 0. Queue the remainder
                // silently (`who = Eterm::NIL`) under the same `wr` lock.
                let mut pending = Vec::with_capacity(stat_len - sent);
                for chunk in vectors {
                    let consumed = sent.min(chunk.len());
                    pending.extend_from_slice(&chunk[consumed..]);
                    sent -= consumed;
                }
                wr.out.push_back(Write {
                    who: Eterm::NIL,
                    reference: SendTag::Ref(0),
                    stat_len,
                    data: pending,
                    sent: 0,
                    destination: None,
                });
                let schedule_err = self.schedule_write_wr(&mut wr).err();
                if let Some(reason) = schedule_err {
                    self.fail_write_wr(&mut wr, reason);
                    drop(wr);
                    let mut st = self.state();
                    Self::disconnect_distribution(&mut st);
                    return SendSyncOutcome::Error(reason);
                }
                SendSyncOutcome::Ok
            }
            Err(error) => {
                let err = errno(&error);
                let reply_err = if matches!(err, "epipe" | "econnreset") {
                    if err == "econnreset" && wr.show_econnreset {
                        "econnreset"
                    } else {
                        "closed"
                    }
                } else {
                    err
                };
                if err == "econnreset" {
                    wr.saw_econnreset = true;
                }
                drop(wr);
                let mut st = self.state();
                self.notify_write_error(
                    &mut st,
                    if err == "econnreset" {
                        WriteErrorNotify::ConnReset {
                            reason: reply_err,
                            delayed_send: false,
                        }
                    } else {
                        WriteErrorNotify::DisconnectDist
                    },
                );
                SendSyncOutcome::Error(reply_err)
            }
        }
    }

    fn notify_write_error(&self, st: &mut State, notify: WriteErrorNotify) {
        match notify {
            WriteErrorNotify::ConnReset { reason, delayed_send } => {
                if st.phase == Phase::Closed || st.eof {
                    return;
                }
                self.deliver_frames(st, None);
                if st.eof {
                    return;
                }
                if self.should_disconnect_passive_tcp(st) {
                    st.eof = true;
                    let recv = st.recv.take();
                    if recv.is_some() {
                        st.inbuf_clear();
                    } else {
                        st.delayed_close_recv = Some(reason);
                    }
                    {
                        let mut wr = self.wr();
                        wr.delayed_close_send = (delayed_send && recv.is_none()).then_some(reason);
                        self.disconnect_passive_tcp(st, &mut wr);
                    }
                    if let Some(op) = recv {
                        op.error(self.port, reason);
                    }
                } else {
                    self.fail_read(st, "econnreset", true);
                }
            }
            WriteErrorNotify::DisconnectDist => {
                Self::disconnect_distribution(st);
            }
        }
    }

    /// Frees a busy port once its queue is down to the low watermark (`tcp_inet_output`):
    /// the blocked senders get `ok`, as their data is queued.
    fn release_busy(&self, wr: &mut WriteState) {
        if !wr.busy || wr.sending_file() || wr.queued_size() > wr.low_watermark {
            return;
        }
        wr.busy = false;
        wr.send_timer = None;
        for (who, reference) in wr.blocked.drain(..) {
            write_reply(who, &reference, self.port, Ok(()));
        }
    }

    /// Starts the `send_timeout` timer of the first blocked sender.
    fn arm_send_timeout(self: &Arc<Self>, wr: &mut WriteState) {
        wr.send_timer = None;
        if wr.send_timeout == u32::MAX {
            return;
        }
        if let Ok(poller) = io_poller::timer_poller() {
            let serial = scheduler::new_ref_id();
            let timer = poller.timeout_inet(
                Duration::from_millis(u64::from(wr.send_timeout)),
                Arc::downgrade(self),
                serial,
            );
            wr.send_timer = Some((serial, timer));
        }
    }

    /// `send_timeout` of the first blocked sender (`tcp_inet_send_timeout`): it gets
    /// `{error, timeout}` and the port is no longer busy, its data still queued. With
    /// `send_timeout_close` the socket closes: an active one tells its owner (`tcp_closed`)
    /// and, with `exit_on_close`, the port ends. Other blocked senders, which ERTS would
    /// resume, queue again: the next one waits on its own timeout while the queue is full.
    fn send_timed_out(self: &Arc<Self>, serial: u64) -> bool {
        let close = {
            let mut wr = self.wr();
            if wr.send_timer.as_ref().is_none_or(|(s, _)| *s != serial) {
                return false;
            }
            wr.send_timer = None;
            wr.busy = false;
            if let Some((who, reference)) = wr.blocked.pop_front() {
                write_reply(who, &reference, self.port, Err("timeout"));
            }
            if wr.send_timeout_close {
                true
            } else {
                if !wr.blocked.is_empty() {
                    if wr.queued_size() >= wr.high_watermark {
                        wr.busy = true;
                        self.arm_send_timeout(&mut wr);
                    } else {
                        for (who, reference) in wr.blocked.drain(..) {
                            write_reply(who, &reference, self.port, Ok(()));
                        }
                    }
                }
                false
            }
        };
        if close {
            let ended = {
                let mut st = self.state();
                if st.phase != Phase::Closed && st.opts.active != Active::No {
                    self.send_closed(&mut st, crate::atom!("tcp_closed"), Eterm::NORMAL);
                }
                self.exiting.load(Ordering::Acquire)
            };
            // A flushing port is out of the port table: `driver_exit` cannot end it, so it
            // closes here as well.
            if !ended || self.wr().flushing.is_some() {
                self.close();
            }
        }
        true
    }

    fn pump_write_wr(self: &Arc<Self>, wr: &mut WriteState) -> Option<WriteErrorNotify> {
        let mut batch_owner: BatchOwner = None;
        let notify = if self.protocol == Protocol::Tcp {
            self.pump_write_tcp(wr, &mut batch_owner)
        } else {
            self.pump_write_udp(wr, &mut batch_owner)
        };
        flush_batched(&mut batch_owner);
        self.release_busy(wr);
        if wr.out.is_empty() && !wr.sending_file() {
            if let (Some(how), Some(fd)) = (wr.pending_shutdown.take(), wr.fd.as_ref()) {
                let _ = fd.shutdown(how);
            }
            self.notify_empty_out_q(wr);
        }
        notify
    }

    fn notify_empty_out_q(&self, wr: &mut WriteState) {
        for pid in wr.flush_waiters.drain(..) {
            scheduler::send_external(pid, |f| {
                heap::make_tuple(f, &[crate::atom!("empty_out_q"), self.port])
            });
        }
    }

    fn pump_write_tcp(
        self: &Arc<Self>,
        wr: &mut WriteState,
        batch_owner: &mut BatchOwner,
    ) -> Option<WriteErrorNotify> {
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
        let mut notify = None;
        for _ in 0..MAX_PUMP_SYSCALLS {
            if total_written >= MAX_PUMP_BYTES {
                break;
            }
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            if wr.sendfile.as_ref().is_some_and(|transfer| transfer.preceding_writes == 0) {
                self.dispatch_sendfile(wr);
                break;
            }
            while wr
                .out
                .front()
                .is_some_and(|packet| packet.sent >= packet.data.len())
            {
                if let Some(write) = wr.pop_write() {
                    wr.send_stat.add(write.stat_len);
                    write.reply_batched(self.port, Ok(()), batch_owner);
                }
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                if wr.sendfile.as_ref().is_some_and(|transfer| transfer.preceding_writes == 0) {
                    self.dispatch_sendfile(wr);
                    return notify;
                }
            }
            if wr.out.is_empty() || wr.fd.is_none() {
                break;
            }
            let max_packets = {
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                {
                    wr.sendfile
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
                let Some(fd) = wr.fd.as_ref() else { break };
                let mut slices = [IoSlice::new(&[]); WRITEV_BATCH_MAX];
                let mut count = 0usize;
                let mut batch_bytes = 0usize;
                for packet in wr.out.iter().take(max_packets) {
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
                        let Some(packet) = wr.out.front_mut() else {
                            break;
                        };
                        let left = packet.data.len() - packet.sent;
                        if written >= left {
                            written -= left;
                            if let Some(write) = wr.pop_write() {
                                wr.send_stat.add(write.stat_len);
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
                        if err == "econnreset" && wr.show_econnreset {
                            "econnreset"
                        } else {
                            "closed"
                        }
                    } else {
                        err
                    };
                    let write = wr.pop_write();
                    let delayed_send = !wr.busy
                        && !wr.sending_file()
                        && write.as_ref().is_none_or(|write| write.who == Eterm::NIL);
                    if let Some(write) = write {
                        write.reply_batched(self.port, Err(reply_err), batch_owner);
                    }
                    flush_batched(batch_owner);
                    if is_tcp_reset {
                        if err == "econnreset" {
                            wr.saw_econnreset = true;
                        }
                        self.fail_write_wr(wr, reply_err);
                        notify = Some(if err == "econnreset" {
                            WriteErrorNotify::ConnReset {
                                reason: reply_err,
                                delayed_send,
                            }
                        } else {
                            WriteErrorNotify::DisconnectDist
                        });
                        break;
                    } else {
                        notify = Some(WriteErrorNotify::DisconnectDist);
                    }
                }
            }
        }
        notify
    }

    fn pump_write_udp(
        self: &Arc<Self>,
        wr: &mut WriteState,
        batch_owner: &mut BatchOwner,
    ) -> Option<WriteErrorNotify> {
        let mut notify = None;
        for _ in 0..32 {
            let (Some(fd), Some(packet)) = (&wr.fd, wr.out.front_mut()) else {
                break;
            };
            match fd.send(&packet.data[packet.sent..], 0, packet.destination.as_ref()) {
                Ok(n) => {
                    packet.sent += n;
                    if packet.sent < packet.data.len() {
                        break;
                    }
                    if let Some(write) = wr.pop_write() {
                        wr.send_stat.add(write.stat_len);
                        write.reply_batched(self.port, Ok(()), batch_owner);
                    }
                }
                Err(e) if would_block(&e) => break,
                Err(e) => {
                    let err = errno(&e);
                    if let Some(write) = wr.pop_write() {
                        write.reply_batched(self.port, Err(err), batch_owner);
                    }
                    flush_batched(batch_owner);
                    notify = Some(WriteErrorNotify::DisconnectDist);
                }
            }
        }
        notify
    }

    fn fail_write_wr(&self, wr: &mut WriteState, reason: &'static str) {
        for write in wr.out.drain(..) {
            write.reply(self.port, Err(reason));
        }
        wr.busy = false;
        wr.send_timer = None;
        for (who, reference) in wr.blocked.drain(..) {
            write_reply(who, &reference, self.port, Err(reason));
        }
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = wr.sendfile.take() {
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
        let mut wr = self.wr();
        if wr.sending_file() {
            return Err("ebusy");
        }
        let file = socket_result(crate::prim_file::duplicate_sendfile_source(source, caller))?;
        let socket = socket_result(st.fd()?.duplicate_for_sendfile())?;
        wr.sendfile = Some(Sendfile {
            caller,
            id: scheduler::new_ref_id(),
            handles: Arc::new(SendfileHandles { file, socket }),
            offset,
            remaining: if length == 0 { max } else { length },
            sent: 0,
            preceding_writes: wr.out.len(),
            in_flight: false,
        });
        if wr.out.is_empty() {
            self.dispatch_sendfile(&mut wr);
        }
        if let Err(reason) = self.schedule_write_wr(&mut wr) {
            wr.sendfile = None;
            return Err(reason);
        }
        Ok(())
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn dispatch_sendfile(self: &Arc<Self>, wr: &mut WriteState) {
        let transfer = wr.sendfile.as_mut().expect("pending sendfile");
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
        let mut wr = self.wr();
        let Some(transfer) = wr.sendfile.as_mut().filter(|transfer| transfer.id == id) else {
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
        let mut notify = None;
        if let Some(result) = result {
            if let Ok(sent) = result {
                wr.send_stat.add(sent as usize);
            }
            let transfer = wr.sendfile.take().expect("completed sendfile");
            transfer.reply(self.port, result);
            notify = self.pump_write_wr(&mut wr);
        }
        let mut dist_disc = false;
        if let Err(error) = self.schedule_write_wr(&mut wr) {
            self.fail_write_wr(&mut wr, error);
            dist_disc = true;
        }
        drop(wr);
        if let Some(n) = notify {
            let mut st = self.state();
            self.notify_write_error(&mut st, n);
        } else if dist_disc {
            let mut st = self.state();
            Self::disconnect_distribution(&mut st);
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
                if st
                    .fd
                    .as_ref()
                    .is_some_and(|fd| fd.set_linger(linger.0 != 0, linger.1 as i32).is_err())
                {
                    // inet_drv ignores failures for SO_LINGER.
                    return Ok(());
                }
                st.opts.linger = linger;
            }
            #[cfg(not(target_arch = "wasm32"))]
            ADD_MEMBERSHIP | DROP_MEMBERSHIP => {
                // prim_inet:enc_value_2(membership, ...): family, index, group,
                // then (IPv4 only) interface address. Membership is an action,
                // never a scalar option to cache or replay.
                if self.protocol != Protocol::Udp || value != u32::from(st.family) {
                    return Err("einval");
                }
                let index = b.u32()?;
                let fd = st.fd()?;
                match st.family {
                    1 => {
                        let opt = if key == ADD_MEMBERSHIP { libc::IP_ADD_MEMBERSHIP } else { libc::IP_DROP_MEMBERSHIP };
                        let group = Ipv4Addr::from(b.fixed::<4>()?);
                        let interface = Ipv4Addr::from(b.fixed::<4>()?);
                        socket_result(fd.membership_v4(opt, group, interface, index))?;
                    }
                    2 => {
                        let opt = if key == ADD_MEMBERSHIP { super::IPV6_JOIN_GROUP } else { super::IPV6_LEAVE_GROUP };
                        let group = Ipv6Addr::from(b.fixed::<16>()?);
                        socket_result(fd.membership_v6(opt, group, index))?;
                    }
                    _ => return Err("einval"),
                }
            }
            key if kernel_opt(st.family, key).is_some() || local_opt(key).is_some() => {
                if !local_opt_applies(self.protocol, key) {
                    return Ok(());
                }
                if st.family == 5
                    && kernel_opt(st.family, key).is_some_and(|(lvl, _)| lvl != libc::SOL_SOCKET)
                {
                    return Ok(());
                }
                if let Some(fd) = &st.fd {
                    apply_family_opt(fd, st.family, key, value)?;
                }
                // `inet_drv` keeps `buffer` at least 1 and the watermarks ordered: a high
                // mark below the low one lowers it, and a low mark above the high one raises it.
                let value = if key == BUFFER { value.max(1) } else { value };
                st.opts.set_numeric(key, value);
                match key {
                    HIGH_WATERMARK
                        if st.opts.numeric.get(&LOW_WATERMARK).copied().unwrap_or(DEFAULT_LOW_WATERMARK)
                            > value =>
                    {
                        st.opts.set_numeric(LOW_WATERMARK, value);
                    }
                    LOW_WATERMARK
                        if st.opts.numeric.get(&HIGH_WATERMARK).copied().unwrap_or(DEFAULT_HIGH_WATERMARK)
                            < value =>
                    {
                        st.opts.set_numeric(HIGH_WATERMARK, value);
                    }
                    // Without an explicit `buffer`, `recbuf` raises it to the receive buffer
                    // size (`INET_OPT_RCVBUF` in `inet_set_opts`); a datagram socket caps it.
                    RCVBUF if !st.opts.numeric.contains_key(&BUFFER) => {
                        if self.protocol == Protocol::Udp {
                            let capped = value.min(65536);
                            let cur = st.opts.auto_buffer.unwrap_or(DEFAULT_TCP_BUFFER);
                            if capped > cur {
                                st.opts.auto_buffer = Some(capped);
                            }
                        } else if value > st.opts.auto_buffer.unwrap_or(DEFAULT_TCP_BUFFER) {
                            st.opts.auto_buffer = Some(value);
                        }
                    }
                    _ => {}
                }
            }
            _ => return Err("einval"),
        }
        Ok(())
    }
}

impl WriteState {
    fn sync_opts(&mut self, opts: &Options) {
        self.packet = opts.packet;
        self.show_econnreset = opts.numeric.get(&SHOW_ECONNRESET).copied().unwrap_or(0) != 0;
        self.delay_send = opts.numeric.get(&DELAY_SEND).copied().unwrap_or(0) != 0;
        self.send_timeout = opts.numeric.get(&SEND_TIMEOUT).copied().unwrap_or(u32::MAX);
        self.has_send_timeout = self.send_timeout != u32::MAX;
        self.send_timeout_close = opts.numeric.get(&SEND_TIMEOUT_CLOSE).copied().unwrap_or(0) != 0;
        self.high_watermark =
            opts.numeric.get(&HIGH_WATERMARK).copied().unwrap_or(DEFAULT_HIGH_WATERMARK);
        self.low_watermark =
            opts.numeric.get(&LOW_WATERMARK).copied().unwrap_or(DEFAULT_LOW_WATERMARK);
    }

    fn needs_write(&self) -> bool {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = &self.sendfile {
            return !transfer.in_flight;
        }
        self.connecting || !self.out.is_empty()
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

    /// The bytes queued by sends (`driver_sizeq`), without a file being sent.
    fn queued_size(&self) -> u32 {
        self.out.iter().fold(0u32, |total, p| {
            total.saturating_add((p.data.len() - p.sent).min(u32::MAX as usize) as u32)
        })
    }

    fn write_size(&self) -> u32 {
        let bytes = self.queued_size();
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        if let Some(transfer) = &self.sendfile {
            return bytes.saturating_add(transfer.remaining.min(u64::from(u32::MAX)) as u32);
        }
        bytes
    }
}

impl State {
    #[inline]
    fn inbuf_empty(&self) -> bool {
        self.inbuf_pos >= self.inbuf.len() && self.fill.as_ref().is_none_or(|f| f.filled == 0)
    }

    /// Drops all unread input.
    fn inbuf_clear(&mut self) {
        self.inbuf.clear();
        self.inbuf_pos = 0;
        self.fill = None;
    }

    /// Moves the bytes of `fill` to `inbuf` (empty while `fill` holds bytes) and drops it.
    fn spill(&mut self) {
        let Some(fill) = self.fill.take() else { return };
        if fill.filled > 0 {
            debug_assert!(self.inbuf_pos >= self.inbuf.len());
            self.inbuf.clear();
            self.inbuf_pos = 0;
            // SAFETY: reads initialized the first `filled` bytes.
            self.inbuf.extend_from_slice(unsafe { fill.buf.read(fill.filled) });
        }
    }

    /// The length of the pending passive raw `recv` when it reads into a [`Fill`]: at least a
    /// page (the smallest carrier run; shorter ones are copied as any small binary is) and no
    /// other unread input before it (a `Fill` already holding the head of it counts).
    fn fill_length(&self, page: usize) -> Option<usize> {
        if self.packet() != Ty::Raw || self.distribution.is_some() || self.inbuf_pos < self.inbuf.len() {
            return None;
        }
        let n = self.recv.as_ref()?.length;
        (n >= page).then_some(n)
    }

    fn inbuf_append(&mut self, bytes: &[u8]) {
        self.spill();
        if self.inbuf_pos >= self.inbuf.len() {
            self.inbuf.clear();
            self.inbuf_pos = 0;
        } else if self.inbuf_pos > 0
            && self.inbuf.len().saturating_add(bytes.len()) > self.inbuf.capacity()
        {
            self.inbuf.drain(..self.inbuf_pos);
            self.inbuf_pos = 0;
        }
        self.inbuf.extend_from_slice(bytes);
    }

    fn inbuf_prepend(&mut self, bytes: &[u8]) {
        self.spill();
        let mut unread = Vec::with_capacity(bytes.len() + self.inbuf.len().saturating_sub(self.inbuf_pos));
        unread.extend_from_slice(bytes);
        if self.inbuf_pos < self.inbuf.len() {
            unread.extend_from_slice(&self.inbuf[self.inbuf_pos..]);
        }
        self.inbuf = unread;
        self.inbuf_pos = 0;
    }

    fn fd(&self) -> Result<&SocketFd> {
        self.fd.as_deref().ok_or("exbadport")
    }

    /// The most one TCP read takes: the `buffer` option when set (or raised by `recbuf`), as
    /// `inet_drv` reads at most `i_bufsz` bytes at a time and each read of a raw socket is one
    /// message (cowboy's `dynamic_buffer` and header limits rely on it). Unset, reads keep
    /// their own size.
    fn read_limit(&self) -> usize {
        self.opts
            .numeric
            .get(&BUFFER)
            .copied()
            .or(self.opts.auto_buffer)
            .map_or(usize::MAX, |size| (size as usize).max(1))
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

    fn stats(&self, wr: &WriteState, keys: &[u8], out: &mut ControlReply) -> Result<()> {
        for &key in keys {
            out.push(key);
            let value = match key {
                1 => self.recv_stat.count,
                2 => self.recv_stat.max,
                3 => self.recv_stat.average(),
                4 => 0,
                5 => wr.send_stat.count,
                6 => wr.send_stat.max,
                7 => wr.send_stat.average(),
                8 => wr.write_size(),
                9 | 10 => {
                    let bytes = if key == 9 {
                        self.recv_stat.bytes
                    } else {
                        wr.send_stat.bytes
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

    fn option(&self, proto: Protocol, key: u8, out: &mut ControlReply) -> Result<()> {
        self.option_with(proto, key, out, kernel_opt)
    }

    fn option_with(
        &self,
        proto: Protocol,
        key: u8,
        out: &mut ControlReply,
        resolve_kernel_opt: fn(u8, u8) -> Option<(i32, i32)>,
    ) -> Result<()> {
        if !local_opt_applies(proto, key) {
            return Ok(());
        }
        if key == LINGER {
            if let Some(linger) = self.fd.as_ref().and_then(|fd| fd.get_linger().ok()) {
                out.push(key);
                out.extend(linger.l_onoff.to_be_bytes());
                out.extend(linger.l_linger.to_be_bytes());
            }
            return Ok(());
        }
        let value = match key {
            ACTIVE => match self.opts.active {
                Active::No => 0,
                Active::Yes => 1,
                Active::Once => 2,
                Active::Count(_) => 3,
            },
            MODE => u32::from(self.opts.binary),
            PACKET => self.opts.packet,
            key => {
                if let Some((level, option)) = resolve_kernel_opt(self.family, key) {
                    if self.family == 5 && level != libc::SOL_SOCKET {
                        return Ok(());
                    }
                    // Match OTP `inet_drv.c:inet_fill_opts`: if `getsockopt` fails (or the
                    // socket is not open yet), omit the option. Read the effective value
                    // from the kernel, since it can differ from the value passed to SETOPTS.
                    let Some(value) = self.fd.as_ref().and_then(|fd| fd.get_int(level, option).ok())
                    else {
                        return Ok(());
                    };
                    #[cfg(not(target_arch = "wasm32"))]
                    if key == MULTICAST_IF {
                        // dec_value(mif, ...) consumes four bytes and a 32-bit family tag.
                        out.push(key);
                        out.extend(if self.family == 1 { value.to_ne_bytes() } else { value.to_be_bytes() });
                        out.extend(u32::from(self.family).to_be_bytes());
                        return Ok(());
                    }
                    value as u32
                } else if let Some(default) = local_opt(key) {
                    let default = if key == BUFFER {
                        self.opts.auto_buffer.unwrap_or(DEFAULT_TCP_BUFFER)
                    } else {
                        default
                    };
                    self.opts.numeric.get(&key).copied().unwrap_or(default)
                } else if omitted_unsupported_opt(key) {
                    // Match OTP `inet_drv.c:inet_fill_opts` (`TRUNCATE_TO(0, ptr); continue`):
                    // platform-unsupported IP/IPv6 options (e.g. `IP_RECVTOS` on OpenBSD) are
                    // omitted from `GETOPTS` instead of failing the whole call with `einval`.
                    return Ok(());
                } else {
                    return Err("einval");
                }
            }
        };
        out.push(key);
        out.extend(value.to_be_bytes());
        if key == ACTIVE {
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

/// A TCP read buffer: a carrier-backed binary with one reference (`RcBinary::carrier_buffer`)
/// that a read fills in place. Its published length is the bytes read once it is
/// [`ReadBuf::filled`], zero before.
struct ReadBuf(*mut crate::binary::RcBinary);

// SAFETY: the buffer is an unshared refc binary whose one reference `ReadBuf` owns; refc
// binaries are freed from any thread (their refcount is atomic).
unsafe impl Send for ReadBuf {}

impl ReadBuf {
    fn new(capacity: usize) -> Self {
        let rc = crate::binary::RcBinary::carrier_buffer(capacity)
            .unwrap_or_else(|| crate::fatal::out_of_memory(capacity));
        ReadBuf(rc)
    }

    fn capacity(&self) -> usize {
        // SAFETY: the binary lives as long as `self` holds its one reference.
        unsafe { (*self.0).cap() }
    }

    /// The buffer's first `n` bytes (at most its capacity), to read into.
    fn spare(&mut self, n: usize) -> &mut [std::mem::MaybeUninit<u8>] {
        assert!(n <= self.capacity());
        // SAFETY: nothing else references the unshared buffer; `n` is within the run.
        unsafe { std::slice::from_raw_parts_mut((*self.0).data().cast(), n) }
    }

    /// `n` bytes from `at` (within its capacity), to read into.
    fn spare_at(&mut self, at: usize, n: usize) -> &mut [std::mem::MaybeUninit<u8>] {
        assert!(at.checked_add(n).is_some_and(|end| end <= self.capacity()));
        // SAFETY: nothing else references the unshared buffer; the range is within the run.
        unsafe { std::slice::from_raw_parts_mut((*self.0).data().add(at).cast(), n) }
    }

    /// The first `n` bytes, which a read initialized.
    ///
    /// # Safety
    /// The first `n` bytes were written.
    unsafe fn read(&self, n: usize) -> &[u8] {
        assert!(n <= self.capacity());
        // SAFETY: caller contract; within the run.
        unsafe { std::slice::from_raw_parts((*self.0).data(), n) }
    }

    /// The buffer as the binary of its first `n` bytes, which a read initialized.
    fn filled(self, n: usize) -> Self {
        assert!(n <= self.capacity());
        // SAFETY: unshared carrier binary; `n` is within its run (`realloc` only publishes it).
        let ok = unsafe { crate::binary::RcBinary::realloc(self.0, n) };
        debug_assert!(ok);
        self
    }

    fn len(&self) -> usize {
        // SAFETY: as in `capacity`.
        unsafe { (*self.0).len() }
    }

    fn bytes(&self) -> &[u8] {
        // SAFETY: the published length was written (`filled`).
        unsafe { self.read(self.len()) }
    }

    /// Gives up the buffer's reference (to a ProcBin).
    fn into_raw(self) -> *mut crate::binary::RcBinary {
        let rc = self.0;
        std::mem::forget(self);
        rc
    }
}

/// What [`Driver::pump_fill`] leaves the read loop to do.
enum FillRead {
    More,
    Stop,
}

/// The binary a passive raw `recv(N)` returns, filled by reads in place (OTP's `inet_drv`
/// allocates the receive binary of the asked length and reads into it, `tcp_recv`): `want`
/// bytes once full, then handed over as it is.
struct Fill {
    buf: ReadBuf,
    filled: usize,
    want: usize,
}

impl Drop for ReadBuf {
    fn drop(&mut self) {
        // SAFETY: `self` holds the binary's one reference.
        unsafe { heap::offheap_decref(self.0.cast()) };
    }
}

enum Payload<'a> {
    Bytes(&'a [u8]),
    /// A read buffer that became the binary of what was read into it (`pump_read`, binary
    /// mode only).
    Owned(ReadBuf),
    Http(&'a [u8], bool),
    Datagram(Address, &'a [u8]),
}

impl Payload<'_> {
    fn tag(&self) -> Eterm {
        match self {
            Self::Bytes(_) | Self::Owned(_) => crate::atom!("tcp"),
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
            Self::Owned(b) => {
                if binary {
                    let n = b.len();
                    heap::make_refc_binary(f, b.into_raw(), n)
                } else {
                    // Not built by `pump_read`, which hands a buffer over in binary mode only.
                    data_term(f, b.bytes(), false)
                }
            }
            Self::Http(b, bin) => packet::http_parse(f, b, &mut st.http_headers, bin),
            Self::Datagram(addr, bytes) => {
                let data = data_term(f, bytes, binary);
                if active {
                    return data;
                }
                let mut header = ControlReply::empty();
                address_bytes(&addr, &mut header);
                let fields: Vec<_> = header
                    .iter()
                    .map(|&b| Eterm::small(i64::from(b)))
                    .collect();
                heap::make_list_with_tail(f, &fields, data)
            }
        }
    }
}

fn socket_result<T>(r: io::Result<T>) -> Result<T> {
    r.map_err(|e| errno(&e))
}

/// Apply a supported kernel option. inet_drv's SETOPTS propagates errors for
/// selected IP options and SO_PRIORITY as EINVAL, and ignores the rest.
fn apply_family_opt(fd: &SocketFd, family: u8, key: u8, value: u32) -> Result<()> {
    let Some((level, option)) = kernel_opt(family, key) else {
        return Ok(());
    };
    if family == 5 && level != libc::SOL_SOCKET {
        return Ok(());
    }
    #[cfg(not(target_arch = "wasm32"))]
    if matches!(key, MULTICAST_IF | MULTICAST_TTL | MULTICAST_LOOP) {
        let value = if key == MULTICAST_IF && family == 1 {
            i32::from_ne_bytes(value.to_be_bytes())
        } else {
            value as i32
        };
        return socket_result(fd.set_int(level, option, value));
    }
    if fd.set_int(level, option, value as i32).is_err()
        && matches!(key, 8 | 9 | 16 | 41 | 43 | 44 | 46 | 47)
    {
        return Err("einval");
    }
    Ok(())
}

fn kernel_opt(_family: u8, key: u8) -> Option<(i32, i32)> {
    Some(match key {
        0 => (libc::SOL_SOCKET, libc::SO_REUSEADDR),
        1 => (libc::SOL_SOCKET, libc::SO_KEEPALIVE),
        2 => (libc::SOL_SOCKET, libc::SO_DONTROUTE),
        4 => (libc::SOL_SOCKET, libc::SO_BROADCAST),
        5 => (libc::SOL_SOCKET, libc::SO_OOBINLINE),
        SNDBUF => (libc::SOL_SOCKET, libc::SO_SNDBUF),
        RCVBUF => (libc::SOL_SOCKET, libc::SO_RCVBUF),
        #[cfg(any(target_os = "linux", target_arch = "wasm32"))]
        8 => (libc::SOL_SOCKET, libc::SO_PRIORITY),
        9 => (libc::IPPROTO_IP, libc::IP_TOS),
        10 => (libc::IPPROTO_TCP, libc::TCP_NODELAY),
        #[cfg(not(target_arch = "wasm32"))]
        MULTICAST_IF if _family == 2 => (libc::IPPROTO_IPV6, libc::IPV6_MULTICAST_IF),
        #[cfg(not(target_arch = "wasm32"))]
        MULTICAST_IF => (libc::IPPROTO_IP, libc::IP_MULTICAST_IF),
        #[cfg(not(target_arch = "wasm32"))]
        MULTICAST_TTL if _family == 2 => (libc::IPPROTO_IPV6, libc::IPV6_MULTICAST_HOPS),
        #[cfg(not(target_arch = "wasm32"))]
        MULTICAST_LOOP if _family == 2 => (libc::IPPROTO_IPV6, libc::IPV6_MULTICAST_LOOP),
        MULTICAST_TTL => (libc::IPPROTO_IP, libc::IP_MULTICAST_TTL),
        MULTICAST_LOOP => (libc::IPPROTO_IP, libc::IP_MULTICAST_LOOP),
        16 => (libc::IPPROTO_IPV6, libc::IPV6_V6ONLY),
        REUSEPORT => (libc::SOL_SOCKET, libc::SO_REUSEPORT),
        41 => (libc::IPPROTO_IPV6, libc::IPV6_TCLASS),
        #[cfg(not(target_os = "openbsd"))]
        43 => (libc::IPPROTO_IP, libc::IP_RECVTOS),
        44 => (libc::IPPROTO_IPV6, libc::IPV6_RECVTCLASS),
        46 => (libc::IPPROTO_IP, libc::IP_TTL),
        #[cfg(not(target_os = "openbsd"))]
        47 => (libc::IPPROTO_IP, libc::IP_RECVTTL),
        #[cfg(target_os = "openbsd")]
        47 => (libc::IPPROTO_IP, super::OPENBSD_IP_RECVTTL),
        #[cfg(any(target_os = "linux", target_os = "macos", target_arch = "wasm32"))]
        51 => (libc::IPPROTO_TCP, libc::TCP_KEEPCNT),
        #[cfg(any(target_os = "linux", target_arch = "wasm32"))]
        52 => (libc::IPPROTO_TCP, libc::TCP_KEEPIDLE),
        #[cfg(target_os = "macos")]
        52 => (libc::IPPROTO_TCP, libc::TCP_KEEPALIVE),
        #[cfg(any(target_os = "linux", target_os = "macos", target_arch = "wasm32"))]
        53 => (libc::IPPROTO_TCP, libc::TCP_KEEPINTVL),
        _ => return None,
    })
}

/// IP/IPv6 options that OTP's `inet_drv.c:inet_fill_opts` omits (`TRUNCATE_TO(0, ptr); continue`)
/// when unsupported by the target OS (`v6only`, `tclass`, `recvtos`, `recvtclass`, `ttl`,
/// `recvttl`). `TCP_OPT_KEEP*` (51..=53) and unknown keys fall through to `einval` as in OTP.
fn omitted_unsupported_opt(key: u8) -> bool {
    matches!(key, 16 | 41 | 43 | 44 | 46 | 47)
}

fn local_opt_applies(proto: Protocol, key: u8) -> bool {
    match key {
        HIGH_WATERMARK | LOW_WATERMARK | SEND_TIMEOUT | DELAY_SEND | SEND_TIMEOUT_CLOSE
        | SHOW_ECONNRESET | READ_AHEAD => proto == Protocol::Tcp,
        UDP_READ_PACKETS => proto == Protocol::Udp,
        _ => true,
    }
}

fn local_opt(key: u8) -> Option<u32> {
    Some(match key {
        #[cfg(any(target_os = "macos", target_os = "openbsd"))]
        8 => 0,
        20 => DEFAULT_TCP_BUFFER,
        28 => DEFAULT_LOW_WATERMARK,
        21 | 31 | 32 | 35 | SHOW_ECONNRESET | 50 | 99 => 0,
        25 | 26 => 1,
        READ_AHEAD => 1,
        27 | 36 => 8192,
        37 => 4096,
        30 => u32::MAX,
        UDP_READ_PACKETS => 5,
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

fn address_bytes(address: &Address, out: &mut ControlReply) {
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

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn udp_multicast_ipv4() {
        multicast_options(1);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn udp_multicast_ipv6() {
        multicast_options(2);
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn multicast_options(family: u8) {
        use crate::net::tests::{multicast_datagram, multicast_target};

        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Udp);
        let control = |cmd, data: &[u8]| driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + cmd, data);
        let opened = control(OPEN, &[family, Protocol::Udp.kind() as u8, 2]);
        if family == 2 && opened == b"\x00eafnosupport" {
            return;
        }
        assert_eq!(opened, [1]);
        let fd = driver.state().fd.clone().unwrap();
        let target = multicast_target(&fd, family == 2);
        let mut join = vec![14, 0, 0, 0, family];
        let interface = match target {
            SocketAddr::V4(addr) => {
                join.extend(0u32.to_be_bytes());
                join.extend(addr.ip().octets());
                join.extend(Ipv4Addr::LOCALHOST.octets());
                Ipv4Addr::LOCALHOST.octets()
            }
            SocketAddr::V6(addr) => {
                join.extend(addr.scope_id().to_be_bytes());
                join.extend(addr.ip().octets());
                addr.scope_id().to_be_bytes()
            }
        };
        let set = |data: &[u8]| control(SETOPTS, data);
        assert_eq!(set(&join[..join.len() - 1]), b"\x00einval");
        let mut wrong = join.clone();
        wrong[4] = 3 - family;
        assert_eq!(set(&wrong), b"\x00einval");
        let mut unicast = join.clone();
        unicast[9] = 1;
        assert_eq!(set(&unicast)[0], 0);
        let mut bad_index = join.clone();
        bad_index[5..9].copy_from_slice(&u32::MAX.to_be_bytes());
        assert_eq!(set(&bad_index)[0], 0);

        let mut options = vec![11];
        options.extend(interface);
        options.extend(&join);
        options.extend([12, 0, 0, 0, 7, 13, 0, 0, 0, 1]);
        assert_eq!(set(&options), [1]);
        let mut expected = vec![1, 11];
        expected.extend(interface);
        expected.extend([0, 0, 0, family, 12, 0, 0, 0, 7, 13, 0, 0, 0, 1]);
        assert_eq!(control(GETOPTS, &[11, 12, 13]), expected);
        multicast_datagram(&fd, target);
        join[0] = 15;
        assert_eq!(set(&join), [1]);
        assert_eq!(set(&join)[0], 0);
        assert_eq!(control(GETOPTS, &[11, 12, 13]), expected);
    }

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
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            for data in [&prefix[..], b"suffix"] {
                wr.out.push_back(Write {
                    who: Eterm::NIL,
                    reference: SendTag::Ref(0),
                    data: data.to_vec(),
                    sent: 0,
                    stat_len: data.len(),
                    destination: None,
                });
            }
            wr.sendfile = Some(Sendfile {
                caller: Eterm::NIL,
                id: scheduler::new_ref_id(),
                handles: Arc::new(SendfileHandles { file, socket }),
                offset: 4,
                remaining: SIZE as u64,
                sent: 0,
                preceding_writes: 1,
                in_flight: false,
            });
            driver.pump_write_wr(&mut wr);
            driver.schedule_write_wr(&mut wr).unwrap();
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
    fn send_tag_keeps_any_term_and_takes_local_refs_fast() {
        let mut heap = HeapFrag::new();
        let id = 0xfeed_1234_9876_aaaa;
        let term = heap::make_ref(&mut heap, id, 0);
        let bytes = etf::encode(term.0).unwrap();
        assert_eq!(read_local_ref_id(&bytes), Some(id));
        assert!(matches!(decode_send_tag(&bytes), Ok(SendTag::Ref(x)) if x == id));
        assert!(read_local_ref_id(&bytes[..bytes.len() - 1]).is_none());
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(decode_send_tag(&trailing).is_err());

        let mut mismatched = bytes.clone();
        let name_start = 6;
        mismatched[name_start] = if mismatched[name_start] == b'a' { b'b' } else { b'a' };
        assert!(read_local_ref_id(&mismatched).is_none());

        let words = [7, 9, 11];
        let three_word = crate::term::make_local_ref_words(&mut heap, &words);
        let bytes = etf::encode(three_word.0).unwrap();
        assert!(read_local_ref_id(&bytes).is_none());
        // Kept whole (OTP hands the tag back as sent), not cut to its first two words.
        let tag = decode_send_tag(&bytes).unwrap();
        assert!(matches!(&tag, SendTag::Ext(b) if **b == *bytes));
        let reply = build_write_reply(&mut heap, &tag, Eterm::NIL, Ok(()));
        let reply_bytes = etf::encode(reply.0).unwrap();
        let mut expect = HeapFrag::new();
        let three_word = crate::term::make_local_ref_words(&mut expect, &words);
        let expect = heap::make_tuple(
            &mut expect,
            &[crate::atom!("inet_reply"), Eterm::NIL, Eterm::OK, three_word],
        );
        assert_eq!(reply_bytes, etf::encode(expect.0).unwrap());
        // A reference naming another node (the local node renamed after the reference was
        // made), or any other term: handed back as sent, as OTP does.
        assert!(matches!(decode_send_tag(&mismatched), Ok(SendTag::Ext(b)) if *b == *mismatched));
        let atom = etf::encode(crate::atom!("tag").0).unwrap();
        assert!(matches!(decode_send_tag(&atom), Ok(SendTag::Ext(_))));
        assert!(decode_send_tag(&[etf::VERSION]).is_err());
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
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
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
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.packet = 3;
            wr.sync_opts(&st.opts);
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
            let wr = driver.wr();
            let first = wr.out.front().expect("the receiver has not read any data");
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
        let wr = driver.wr();
        assert_eq!(wr.send_stat.count, 2);
        assert_eq!(wr.send_stat.bytes, wire.len() as u64);
    }

    #[test]
    fn cancelled_callback_cannot_consume_the_rearmed_interest() {
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        driver.wr().armed = Some(2);
        driver.ready(Interest::Write, 1);
        assert_eq!(driver.wr().armed, Some(2));
        driver.ready(Interest::Write, 2);
        assert_eq!(driver.wr().armed, None);
    }

    /// `gen_udp:send/2` (`prim_inet:sendto(S, {any, 0}, [], Data)`) on a connected socket
    /// reaches the peer, in both address families and whatever address the send names; an
    /// unconnected socket sends to the address named, also when the kernel refuses it.
    #[test]
    fn connected_datagram_socket_sends_to_its_peer_whatever_address_is_named() {
        use std::net::UdpSocket;

        // A send command: <<HeaderLen:16, Ref (ETF), Address, AncLen:32, Data>>.
        fn send(driver: &Arc<Driver>, address: &[u8], data: &[u8]) {
            let mut heap = HeapFrag::new();
            let reference = heap::make_ref(&mut heap, scheduler::new_ref_id(), 0);
            let header = etf::encode(reference.0).unwrap();
            let mut command = (header.len() as u16).to_be_bytes().to_vec();
            command.extend(&header);
            command.extend(address);
            command.extend(0u32.to_be_bytes());
            command.extend(data);
            let term = heap::make_binary(&mut heap, &command);
            assert_eq!(driver.command_with_proc(Eterm::NIL, None, term, false).ok(), Some(true));
        }
        fn open(socket: &UdpSocket, family: u8) -> Arc<Driver> {
            let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Udp);
            let fd = unsafe { libc::fcntl(socket.as_raw_fd(), libc::F_DUPFD_CLOEXEC, 0) };
            assert!(fd >= 0);
            let mut payload = vec![family, Protocol::Udp.kind() as u8];
            payload.extend(fd.to_be_bytes());
            payload.extend(1u32.to_be_bytes());
            assert_eq!(
                driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + FDOPEN, &payload),
                [1]
            );
            driver
        }
        fn receive(peer: &UdpSocket) -> Option<Vec<u8>> {
            let mut buffer = [0; 64];
            peer.recv(&mut buffer).ok().map(|n| buffer[..n].to_vec())
        }

        // (family, loopback, `{any, 0}`, the unspecified address spelled out, another host)
        let v4: (u8, &str, Vec<u8>, Vec<u8>, Vec<u8>) = (
            1,
            "127.0.0.1:0",
            vec![3, 0, 0],
            vec![1, 0, 0, 0, 0, 0, 0],
            vec![1, 0, 9, 192, 0, 2, 1],
        );
        let mut v6_any = vec![2, 0, 0];
        v6_any.extend([0; 16 + 8]);
        let mut v6_other = vec![2, 0, 9];
        v6_other.extend(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1).octets());
        v6_other.extend([0; 8]);
        let v6 = (2, "[::1]:0", vec![3, 0, 0], v6_any, v6_other);
        for (family, loopback, any, unspecified, other) in [v4, v6] {
            // A host without IPv6 has no `::1` to bind.
            let Ok(peer) = UdpSocket::bind(loopback) else {
                assert_eq!(family, 2);
                continue;
            };
            peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
            let socket = UdpSocket::bind(loopback).unwrap();
            let driver = open(&socket, family);
            assert!(!driver.wr().datagram_peer);

            // Unconnected: the address named is where it goes. The peer's own address
            // arrives; the unspecified address with port 0 is refused by the kernel and
            // nothing arrives (the same `sendto` ERTS makes).
            let Address::Ip(to) = Address::Ip(peer.local_addr().unwrap()) else { unreachable!() };
            let mut named = vec![family];
            named.extend(to.port().to_be_bytes());
            match to {
                SocketAddr::V4(a) => named.extend(a.ip().octets()),
                SocketAddr::V6(a) => {
                    named.extend(a.ip().octets());
                    named.extend([0; 8]);
                }
            }
            send(&driver, &named, b"named");
            assert_eq!(receive(&peer).as_deref(), Some(&b"named"[..]));
            send(&driver, &any, b"nowhere");
            peer.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
            assert_eq!(receive(&peer), None);
            peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();

            // Connected: every send goes to the peer.
            let mut connect = 0u32.to_be_bytes().to_vec();
            connect.extend(&named);
            assert_eq!(
                driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + CONNECT, &connect),
                [1]
            );
            assert!(driver.wr().datagram_peer);
            for (address, data) in [
                (&any, &b"any"[..]),
                (&unspecified, b"unspecified"),
                (&named, b"peer"),
                (&other, b"other"),
            ] {
                send(&driver, address, data);
                assert_eq!(receive(&peer).as_deref(), Some(data), "family {family}");
            }

            // A connect the kernel refuses leaves no peer: the old one no longer gets what is
            // sent, and the address named is used again. Linux refuses the broadcast address
            // without SO_BROADCAST and an IPv4-mapped broadcast address; Darwin refuses port 0
            // and the IPv4-mapped broadcast address too.
            let mut refused = 0u32.to_be_bytes().to_vec();
            match family {
                1 if cfg!(target_os = "linux") => refused.extend([1, 0, 9, 255, 255, 255, 255]),
                1 => refused.extend([1, 0, 0, 127, 0, 0, 1]),
                _ => {
                    refused.extend([2, 0, 9]);
                    refused.extend(Ipv4Addr::BROADCAST.to_ipv6_mapped().octets());
                    refused.extend([0; 8]);
                }
            }
            assert_ne!(
                driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + CONNECT, &refused),
                [1],
                "family {family}"
            );
            assert!(!driver.wr().datagram_peer);
            send(&driver, &any, b"stale");
            peer.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
            assert_eq!(receive(&peer), None, "family {family}");
            peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
            send(&driver, &named, b"named again");
            assert_eq!(receive(&peer).as_deref(), Some(&b"named again"[..]));
            driver.close();
            assert!(!driver.wr().datagram_peer);
        }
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
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            wr.out.push_back(Write {
                who: Eterm::NIL,
                reference: SendTag::Ref(0),
                data: b"ping".to_vec(),
                sent: 0,
                stat_len: 4,
                destination: None,
            });
            driver.pump_write_wr(&mut wr);
            assert!(!st.eof, "EPIPE must not kill half-closed read channel");
            assert!(wr.out.is_empty());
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
            st.fd = Some(Arc::new(fd));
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

    /// As ERTS's `inet_drv`: `{tcp_closed, Port}` is sent once, also when the peer closed
    /// while the socket was passive and it is made active later (`inet_set_opts`); with
    /// `exit_on_close` (the default) the port then ends (`driver_exit`) and takes no more
    /// requests, so that `ssl`, which waits for `setopts([{active, N}])` to fail after a
    /// `tcp_closed` it got while passive, learns of the close. Without `exit_on_close` the
    /// port stays.
    #[test]
    fn tcp_closed_is_sent_once_and_ends_the_port_with_exit_on_close() {
        use std::net::{Shutdown, TcpListener, TcpStream};
        use std::time::Instant;

        for (pid, exit_on_close) in [(990_321u64, None), (990_322, Some(0u32))] {
            let owner = crate::scheduler::TestProcGuard::register(pid);
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (server, _) = listener.accept().unwrap();
            server.set_nonblocking(true).unwrap();
            let fd = Arc::new(SocketFd::from_existing(server.as_raw_fd(), true).unwrap());
            std::mem::forget(server);
            // Not in the port table: ending it only marks the driver.
            let port = Eterm::from_port(pid);
            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            {
                let mut st = driver.state();
                st.fd = Some(Arc::clone(&fd));
                st.phase = Phase::Connected;
                driver.wr().fd = Some(fd);
            }
            let setopts = |key: u8, value: u32| {
                let mut bytes = vec![key];
                bytes.extend(value.to_be_bytes());
                driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + SETOPTS, &bytes)
            };
            if let Some(value) = exit_on_close {
                assert_eq!(setopts(EXIT_ON_CLOSE, value)[0], 1);
            }
            // The peer closes while the socket is passive, and a passive read sees it.
            peer.shutdown(Shutdown::Write).unwrap();
            let deadline = Instant::now() + Duration::from_secs(2);
            loop {
                let mut st = driver.state();
                driver.pump_read_eof_probe(&mut st);
                if st.eof {
                    let keeps_fd = exit_on_close.is_some();
                    assert_eq!(st.fd.is_some(), keeps_fd);
                    assert_eq!(driver.wr().fd.is_some(), keeps_fd);
                    break;
                }
                drop(st);
                assert!(Instant::now() < deadline, "no EOF");
                std::thread::sleep(Duration::from_millis(2));
            }
            let messages = || {
                let p = unsafe { owner.cell.proc_mut() };
                std::thread::sleep(Duration::from_millis(20));
                scheduler::fetch_signals(p);
                let mut tags = Vec::new();
                while let Some(msg) = p.mbox.peek() {
                    tags.push(msg.tuple_elems()[0]);
                    let _ = p.mbox.remove();
                }
                tags
            };
            assert!(messages().is_empty());

            // Made active: the close is reported now, once.
            assert_eq!(setopts(ACTIVE, 1)[0], 1);
            assert_eq!(messages(), [crate::atom!("tcp_closed")]);
            let reply = setopts(ACTIVE, 1);
            assert!(messages().is_empty());
            if exit_on_close.is_none() {
                // The port is ending: a request fails as on a closed port.
                assert_eq!(&reply[..], b"\0einval");
                assert!(driver.exiting.load(Ordering::Acquire));
            } else {
                assert_eq!(reply[0], 1);
                assert!(!driver.exiting.load(Ordering::Acquire));
            }
            driver.close();
        }
    }

    /// ERTS `TCP_REQ_SHUTDOWN`: a write shutdown asked for while output is queued waits for
    /// the queue to empty, so the peer gets the data, then EOF (`ssl:shutdown(S, write)`
    /// right after a send). A read shutdown is made at once.
    #[test]
    fn tcp_write_shutdown_waits_for_queued_output() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();
        let fd = Arc::new(SocketFd::from_existing(server.as_raw_fd(), true).unwrap());
        std::mem::forget(server);
        let driver = Driver::new(Eterm::from_port(990_323), Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(Arc::clone(&fd));
            st.phase = Phase::Connected;
            let mut wr = driver.wr();
            wr.fd = Some(fd);
            // Queued, as when the socket was not writable.
            wr.out.push_back(Write {
                who: Eterm::NIL,
                reference: SendTag::Ref(0),
                stat_len: 5,
                data: b"queue".to_vec(),
                sent: 0,
                destination: None,
            });
        }
        let reply =
            driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + TCP_SHUTDOWN, &[1]);
        assert_eq!(reply[0], 1);
        assert_eq!(driver.wr().pending_shutdown, Some(libc::SHUT_WR));
        // Nothing yet: neither the data nor EOF.
        peer.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
        let mut buffer = [0; 16];
        assert!(peer.read(&mut buffer).is_err());

        let notify = driver.pump_write_wr(&mut driver.wr());
        assert!(notify.is_none());
        assert_eq!(driver.wr().pending_shutdown, None);
        peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let mut got = Vec::new();
        peer.read_to_end(&mut got).unwrap();
        assert_eq!(got, b"queue");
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
        let read_watch = {
            let mut st = driver.state();
            st.fd = Some(Arc::new(fd));
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
            driver.prepare_schedule_read(&mut st)
        };
        driver
            .apply_read_watch(read_watch, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();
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
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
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
                wr.out.push_back(Write {
                    who: owner.pid(),
                    reference: SendTag::Ref(700 + i),
                    data,
                    sent: 0,
                    stat_len,
                    destination: None,
                });
            }
            driver.pump_write_wr(&mut wr);
            assert!(wr.out.is_empty(), "all 20 queued writes should flush");
            assert_eq!(wr.send_stat.bytes as usize, expected.len());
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
            st.fd = Some(Arc::new(fd));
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
    fn explicit_buffer_bounds_each_raw_tcp_message() {
        use std::io::Write as _;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        // OTP reads at most `buffer` bytes at a time, one message per read: 9000 bytes with
        // `{buffer, 1024}` arrive as 8 x 1024 + 808 (cowboy's header limits rely on it).
        let owner = crate::scheduler::TestProcGuard::register(990_917);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();
        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let driver = Driver::new(Eterm::from_port(990_917), owner.pid(), Protocol::Tcp);
        let payload: Vec<u8> = (0..9000).map(|i| (i % 251) as u8).collect();
        peer.write_all(&payload).unwrap();
        {
            let mut st = driver.state();
            st.fd = Some(Arc::new(fd));
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
            st.opts.set_numeric(BUFFER, 1024);
        }
        let p = unsafe { owner.cell.proc_mut() };
        let mut sizes = Vec::new();
        let mut received = Vec::new();
        let deadline = Instant::now() + Duration::from_secs(2);
        while received.len() < payload.len() {
            assert!(Instant::now() < deadline, "got {sizes:?}");
            driver.pump_read(&mut driver.state(), None);
            scheduler::fetch_signals(p);
            while let Some(msg) = p.mbox.peek() {
                let bytes = crate::binary::as_bytes(msg.tuple_elems()[2]).unwrap().to_vec();
                sizes.push(bytes.len());
                received.extend(bytes);
                let _ = p.mbox.remove();
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        assert_eq!(received, payload);
        assert!(sizes.iter().all(|&n| n <= 1024), "{sizes:?}");
        assert_eq!(sizes.len(), 9, "{sizes:?}");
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
            st.fd = Some(Arc::new(fd));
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
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            for i in 0..n_writes {
                let mut data = vec![((i * 17 + 3) % 251) as u8; 4096];
                data[0] = i as u8;
                data[4095] = (i ^ 0xA5) as u8;
                expected.extend_from_slice(&data);
                wr.out.push_back(Write {
                    who: owner.pid(),
                    reference: SendTag::Ref(900 + i),
                    data,
                    sent: 0,
                    stat_len: 4096,
                    destination: None,
                });
            }
            driver.pump_write_wr(&mut wr);
            assert!(
                !wr.out.is_empty(),
                "constrained SO_SNDBUF should leave unsent writes after first pump"
            );
            assert!(
                wr.out.len() < n_writes as usize || wr.out.front().is_some_and(|w| w.sent > 0),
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
            let mut wr = driver.wr();
            driver.pump_write_wr(&mut wr);
            if wr.out.is_empty() {
                assert_eq!(wr.send_stat.bytes as usize, total_len);
                break;
            }
            drop(wr);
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
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            for i in 0..4u64 {
                let data = format!("pkt-{i};").into_bytes();
                let stat_len = data.len();
                wr.out.push_back(Write {
                    who: owner.pid(),
                    reference: SendTag::Ref(1100 + i),
                    data,
                    sent: 0,
                    stat_len,
                    destination: None,
                });
            }
            // Mark sendfile as in_flight so dispatch_sendfile is a no-op once the 2 preceding
            // writes finish; writes 2 and 3 MUST stay queued behind the sendfile barrier.
            wr.sendfile = Some(Sendfile {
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
            driver.pump_write_wr(&mut wr);
            assert_eq!(wr.out.len(), 2, "writes after sendfile barrier must not flush");
            assert_eq!(
                wr.sendfile.as_ref().unwrap().preceding_writes,
                0,
                "preceding_writes must decrement to 0"
            );
            assert_eq!(wr.out[0].data, b"pkt-2;");
            assert_eq!(wr.out[1].data, b"pkt-3;");
            // Clear sendfile before close so it doesn't emit an unexpected reply.
            wr.sendfile = None;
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
        let read_watch = {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
            let read_watch = driver.prepare_schedule_read(&mut st);
            for i in 0..n_writes {
                let data = vec![(i % 251) as u8; 4096];
                wr.out.push_back(Write {
                    who: owner.pid(),
                    reference: SendTag::Ref(1200 + i),
                    data,
                    sent: 0,
                    stat_len: 4096,
                    destination: None,
                });
            }
            driver.pump_write_wr(&mut wr);
            assert!(
                !wr.out.is_empty(),
                "constrained buffers must force EAGAIN with unsent writes"
            );
            driver.schedule_write_wr(&mut wr).unwrap();
            read_watch
        };
        driver
            .apply_read_watch(read_watch, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();

        let poller = io_poller::for_fd(raw_fd).unwrap();
        let reader = std::thread::spawn(move || {
            let mut buf = vec![0u8; total_len];
            peer.read_exact(&mut buf).unwrap();
            peer
        });

        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            let empty = driver.wr().out.is_empty();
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
        let read_watch = {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.active = Active::Yes;
            let read_watch = driver.prepare_schedule_read(&mut st);
            for i in 0..n_writes {
                let data = vec![(i % 251) as u8; 4096];
                wr.out.push_back(Write {
                    who: owner.pid(),
                    reference: SendTag::Ref(1300 + i),
                    data,
                    sent: 0,
                    stat_len: 4096,
                    destination: None,
                });
            }
            driver.pump_write_wr(&mut wr);
            assert!(!wr.out.is_empty());
            driver.schedule_write_wr(&mut wr).unwrap();
            read_watch
        };
        driver
            .apply_read_watch(read_watch, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();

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
            if driver.wr().out.is_empty() && disarmed {
                break;
            }
            assert!(
                Instant::now() < deadline,
                "half-close write did not converge: out_len={} snap={:?}",
                driver.wr().out.len(),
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
    fn tcp_read_buffer_becomes_the_binary_and_appends_in_place() {
        // A raw binary chunk of at least half the read buffer is handed over as it is
        // (`Payload::Owned`): no copy, the binary's capacity is the buffer's, and an append
        // goes into its spare room in place while the received binary keeps its bytes.
        let mut frag = heap::HeapFrag::new();
        let driver = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        let mut st = driver.state();
        let payload_len = 20_000usize;
        let mut buf = ReadBuf::new(32_768);
        let data = buf.spare(payload_len);
        for (i, b) in data.iter_mut().enumerate() {
            b.write((i % 251) as u8);
        }
        let base = data.as_ptr() as usize;
        let recv_bin = Payload::Owned(buf.filled(payload_len)).term(&mut frag, &mut st, true, true);
        let orig_rc = recv_bin.word(1);
        let orig_bytes = crate::binary::as_bytes(recv_bin).unwrap().to_vec();
        assert_eq!(orig_bytes.len(), payload_len);
        assert_eq!(crate::binary::as_bytes(recv_bin).unwrap().as_ptr() as usize, base);
        assert!(orig_bytes.iter().enumerate().all(|(i, &b)| b == (i % 251) as u8));

        let segs = [
            crate::binary::BsSegment {
                kind: crate::binary::BS_BINARY,
                flags: crate::binary::BS_FLAG_DEFAULT_SIZE,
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
        assert_eq!(appended.word(1), orig_rc, "the read buffer's spare room takes the append");
        assert_eq!(crate::binary::as_bytes(recv_bin).unwrap(), &orig_bytes[..]);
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
    fn inbuf_cursor_avoids_shift_and_preserves_unrecv_and_shrink() {
        let owner_guard = crate::scheduler::TestProcGuard::register(990_318);
        let proc = unsafe { &mut *owner_guard.cell.p.get() };
        let owner = proc.pid();
        let driver = Driver::new(Eterm::from_port(990_318), owner, Protocol::Tcp);
        let mut st = driver.state();
        st.opts.packet = 8; // line mode
        st.opts.binary = true;
        st.inbuf_append(b"line1\nline2\npart");

        // Active::Once delivers line1 directly to owner's mailbox without touching SignalQueue.
        st.opts.active = Active::Once;
        driver.deliver_frames(&mut st, Some(proc));
        assert!(st.opts.active == Active::No);
        assert_eq!(st.inbuf_pos, 6);
        assert_eq!(proc.mbox.len(), 1);
        let m1 = proc.mbox.peek().unwrap();
        assert!(m1.is_tuple());
        assert_eq!(m1.tuple_elems()[0], crate::atom!("tcp"));
        assert_eq!(crate::binary::to_bytes(m1.tuple_elems()[2]), b"line1\n");
        let _ = proc.mbox.remove();

        // Prepend (TCP_UNRECV) preserves unread slice starting at inbuf_pos.
        st.inbuf_prepend(b"pre\n");
        assert_eq!(st.inbuf_pos, 0);
        assert_eq!(&st.inbuf[..], b"pre\nline2\npart");

        // Active::Count(1) delivers `pre\n` + `{tcp_passive, Port}` directly onto `proc.mbox`.
        st.opts.active = Active::Count(1);
        driver.deliver_frames(&mut st, Some(proc));
        assert!(st.opts.active == Active::No);
        assert_eq!(proc.mbox.len(), 2);
        let m2 = proc.mbox.peek().unwrap();
        assert_eq!(crate::binary::to_bytes(m2.tuple_elems()[2]), b"pre\n");
        let _ = proc.mbox.remove();
        let m3 = proc.mbox.peek().unwrap();
        assert_eq!(m3.tuple_elems()[0], crate::atom!("tcp_passive"));
        let _ = proc.mbox.remove();

        // Append rest of `part` + drain everything -> inbuf resets cleanly.
        st.inbuf_append(b"3\n");
        st.opts.active = Active::Yes;
        driver.deliver_frames(&mut st, Some(proc));
        assert!(st.inbuf_empty());
        assert!(st.inbuf.is_empty());
        assert_eq!(st.inbuf_pos, 0);
        assert_eq!(proc.mbox.len(), 2);

        // Oversized buffer (> 64 KiB) releases its backing allocation once drained.
        let mut big = vec![b'x'; 70_000];
        big.push(b'\n');
        st.inbuf_append(&big);
        assert!(st.inbuf.capacity() > 65536);
        driver.deliver_frames(&mut st, Some(proc));
        assert!(st.inbuf_empty());
        assert_eq!(st.inbuf_pos, 0);
        assert_eq!(st.inbuf.capacity(), 0);
    }

    #[test]
    fn concurrent_full_duplex_read_write_and_send_close_stress() {
        use std::io::{Read, Write as _};
        use std::net::{TcpListener, TcpStream};
        use std::sync::Barrier;

        // Part 1: Full-duplex concurrent read + multi-writer send ordering under packet=4.
        let owner = crate::scheduler::TestProcGuard::register(990_330);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let peer_write = TcpStream::connect(addr).unwrap();
        let mut peer_read = peer_write.try_clone().unwrap();
        peer_read.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_330);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.packet = 3; // 4-byte length prefix
            st.opts.active = Active::Yes;
            wr.sync_opts(&st.opts);
            let read_watch = driver.prepare_schedule_read(&mut st);
            drop(wr);
            drop(st);
            driver
            .apply_read_watch(read_watch, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();
        }

        const WRITERS: usize = 4;
        const MSGS_PER_WRITER: usize = 64;
        const INCOMING_MSGS: usize = 128;
        let barrier = Arc::new(Barrier::new(WRITERS + 1));

        // Peer writer thread pumps 128 4-byte-framed packets into `driver` concurrently with sends.
        let peer_tx = std::thread::spawn({
            let barrier = Arc::clone(&barrier);
            let mut peer_write = peer_write;
            move || {
                barrier.wait();
                for i in 0..INCOMING_MSGS {
                    let body = format!("in-{i:04}-payload");
                    let len = (body.len() as u32).to_be_bytes();
                    peer_write.write_all(&len).unwrap();
                    peer_write.write_all(body.as_bytes()).unwrap();
                }
                peer_write.flush().unwrap();
            }
        });

        // 4 concurrent writer threads hammer `command_with_proc` on the shared `driver`.
        let mut writer_handles = Vec::new();
        for w in 0..WRITERS {
            let driver = Arc::clone(&driver);
            let barrier = Arc::clone(&barrier);
            writer_handles.push(std::thread::spawn(move || {
                let mut heap = HeapFrag::new();
                let r = heap::make_ref(&mut heap, 5000 + w as u64, 0);
                let ref_bytes = etf::encode(r.0).unwrap();
                let hdr_len = (ref_bytes.len() as u16).to_be_bytes();
                barrier.wait();
                for i in 0..MSGS_PER_WRITER {
                    let mut frame = Vec::with_capacity(2 + ref_bytes.len() + 24);
                    frame.extend_from_slice(&hdr_len);
                    frame.extend_from_slice(&ref_bytes);
                    frame.extend_from_slice(format!("w{w:02}-m{i:04}-ok").as_bytes());
                    let bin = heap::make_binary(&mut heap, &frame);
                    let res = driver.command_with_proc(Eterm::NIL, None, bin, false);
                    assert!(res.is_ok(), "concurrent write failed: {res:?}");
                }
            }));
        }

        // Read all WRITERS * MSGS_PER_WRITER framed packets from peer and verify zero frame
        // tearing, exact count, AND strict monotonic per-writer sequence ordering.
        let mut next_seq = [0usize; WRITERS];
        for _ in 0..(WRITERS * MSGS_PER_WRITER) {
            let mut len_buf = [0u8; 4];
            peer_read.read_exact(&mut len_buf).unwrap();
            let len = u32::from_be_bytes(len_buf) as usize;
            assert_eq!(len, 12, "torn or interleaved packet length: {len}");
            let mut body = vec![0u8; len];
            peer_read.read_exact(&mut body).unwrap();
            let s = String::from_utf8(body).expect("valid utf8 frame");
            // Format: "w{w:02}-m{i:04}-ok"
            assert!(s.starts_with('w') && s.ends_with("-ok"), "corrupt frame: {s}");
            let w: usize = s[1..3].parse().expect("writer id");
            let seq: usize = s[5..9].parse().expect("seq");
            assert_eq!(
                seq, next_seq[w],
                "out-of-order frame for writer {w}: got {seq}, expected {}",
                next_seq[w]
            );
            next_seq[w] += 1;
        }
        assert_eq!(next_seq, [MSGS_PER_WRITER; WRITERS]);
        for h in writer_handles {
            h.join().unwrap();
        }
        peer_tx.join().unwrap();

        // Drain all INCOMING_MSGS delivered via active persistent read.
        let deadline = std::time::Instant::now() + Duration::from_secs(5);
        let mut got_in = 0usize;
        let p = unsafe { owner.cell.proc_mut() };
        while got_in < INCOMING_MSGS {
            scheduler::fetch_signals(p);
            while let Some(msg) = p.mbox.peek() {
                if msg.tuple_elems()[0] == crate::atom!("tcp") {
                    got_in += 1;
                }
                let _ = p.mbox.remove();
            }
            if got_in < INCOMING_MSGS {
                assert!(
                    std::time::Instant::now() < deadline,
                    "timed out receiving full-duplex frames: got {got_in}/{INCOMING_MSGS}"
                );
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        driver.close();

        // Part 2: Concurrent `command_with_proc` + active `pump_read` (genuinely entering
        // `fd.recv()`) racing `driver.close()` across 32 rounds, plus deterministic fd-reuse
        // check: pre-bind `reuse_l` before `close()` so the very next `TcpStream::connect`
        // reuses `old_fd` (`reused_hits > 0`) and verify zero cross-stream writes into it.
        let reuse_l = TcpListener::bind("127.0.0.1:0").unwrap();
        let reuse_addr = reuse_l.local_addr().unwrap();
        let mut reused_hits = 0usize;
        for round in 0..32u64 {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let _peer = TcpStream::connect(addr).unwrap();
            let (server, _) = listener.accept().unwrap();
            server.set_nonblocking(true).unwrap();
            let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
            let old_fd = fd.as_raw_fd();
            let drv = Driver::new(Eterm::from_port(990_400 + round), Eterm::NIL, Protocol::Tcp);
            {
                let mut st = drv.state();
                let mut wr = drv.wr();
                let fd = Arc::new(fd);
                st.fd = Some(Arc::clone(&fd));
                wr.fd = Some(fd);
                st.phase = Phase::Connected;
                st.opts.active = Active::Yes;
            }
            let b = Arc::new(Barrier::new(3));
            let drv_w = Arc::clone(&drv);
            let b_w = Arc::clone(&b);
            let sender = std::thread::spawn(move || {
                let mut heap = HeapFrag::new();
                let r = heap::make_ref(&mut heap, 8000 + round, 0);
                let ref_bytes = etf::encode(r.0).unwrap();
                let mut frame = Vec::new();
                frame.extend_from_slice(&(ref_bytes.len() as u16).to_be_bytes());
                frame.extend_from_slice(&ref_bytes);
                frame.extend_from_slice(b"race-payload");
                let bin = heap::make_binary(&mut heap, &frame);
                b_w.wait();
                for _ in 0..64 {
                    if drv_w.command_with_proc(Eterm::NIL, None, bin, false).is_err() {
                        break;
                    }
                }
            });
            let drv_r = Arc::clone(&drv);
            let b_r = Arc::clone(&b);
            let reader = std::thread::spawn(move || {
                b_r.wait();
                for _ in 0..64 {
                    let mut st = drv_r.state();
                    if st.phase == Phase::Closed {
                        break;
                    }
                    drv_r.pump_read(&mut st, None);
                }
            });
            b.wait();
            drv.close();
            // Immediately allocate a client socket (no new listener) so it deterministically
            // reuses `old_fd`; neither racing thread may write stray bytes into it.
            let reuse_c = TcpStream::connect(reuse_addr).unwrap();
            if reuse_c.as_raw_fd() == old_fd {
                reused_hits += 1;
            }
            let (mut reuse_s, _) = reuse_l.accept().unwrap();
            reuse_s.set_nonblocking(true).unwrap();
            sender.join().unwrap();
            reader.join().unwrap();
            let mut probe = [0u8; 16];
            assert!(
                reuse_s.read(&mut probe).is_err_and(|e| would_block(&e)),
                "closed driver wrote stray bytes into reused fd!"
            );
            drop(reuse_c);
            assert!(drv.state().phase == Phase::Closed);
            assert!(drv.wr().closed);
            assert!(drv.state().fd.is_none());
            assert!(drv.wr().fd.is_none());
        }
        assert!(
            reused_hits > 0,
            "expected at least one deterministic old_fd reuse across 32 rounds"
        );
    }

    #[test]
    fn setopts_partial_error_still_syncs_prior_write_options() {
        use std::io::Read;
        use std::net::{TcpListener, TcpStream};

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        let driver = Driver::new(Eterm::from_port(990_440), Eterm::NIL, Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
        }

        // Batch SETOPTS: first set packet=4 (value 3), then follow with an invalid option key (255).
        let mut opts_bytes = Vec::new();
        opts_bytes.push(PACKET);
        opts_bytes.extend_from_slice(&3u32.to_be_bytes());
        opts_bytes.push(255);
        opts_bytes.extend_from_slice(&0u32.to_be_bytes());
        let reply = driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + SETOPTS, &opts_bytes);
        assert_eq!(reply[0], 0, "invalid trailing option must return INET_REP_ERROR");

        // GETOPTS reports packet=4, and WriteState must stay in sync so sent wire bytes carry
        // the 4-byte length prefix.
        let get_reply = driver.control_with_proc(Eterm::NIL, None, CONTROL_MAGIC + GETOPTS, &[PACKET]);
        assert_eq!(get_reply, [1, PACKET, 0, 0, 0, 3]);
        assert_eq!(driver.wr().packet, 3);

        let mut heap = HeapFrag::new();
        let r = heap::make_ref(&mut heap, 990_440, 0);
        let ref_bytes = etf::encode(r.0).unwrap();
        let mut frame = Vec::new();
        frame.extend_from_slice(&(ref_bytes.len() as u16).to_be_bytes());
        frame.extend_from_slice(&ref_bytes);
        frame.extend_from_slice(b"hello");
        let bin = heap::make_binary(&mut heap, &frame);
        assert!(driver.command_with_proc(Eterm::NIL, None, bin, false).unwrap());

        let mut wire = [0u8; 9];
        peer.read_exact(&mut wire).unwrap();
        assert_eq!(&wire, b"\0\0\0\x05hello");
        driver.close();
    }

    #[test]
    fn write_reset_arbitrates_eof_and_close_without_duplicate_or_late_messages() {
        use std::net::{Shutdown, TcpListener, TcpStream};

        // (a) show_econnreset=true + write_reset set before pump_read observes TCP EOF:
        // must deliver {tcp_error, Port, econnreset} + {tcp_closed, Port} once, and a subsequent
        // notify_write_error(ConnReset) must emit zero additional messages.
        let owner = crate::scheduler::TestProcGuard::register(990_441);
        let port = Eterm::from_port(990_441);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (peer, _) = listener.accept().unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.active = Active::Yes;
            st.opts.set_numeric(39, 1); // show_econnreset = true
            wr.sync_opts(&st.opts);
        }
        // (a) Simulate write side holding `wr` during an in-flight `sendmsg` that encounters
        // `ECONNRESET` while `pump_read` concurrently hits TCP EOF on another thread:
        // `eof_reason()` waits for `wr`, observes `saw_econnreset == true`, and delivers
        // `{tcp_error, Port, econnreset}` + `{tcp_closed, Port}` once; subsequent
        // `notify_write_error(ConnReset)` emits zero additional messages.
        peer.shutdown(Shutdown::Write).unwrap();
        let mut readable = libc::pollfd {
            fd: driver.state().fd().unwrap().as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        assert_eq!(unsafe { libc::poll(&mut readable, 1, 2000) }, 1);
        let mut wr_guard = driver.wr();
        let drv_read = Arc::clone(&driver);
        let reader_thread = std::thread::spawn(move || {
            let mut st = drv_read.state();
            drv_read.pump_read(&mut st, None);
            assert!(st.eof);
        });
        // Give `pump_read` time to hit EOF and block waiting on `wr`.
        std::thread::sleep(Duration::from_millis(10));
        wr_guard.saw_econnreset = true;
        drop(wr_guard);
        reader_thread.join().unwrap();
        {
            let mut st = driver.state();
            // Subsequent write-side notify must be a no-op (no duplicate tcp_error/tcp_closed).
            driver.notify_write_error(
                &mut st,
                WriteErrorNotify::ConnReset {
                    reason: "econnreset",
                    delayed_send: false,
                },
            );
        }
        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let mut msgs = Vec::new();
        while let Some(msg) = p.mbox.peek() {
            msgs.push(msg.tuple_elems().to_vec());
            let _ = p.mbox.remove();
        }
        assert_eq!(msgs.len(), 2, "expected exactly tcp_error + tcp_closed once, got {}", msgs.len());
        assert_eq!(msgs[0][0], crate::atom!("tcp_error"));
        assert_eq!(msgs[0][1], port);
        assert_eq!(msgs[0][2], crate::atom!("econnreset"));
        assert_eq!(msgs[1][0], crate::atom!("tcp_closed"));
        assert_eq!(msgs[1][1], port);
        driver.close();

        // (b) close() followed by late notify_write_error(ConnReset) emits zero messages.
        let owner2 = crate::scheduler::TestProcGuard::register(990_442);
        let port2 = Eterm::from_port(990_442);
        let drv2 = Driver::new(port2, owner2.pid(), Protocol::Tcp);
        {
            let mut st = drv2.state();
            st.phase = Phase::Connected;
            st.opts.active = Active::Yes;
            st.opts.set_numeric(39, 1);
        }
        drv2.close();
        {
            let mut st = drv2.state();
            drv2.notify_write_error(
                &mut st,
                WriteErrorNotify::ConnReset {
                    reason: "econnreset",
                    delayed_send: false,
                },
            );
        }
        let p2 = unsafe { owner2.cell.proc_mut() };
        scheduler::fetch_signals(p2);
        assert!(p2.mbox.peek().is_none(), "closed port must emit zero messages on late ConnReset");
    }

    #[test]
    fn passive_write_reset_delivers_buffered_bytes_before_the_recv_error() {
        let owner = scheduler::TestProcGuard::register(990_450);
        let port = Eterm::from_port(990_450);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.set_numeric(SHOW_ECONNRESET, 1);
            st.inbuf_append(b"readunread");
            st.inbuf_pos = 4;
            driver.notify_write_error(
                &mut st,
                WriteErrorNotify::ConnReset {
                    reason: "econnreset",
                    delayed_send: false,
                },
            );
        }
        let control = |command, bytes| {
            driver.control_with_proc(owner.pid(), None, CONTROL_MAGIC + command, bytes)
        };
        assert_eq!(control(TCP_UNRECV, b"garbage"), *b"\0enotconn");
        assert_eq!(control(TCP_RECV, &[0; 8])[0], 1);
        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        assert!(p.mbox.peek().is_some(), "missing buffered TCP receive");
        let message = p.mbox.remove().unwrap();
        let message = message.term.tuple_elems();
        assert_eq!(message[0], crate::atom!("inet_async"));
        assert_eq!(message[1], port);
        let result = message[3].tuple_elems();
        assert_eq!(result[0], Eterm::OK);
        assert_eq!(crate::binary::as_bytes(result[1]), Some(&b"unread"[..]));
        assert_eq!(control(TCP_RECV, &[0; 8]), *b"\0econnreset");
        assert_eq!(control(TCP_RECV, &[0; 8]), *b"\0enotconn");
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn passive_queued_write_reset_reports_the_send_error_until_sent_or_received() {
        use std::net::{TcpListener, TcpStream};

        for (pid, recv_first) in [(990_451, false), (990_452, true)] {
            let owner = scheduler::TestProcGuard::register(pid);
            let port = Eterm::from_port(pid);
            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
            let sender = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (peer, _) = listener.accept().unwrap();
            SocketFd::from_existing(peer.as_raw_fd(), false)
                .unwrap()
                .set_linger(true, 0)
                .unwrap();
            let fd = Arc::new(SocketFd::from_existing(sender.as_raw_fd(), true).unwrap());
            drop(sender);
            drop(peer);
            let mut pollfd = libc::pollfd {
                fd: fd.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            assert_eq!(unsafe { libc::poll(&mut pollfd, 1, 2000) }, 1);
            assert_ne!(pollfd.revents & libc::POLLERR, 0);
            {
                let mut st = driver.state();
                st.phase = Phase::Connected;
                st.fd = Some(Arc::clone(&fd));
                let mut wr = driver.wr();
                wr.fd = Some(fd);
                wr.out.push_back(Write {
                    who: Eterm::NIL,
                    reference: SendTag::Ref(0),
                    stat_len: 1,
                    data: vec![1],
                    sent: 0,
                    destination: None,
                });
                let notification = driver.pump_write_wr(&mut wr).expect("queued TCP reset");
                drop(wr);
                driver.notify_write_error(&mut st, notification);
            }
            let recv = || {
                driver.control_with_proc(owner.pid(), None, CONTROL_MAGIC + TCP_RECV, &[0; 8])
            };
            if recv_first {
                assert_eq!(recv(), *b"\0closed");
            }

            let mut heap = HeapFrag::new();
            let reference = heap::make_ref(&mut heap, 42, 0);
            let reference = etf::encode(reference.0).unwrap();
            let mut data = (reference.len() as u16).to_be_bytes().to_vec();
            data.extend_from_slice(&reference);
            data.push(1);
            let command = heap::make_binary(&mut heap, &data);
            let send = |reason| {
                assert!(driver
                    .command_with_proc(owner.pid(), None, command, false)
                    .unwrap());
                let p = unsafe { owner.cell.proc_mut() };
                scheduler::fetch_signals(p);
                assert!(p.mbox.peek().is_some(), "missing TCP send reply");
                let message = p.mbox.remove().unwrap();
                let message = message.term.tuple_elems();
                assert_eq!(message[0], crate::atom!("inet_reply"));
                assert_eq!(message[1], port);
                assert_eq!(message[2].tuple_elems(), &[crate::atom!("error"), reason]);
            };
            if !recv_first {
                send(crate::atom!("closed"));
                assert_eq!(recv(), *b"\0closed");
            }
            send(crate::atom!("enotconn"));
            assert_eq!(recv(), *b"\0enotconn");
            driver.close();
        }
    }

    #[test]
    fn nosuspend_high_watermark_returns_false_before_header_parse() {
        let driver = Driver::new(Eterm::from_port(990_443), Eterm::NIL, Protocol::Tcp);
        let mut heap = HeapFrag::new();
        let empty = heap::make_binary(&mut heap, b"");

        // high_watermark == 0 on an empty write queue must still return Ok(false) before header parse.
        driver.wr().high_watermark = 0;
        assert_eq!(
            driver.command_with_proc(Eterm::NIL, None, empty, true),
            Ok(false)
        );

        // Non-zero high_watermark exceeded by queued writes also returns Ok(false) before header parse.
        {
            let mut wr = driver.wr();
            wr.high_watermark = 4;
            wr.out.push_back(Write {
                who: Eterm::NIL,
                reference: SendTag::Ref(0),
                data: vec![b'a'; 8],
                sent: 0,
                stat_len: 8,
                destination: None,
            });
        }
        assert_eq!(
            driver.command_with_proc(Eterm::NIL, None, empty, true),
            Ok(false)
        );
        // Once closed, `nosuspend` must return `Err(badarg)`.
        driver.close();
        assert_eq!(
            driver.command_with_proc(Eterm::NIL, None, empty, true),
            Err(Exc::badarg())
        );
    }

    #[test]
    fn reentrant_connect_error_preserves_pending_async_connect() {
        use std::net::{TcpListener, TcpStream};

        let owner = crate::scheduler::TestProcGuard::register(990_444);
        let port = Eterm::from_port(990_444);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let _peer = listener.accept().unwrap();
        let fd = SocketFd::from_existing(client.as_raw_fd(), true).unwrap();
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.family = 1; // AF_INET
            wr.family = 1;
            st.phase = Phase::Connecting;
            st.connecting = Some(Operation {
                reference: 7,
                serial: 1,
                caller: owner.pid(),
                length: 0,
                timer: None,
                accept_monitor: None,
            });
            wr.connecting = true;
            wr.armed = Some(1);
        }

        // Re-entrant CONNECT with a valid IPv4 address (family=1, port, 127.0.0.1) must reject
        // immediately with `ealready` without clobbering `st.connecting` or `wr.connecting`.
        let mut second_connect = Vec::new();
        second_connect.extend_from_slice(&1000u32.to_be_bytes()); // timeout
        second_connect.push(1); // AF_INET
        second_connect.extend_from_slice(&listener.local_addr().unwrap().port().to_be_bytes());
        second_connect.extend_from_slice(&[127, 0, 0, 1]);
        let reply =
            driver.control_with_proc(owner.pid(), None, CONTROL_MAGIC + CONNECT, &second_connect);
        assert_eq!(reply, [0, b'e', b'a', b'l', b'r', b'e', b'a', b'd', b'y']);
        assert!(
            driver.wr().connecting,
            "re-entrant CONNECT must not clear pending wr.connecting"
        );
        assert_eq!(
            driver.state().connecting.as_ref().map(|op| op.reference),
            Some(7)
        );

        // Original async connect still completes normally on `ready(Interest::Write, 1)` and
        // delivers only `{inet_async, Port, 7, ok}`.
        driver.ready(Interest::Write, 1);
        assert!(!driver.wr().connecting);
        assert!(driver.state().phase == Phase::Connected);
        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let msg = p.mbox.peek().expect("inet_async ok reply for original connect");
        let elems = msg.tuple_elems();
        assert_eq!(elems[0], crate::atom!("inet_async"));
        assert_eq!(elems[1], port);
        assert_eq!(elems[2], Eterm::small(7));
        assert_eq!(elems[3], Eterm::OK);
        let _ = p.mbox.remove();
        assert!(p.mbox.peek().is_none(), "expected only the original connect reply");
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn active_once_passive_window_rst_preserves_econnreset() {
        use std::io::Write as _;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_332);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_332);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.packet = 3; // {packet, 4}
            st.opts.set_numeric(39, 1); // show_econnreset = true
            st.opts.active = Active::Once;
            let read_watch = driver.prepare_schedule_read(&mut st);
            drop(st);
            driver
            .apply_read_watch(read_watch, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();
        }

        // Deliver Req 1 so socket drops to Active::No.
        peer.write_all(&[0, 0, 0, 4, b'p', b'i', b'n', b'g']).unwrap();
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            let p = unsafe { owner.cell.proc_mut() };
            scheduler::fetch_signals(p);
            if p.mbox.peek().is_some() {
                let _ = p.mbox.remove();
                break;
            }
            assert!(Instant::now() < deadline, "timed out waiting for ping");
            std::thread::sleep(Duration::from_millis(1));
        }

        // Force peer RST (SO_LINGER {1, 0}) during the passive window.
        let linger = libc::linger {
            l_onoff: 1,
            l_linger: 0,
        };
        let rc = unsafe {
            libc::setsockopt(
                peer.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_LINGER,
                (&linger as *const libc::linger).cast(),
                std::mem::size_of::<libc::linger>() as libc::socklen_t,
            )
        };
        assert_eq!(
            rc,
            0,
            "setsockopt(SO_LINGER) failed: {}",
            std::io::Error::last_os_error()
        );
        let server_fd = driver
            .state()
            .fd
            .as_ref()
            .expect("accepted server fd")
            .as_raw_fd();
        drop(peer);
        let rst_deadline = Instant::now() + Duration::from_secs(2);
        loop {
            let mut pfd = libc::pollfd {
                fd: server_fd,
                events: libc::POLLIN | libc::POLLERR | libc::POLLHUP,
                revents: 0,
            };
            let n = unsafe { libc::poll(&mut pfd, 1, 50) };
            if n > 0 {
                assert_eq!(
                    pfd.revents & libc::POLLNVAL,
                    0,
                    "poll() reported POLLNVAL on server socket"
                );
                if pfd.revents & (libc::POLLIN | libc::POLLERR | libc::POLLHUP) != 0 {
                    break;
                }
            } else if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.raw_os_error() != Some(libc::EINTR) {
                    panic!("poll() failed waiting for peer RST: {err}");
                }
            }
            assert!(
                Instant::now() < rst_deadline,
                "timed out waiting for peer RST readiness on server socket"
            );
        }

        // Re-arm Active::Once: application read must observe `{tcp_error, Port, econnreset}`!
        {
            let mut st = driver.state();
            st.opts.active = Active::Once;
            driver.pump_read(&mut st, None);
        }
        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let msg = p.mbox.peek().expect("expected tcp_error econnreset after passive RST");
        let elems = msg.tuple_elems();
        assert_eq!(elems[0], crate::atom!("tcp_error"));
        assert_eq!(elems[1], port);
        assert_eq!(elems[2], crate::atom::atom("econnreset"));
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn deferred_read_watch_skips_stale_arm_after_cancel_or_close() {
        use std::net::{TcpListener, TcpStream};

        let owner = crate::scheduler::TestProcGuard::register(990_333);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let _peer = TcpStream::connect(addr).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();
        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        // `SocketFd::from_existing(..., true)` dups the descriptor; assert on the dup'd fd.
        let dup_fd = fd.as_raw_fd();
        let poller = io_poller::for_fd(dup_fd).unwrap();

        let port = Eterm::from_port(990_333);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);

        // 1. Positive calibration: applying a live Arm registers `dup_fd` in `io_poller`,
        //    and cancelling removes it.
        let live_arm = {
            let mut st = driver.state();
            st.fd = Some(Arc::new(fd));
            st.phase = Phase::Connected;
            st.opts.active = Active::Once;
            driver.prepare_schedule_read(&mut st)
        };
        assert!(matches!(live_arm, ReadWatchAction::Arm { .. }));
        driver
            .apply_read_watch(live_arm, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();
        assert!(
            poller.has_entry(dup_fd),
            "positive calibration: dup_fd must be registered in io_poller"
        );
        let cancel_fd = {
            let mut st = driver.state();
            st.opts.active = Active::No;
            driver.prepare_cancel_read_watch(&mut st)
        };
        driver.apply_cancel_read_watch(cancel_fd.expect("armed read watch"));
        assert!(!poller.has_entry(dup_fd));

        // 2. Stale Arm prepared then cancelled before apply_read_watch must be a no-op.
        let stale_arm = {
            let mut st = driver.state();
            st.opts.active = Active::Once;
            driver.prepare_schedule_read(&mut st)
        };
        assert!(matches!(stale_arm, ReadWatchAction::Arm { .. }));
        let cancel_fd = {
            let mut st = driver.state();
            st.opts.active = Active::No;
            driver.prepare_cancel_read_watch(&mut st)
        };
        if let Some(cfd) = cancel_fd {
            driver.apply_cancel_read_watch(cfd);
        }
        driver
            .apply_read_watch(stale_arm, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();
        assert!(!poller.has_entry(dup_fd));

        // 3. Late Arm holding `Weak<SocketFd>` must NOT prevent `close()` from exclusively
        //    unwrapping and closing `SocketFd`, and late `apply_read_watch` must skip arming.
        let fd_weak = {
            let st = driver.state();
            Arc::downgrade(st.fd.as_ref().unwrap())
        };
        let late_arm = {
            let mut st = driver.state();
            st.opts.active = Active::Once;
            driver.prepare_schedule_read(&mut st)
        };
        assert!(matches!(late_arm, ReadWatchAction::Arm { .. }));
        driver.close();
        assert_eq!(driver.read_arm_wanted.load(Ordering::Acquire), 0);
        // Because `late_arm` holds only `Weak<SocketFd>`, `close()` unwrapped and dropped `fd`.
        assert!(
            fd_weak.upgrade().is_none(),
            "deferred ReadWatchAction must not hold a strong Arc<SocketFd> across close()"
        );
        driver
            .apply_read_watch(late_arm, ReadWatchFailure::Sync { caller_serial: None })
            .unwrap();
        assert!(!poller.has_entry(dup_fd));
    }

    #[test]
    fn timed_out_after_close_does_not_overwrite_closed_phase() {
        let owner = crate::scheduler::TestProcGuard::register(990_334);
        let port = Eterm::from_port(990_334);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        let serial = {
            let mut st = driver.state();
            st.phase = Phase::Connecting;
            let op = Driver::reserve_operation(&mut st, owner.pid(), 0).unwrap();
            let serial = op.serial;
            st.connecting = Some(op);
            serial
        };
        driver.close();
        assert!(driver.state().phase == Phase::Closed);
        driver.timed_out(serial);
        assert!(
            driver.state().phase == Phase::Closed,
            "timed_out after close() must not revert Phase::Closed to Phase::Bound"
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn accept_infinity_completes_immediately_without_epoll_when_backlogged() {
        use std::net::{TcpListener, TcpStream};

        let owner = crate::scheduler::TestProcGuard::register(990_335);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();

        // Queue a pending connection in the kernel accept backlog before issuing ACCEPT.
        let _client = TcpStream::connect(addr).unwrap();
        let fd = SocketFd::from_existing(listener.as_raw_fd(), true).unwrap();
        let dup_fd = fd.as_raw_fd();
        let poller = io_poller::for_fd(dup_fd).unwrap();

        let port = Eterm::from_port(990_335);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(Arc::new(fd));
            st.phase = Phase::Listen;
            st.family = 1;
        }

        assert_eq!(driver.state().next_watch, 0);

        // Issue ACCEPT with `time = u32::MAX` (infinity).
        let reply = driver.control_with_proc(
            owner.pid(),
            None,
            CONTROL_MAGIC + ACCEPT,
            &u32::MAX.to_be_bytes(),
        );
        assert_eq!(reply[0], 1, "expected INET_REP_OK");
        // Must have completed synchronously without ever scheduling a read watch in io_poller.
        assert_eq!(
            driver.state().next_watch,
            0,
            "backlogged ACCEPT(infinity) must not schedule any read watch"
        );
        assert!(
            !poller.has_entry(dup_fd),
            "backlogged ACCEPT(infinity) must complete immediately without epoll registration"
        );
        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let msg = p
            .mbox
            .peek()
            .expect("expected immediate inet_async ok reply for backlogged accept");
        let elems = msg.tuple_elems();
        assert_eq!(elems[0], crate::atom!("inet_async"));
        assert_eq!(elems[1], port);
        assert_eq!(elems[3].tuple_elems()[0], Eterm::OK);
        let child_port = elems[3].tuple_elems()[1];
        assert!(child_port.is_port());
        crate::port::exit_signal(child_port, owner.pid(), Eterm::NORMAL);
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn pending_accept_exit_cancels_last_watch_and_late_timeout() {
        let old = crate::scheduler::TestProcGuard::register(990_445);
        let replacement = crate::scheduler::TestProcGuard::register(990_446);
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let fd = Arc::new(SocketFd::from_existing(listener.as_raw_fd(), true).unwrap());
        let raw = fd.as_raw_fd();
        let poller = io_poller::for_fd(raw).unwrap();
        let port = Eterm::from_port(990_445);
        let driver = Driver::new(port, old.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(Arc::clone(&fd));
            st.phase = Phase::Listen;
            st.family = 1;
        }
        let queue = |caller: &crate::scheduler::TestProcGuard| {
            let p = unsafe { caller.cell.proc_mut() };
            let reply = driver.control_with_proc(
                caller.pid(),
                Some(p),
                CONTROL_MAGIC + ACCEPT,
                &60_000_u32.to_be_bytes(),
            );
            assert_eq!(reply[0], 1);
            let st = driver.state();
            let op = st.accepts.back().unwrap();
            assert!(op.timer.is_some());
            assert!(p.monitors.iter().any(|m| matches!(
                m,
                MonEntry::In { ref_id, watcher, .. } if *ref_id == op.serial && *watcher == port
            )));
            op.serial
        };
        let retired = queue(&old);
        assert!(poller.has_entry(raw));

        old.cell.sh.alive.store(false, Ordering::Release);
        driver.accept_caller_exited(retired);
        assert!(driver.state().accepts.is_empty());
        assert!(!poller.has_entry(raw));

        let current = queue(&replacement);
        driver.timed_out(retired);
        driver.accept_caller_exited(retired);
        assert_eq!(driver.state().accepts.front().unwrap().serial, current);
        assert!(poller.has_entry(raw));
        driver.close();
        driver.timed_out(current);
        driver.accept_caller_exited(current);
        assert!(!poller.has_entry(raw));
        let p = unsafe { replacement.cell.proc_mut() };
        scheduler::fetch_signals(p);
        assert!(p.monitors.is_empty());
        assert_eq!(p.mbox.len(), 1);
        let msg = p
            .mbox
            .peek()
            .expect("pending accept gets its close notification");
        assert_eq!(
            msg.tuple_elems()[3].tuple_elems(),
            &[Eterm::ERROR, crate::atom!("closed")],
        );
    }

    #[test]
    fn accept_ready_keeps_backlog_for_live_waiter_during_exit() {
        let old = crate::scheduler::TestProcGuard::register(990_447);
        let live = crate::scheduler::TestProcGuard::register(990_448);
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let fd = SocketFd::from_existing(listener.as_raw_fd(), true).unwrap();
        let port = Eterm::from_port(990_447);
        let driver = Driver::new(port, live.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            st.fd = Some(Arc::new(fd));
            st.phase = Phase::Listen;
            st.family = 1;
            for caller in [&old, &live] {
                let mut op = Driver::reserve_operation(&mut st, caller.pid(), 0).unwrap();
                driver.arm_accept(&mut op, u32::MAX, Some(unsafe { caller.cell.proc_mut() }))
                    .unwrap();
                st.accepts.push_back(op);
            }
            // Hold the listener state as if finalize has marked the caller dead
            // but its cancellation is still waiting behind the I/O callback.
            old.cell.sh.alive.store(false, Ordering::Release);
            let _client = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            // The poller calls when the listener is readable. On macOS that is some microseconds after
            // `connect` has returned, and `accept` finds nothing before.
            let mut ready = libc::pollfd { fd: listener.as_raw_fd(), events: libc::POLLIN, revents: 0 };
            assert_eq!(unsafe { libc::poll(&mut ready, 1, 5_000) }, 1);
            driver.accept_ready(&mut st);
            assert!(st.accepts.is_empty());
        }
        let p = unsafe { live.cell.proc_mut() };
        scheduler::fetch_signals(p);
        assert!(p.monitors.is_empty());
        let msg = p
            .mbox
            .peek()
            .expect("the live waiter gets the first connection");
        let [status, child_port] = msg.tuple_elems()[3].tuple_elems() else {
            panic!("expected accepted port, got {msg:?}");
        };
        assert_eq!(*status, Eterm::OK);
        assert!(child_port.is_port());
        crate::port::exit_signal(*child_port, live.pid(), Eterm::NORMAL);
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn active_once_reuses_persistent_read_watch_and_lazy_disarms_when_passive() {
        use std::io::Write as _;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_336);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let mut peer = TcpStream::connect(addr).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let dup_fd = fd.as_raw_fd();
        let poller = io_poller::for_fd(dup_fd).unwrap();
        let port = Eterm::from_port(990_336);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.opts.packet = 3; // {packet, 4}
        }

        let set_active_once = |d: &Arc<Driver>| {
            let reply = d.control_with_proc(
                owner.pid(),
                None,
                CONTROL_MAGIC + SETOPTS,
                &[ACTIVE, 0, 0, 0, 2], // {active, once}
            );
            assert_eq!(reply[0], 1, "expected INET_REP_OK for setopts active:once");
        };
        let wait_msg = |expected: &[u8]| {
            let deadline = Instant::now() + Duration::from_secs(2);
            loop {
                let p = unsafe { owner.cell.proc_mut() };
                scheduler::fetch_signals(p);
                if p.mbox.peek().is_some() {
                    let owned = p.mbox.remove().unwrap();
                    let elems = owned.term.tuple_elems();
                    assert_eq!(elems[0], crate::atom!("tcp"));
                    assert_eq!(crate::binary::as_bytes(elems[2]), Some(expected));
                    return;
                }
                if Instant::now() >= deadline {
                    let st = driver.state();
                    panic!(
                        "timed out waiting for tcp msg {:?}, active_is_no={} armed={:?}",
                        expected,
                        st.opts.active == Active::No,
                        st.armed[Interest::Read as usize],
                    );
                }
                std::thread::sleep(Duration::from_millis(1));
            }
        };

        // 1. Arm {active, once} on empty socket -> registers persistent EPOLLIN once.
        set_active_once(&driver);
        let watch_id_1 = driver.state().armed[Interest::Read as usize]
            .expect("active:once must arm read watch on EAGAIN");
        assert!(driver.read_persistent.load(Ordering::Acquire));

        // 2. Deliver msg 1 -> drops to Active::No but keeps persistent watch armed.
        peer.write_all(&[0, 0, 0, 4, b'm', b's', b'g', b'1']).unwrap();
        wait_msg(b"msg1");
        assert!(driver.state().opts.active == Active::No);
        assert_eq!(driver.state().armed[Interest::Read as usize], Some(watch_id_1));

        // 3. Re-arm {active, once} -> reuses the EXACT same watch_id_1 with zero epoll_ctl!
        set_active_once(&driver);
        assert_eq!(driver.state().armed[Interest::Read as usize], Some(watch_id_1));
        peer.write_all(&[0, 0, 0, 4, b'm', b's', b'g', b'2']).unwrap();
        wait_msg(b"msg2");
        assert_eq!(driver.state().armed[Interest::Read as usize], Some(watch_id_1));

        // 4. Write msg 3 while socket stays passive -> ready_persistent lazy-disarms without
        //    calling recv(), preserving msg 3 for the next {active, once}.
        peer.write_all(&[0, 0, 0, 4, b'm', b's', b'g', b'3']).unwrap();
        let deadline = Instant::now() + Duration::from_secs(2);
        while poller.has_entry(dup_fd) && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(
            !poller.has_entry(dup_fd),
            "ready_persistent must lazy-disarm when kernel fires while passive"
        );
        set_active_once(&driver);
        wait_msg(b"msg3");

        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn passive_window_peer_fin_and_rst_deliver_closed_and_econnreset() {
        use std::io::Write as _;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let wait_next_msg = |owner: &crate::scheduler::TestProcGuard| -> crate::heap::OwnedTerm {
            let deadline = Instant::now() + Duration::from_secs(2);
            loop {
                let p = unsafe { owner.cell.proc_mut() };
                scheduler::fetch_signals(p);
                if p.mbox.peek().is_some() {
                    return p.mbox.remove().unwrap();
                }
                assert!(Instant::now() < deadline, "timed out waiting for mailbox message");
                std::thread::sleep(Duration::from_millis(1));
            }
        };

        // Part A: peer FIN during passive window -> lazy-disarm -> next {active, once} gets tcp_closed.
        {
            let owner = crate::scheduler::TestProcGuard::register(990_337);
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let mut peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (server, _) = listener.accept().unwrap();
            server.set_nonblocking(true).unwrap();

            let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
            let dup_fd = fd.as_raw_fd();
            let poller = io_poller::for_fd(dup_fd).unwrap();
            let port = Eterm::from_port(990_337);
            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            {
                let mut st = driver.state();
                let mut wr = driver.wr();
                let fd = Arc::new(fd);
                st.fd = Some(Arc::clone(&fd));
                wr.fd = Some(fd);
                st.phase = Phase::Connected;
                st.opts.binary = true;
            }

            let reply = driver.control_with_proc(
                owner.pid(),
                None,
                CONTROL_MAGIC + SETOPTS,
                &[ACTIVE, 0, 0, 0, 2],
            );
            assert_eq!(reply[0], 1);
            peer.write_all(b"hi").unwrap();
            let owned = wait_next_msg(&owner);
            let m = owned.term.tuple_elems();
            assert_eq!(m[0], crate::atom!("tcp"));
            assert!(driver.state().opts.active == Active::No);
            assert!(driver.read_persistent.load(Ordering::Acquire));

            // Close peer (FIN) while socket is passive; persistent watch lazy-disarms.
            drop(peer);
            let deadline = Instant::now() + Duration::from_secs(2);
            while poller.has_entry(dup_fd) && Instant::now() < deadline {
                std::thread::sleep(Duration::from_millis(1));
            }
            assert!(!poller.has_entry(dup_fd));

            // Next {active, once} must observe EOF and deliver {tcp_closed, port}.
            let reply = driver.control_with_proc(
                owner.pid(),
                None,
                CONTROL_MAGIC + SETOPTS,
                &[ACTIVE, 0, 0, 0, 2],
            );
            assert_eq!(reply[0], 1);
            let owned = wait_next_msg(&owner);
            let m = owned.term.tuple_elems();
            assert_eq!(m[0], crate::atom!("tcp_closed"));
            assert_eq!(m[1], port);
            driver.close();
        }

        // Part B: peer RST during passive window (show_econnreset=true) -> next recv gets econnreset.
        {
            let owner = crate::scheduler::TestProcGuard::register(990_338);
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let mut peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (server, _) = listener.accept().unwrap();
            server.set_nonblocking(true).unwrap();

            let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
            let dup_fd = fd.as_raw_fd();
            let poller = io_poller::for_fd(dup_fd).unwrap();
            let port = Eterm::from_port(990_338);
            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            {
                let mut st = driver.state();
                let mut wr = driver.wr();
                let fd = Arc::new(fd);
                st.fd = Some(Arc::clone(&fd));
                wr.fd = Some(fd);
                st.phase = Phase::Connected;
                st.opts.binary = true;
                st.opts.set_numeric(39, 1); // show_econnreset = true
            }

            let reply = driver.control_with_proc(
                owner.pid(),
                None,
                CONTROL_MAGIC + SETOPTS,
                &[ACTIVE, 0, 0, 0, 2],
            );
            assert_eq!(reply[0], 1);
            peer.write_all(b"hi").unwrap();
            let owned = wait_next_msg(&owner);
            let m = owned.term.tuple_elems();
            assert_eq!(m[0], crate::atom!("tcp"));
            assert!(driver.state().opts.active == Active::No);

            // Force TCP RST on close via SO_LINGER { l_onoff: 1, l_linger: 0 }.
            let linger = libc::linger {
                l_onoff: 1,
                l_linger: 0,
            };
            let rc = unsafe {
                libc::setsockopt(
                    peer.as_raw_fd(),
                    libc::SOL_SOCKET,
                    libc::SO_LINGER,
                    (&linger as *const libc::linger).cast(),
                    std::mem::size_of::<libc::linger>() as libc::socklen_t,
                )
            };
            assert_eq!(rc, 0);
            drop(peer);

            let deadline = Instant::now() + Duration::from_secs(2);
            while poller.has_entry(dup_fd) && Instant::now() < deadline {
                std::thread::sleep(Duration::from_millis(1));
            }
            assert!(!poller.has_entry(dup_fd));

            // Subsequent TCP_RECV must deliver {inet_async, port, ref, {error, econnreset}}.
            let reply = driver.control_with_proc(
                owner.pid(),
                None,
                CONTROL_MAGIC + TCP_RECV,
                &[0, 0, 0x07, 0xd0, 0, 0, 0, 0], // timeout=2000ms, len=0
            );
            assert_eq!(reply[0], 1);
            let owned = wait_next_msg(&owner);
            let m = owned.term.tuple_elems();
            assert_eq!(m[0], crate::atom!("inet_async"));
            assert_eq!(m[1], port);
            let status = m[3].tuple_elems();
            assert_eq!(status[0], crate::atom!("error"));
            assert_eq!(status[1], crate::atom!("econnreset"));
            driver.close();
        }
    }

    /// A connected passive binary TCP port and its peer, for the `recv(N)` fill tests.
    #[cfg(target_os = "linux")]
    struct FillHarness {
        owner: crate::scheduler::TestProcGuard,
        peer: std::net::TcpStream,
        driver: Arc<Driver>,
        port: Eterm,
    }

    #[cfg(target_os = "linux")]
    impl FillHarness {
        fn new(id: u64) -> Self {
            use std::net::{TcpListener, TcpStream};
            let owner = crate::scheduler::TestProcGuard::register(id);
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (server, _) = listener.accept().unwrap();
            server.set_nonblocking(true).unwrap();
            // The driver holds the only descriptor of the socket, so its close (EOF, `close`)
            // ends the socket and its poller registration as a port's close does.
            let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
            drop(server);
            let port = Eterm::from_port(id);
            let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
            {
                let mut st = driver.state();
                let mut wr = driver.wr();
                let fd = Arc::new(fd);
                st.fd = Some(Arc::clone(&fd));
                wr.fd = Some(fd);
                st.phase = Phase::Connected;
                st.opts.binary = true;
            }
            FillHarness { owner, peer, driver, port }
        }

        fn recv(&self, timeout_ms: u32, len: u32) {
            let mut args = timeout_ms.to_be_bytes().to_vec();
            args.extend(len.to_be_bytes());
            let reply = self.driver.control_with_proc(self.owner.pid(), None, CONTROL_MAGIC + TCP_RECV, &args);
            assert_eq!(reply[0], 1);
        }

        fn setopt(&self, opt: u8, value: u32) {
            let mut args = vec![opt];
            args.extend(value.to_be_bytes());
            let reply = self.driver.control_with_proc(self.owner.pid(), None, CONTROL_MAGIC + SETOPTS, &args);
            assert_eq!(reply[0], 1, "setopts: INET_REP_OK");
        }

        fn send(&mut self, bytes: &[u8]) {
            use std::io::Write as _;
            self.peer.write_all(bytes).unwrap();
        }

        /// The next message: its elements (the message is kept alive by the returned owner).
        fn next(&self) -> (Vec<Eterm>, crate::heap::OwnedTerm) {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
            loop {
                let p = unsafe { self.owner.cell.proc_mut() };
                scheduler::fetch_signals(p);
                if p.mbox.peek().is_some() {
                    let msg = p.mbox.remove().unwrap();
                    return (msg.term.tuple_elems().to_vec(), msg);
                }
                assert!(std::time::Instant::now() < deadline, "no message");
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        }

        /// The next `{inet_async, Port, Ref, Status}`: `(ok | error, Data | Reason)`.
        fn next_async(&self) -> (Eterm, Eterm, crate::heap::OwnedTerm) {
            let (m, msg) = self.next();
            assert_eq!(m[0], crate::atom!("inet_async"));
            assert_eq!(m[1], self.port);
            let status = m[3].tuple_elems();
            (status[0], status[1], msg)
        }

        fn wait_fill(&self, filled: usize) {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
            while self.driver.state().fill.as_ref().map_or(0, |f| f.filled) < filled {
                if std::time::Instant::now() >= deadline {
                    let st = self.driver.state();
                    let mut avail: libc::c_int = 0;
                    if let Some(fd) = st.fd.as_ref() {
                        unsafe { libc::ioctl(fd.as_raw_fd(), libc::FIONREAD, &mut avail) };
                    }
                    panic!(
                        "fill never reached {filled}: fill={:?} recv={} recv_len={:?} inbuf={}/{} connected={} passive={} fd={:?} kernel_unread={} read_persistent={} raw={}",
                        st.fill.as_ref().map(|f| (f.filled, f.want)),
                        st.recv.is_some(),
                        st.recv.as_ref().map(|r| r.length),
                        st.inbuf_pos,
                        st.inbuf.len(),
                        st.phase == Phase::Connected,
                        st.opts.active == Active::No,
                        st.fd.as_ref().map(|f| f.as_raw_fd()),
                        avail,
                        self.driver.read_persistent.load(Ordering::Acquire),
                        st.packet() == Ty::Raw,
                    );
                }
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        }
    }

    #[cfg(target_os = "linux")]
    fn fill_data(n: u32) -> Vec<u8> {
        (0..n).map(|i| (i % 253) as u8).collect()
    }

    /// A passive raw `recv(N)` of at least a page reads into the binary it returns (OTP
    /// `tcp_recv` reads into a receive binary of the asked length): the reply is one
    /// carrier-backed binary of N bytes whatever the reads were (short reads wait for more),
    /// and bytes past N stay for the next `recv`.
    #[cfg(target_os = "linux")]
    #[test]
    fn passive_recv_of_a_length_fills_the_binary_it_returns() {
        let mut h = FillHarness::new(990_341);
        let data = fill_data(100_010);
        h.recv(5_000, 100_000);
        h.send(&data[..40_000]);
        h.wait_fill(40_000);
        h.send(&data[40_000..]);
        let (tag, bin, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("ok"));
        assert_eq!(crate::binary::as_bytes(bin).unwrap(), &data[..100_000]);
        let rc = bin.word(1) as *const crate::binary::RcBinary;
        assert!(unsafe { matches!((*rc).owner, crate::binary::BlobOwner::Carrier { .. }) && (*rc).cap() >= 100_000 });
        h.recv(5_000, 0);
        let (tag, bin, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("ok"));
        assert_eq!(crate::binary::as_bytes(bin).unwrap(), &data[100_000..]);
        h.driver.close();
    }

    /// What a `recv(N)` that does not complete leaves: its filled bytes are unread input, in
    /// order, for whatever reads next (OTP keeps them in the port's buffer): a `recv` of the
    /// same length goes on filling, a `recv` of another length, `{active, once}`, `{active,
    /// true}` and a `packet` change see them first.
    #[cfg(target_os = "linux")]
    #[test]
    fn passive_recv_fill_bytes_stay_unread_input_when_the_recv_ends() {
        let mut h = FillHarness::new(990_342);
        let data = fill_data(200_000);
        // Timeout, then the same length again: it goes on from what was read.
        h.recv(1_000, 100_000);
        h.send(&data[..30_000]);
        h.wait_fill(30_000);
        let (tag, reason, _msg) = h.next_async();
        assert_eq!((tag, reason), (crate::atom!("error"), crate::atom!("timeout")));
        h.recv(5_000, 100_000);
        h.send(&data[30_000..100_000]);
        let (tag, bin, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("ok"));
        assert_eq!(crate::binary::as_bytes(bin).unwrap(), &data[..100_000]);

        // Timeout, then a shorter recv: answered from the bytes already read, no new input.
        h.recv(1_000, 100_000);
        h.send(&data[100_000..130_000]);
        h.wait_fill(30_000);
        let (tag, _, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("error"));
        h.recv(5_000, 20_000);
        let (tag, bin, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("ok"));
        assert_eq!(crate::binary::as_bytes(bin).unwrap(), &data[100_000..120_000]);
        assert!(h.driver.state().fill.is_none());

        // {active, once}: the 10,000 bytes left are the next message.
        h.setopt(ACTIVE, 2);
        let (m, _msg) = h.next();
        assert_eq!(m[0], crate::atom!("tcp"));
        assert_eq!(crate::binary::as_bytes(m[2]).unwrap(), &data[120_000..130_000]);

        // Filled bytes, then {active, true}: delivered first, in order.
        h.recv(1_000, 100_000);
        h.send(&data[130_000..150_000]);
        h.wait_fill(20_000);
        let (tag, _, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("error"));
        h.setopt(ACTIVE, 1);
        let mut got = Vec::new();
        while got.len() < 20_000 {
            let (m, _msg) = h.next();
            assert_eq!(m[0], crate::atom!("tcp"));
            got.extend_from_slice(crate::binary::as_bytes(m[2]).unwrap());
        }
        assert_eq!(&got[..], &data[130_000..150_000]);
        h.setopt(ACTIVE, 0);

        // Filled bytes, then {packet, line}: framed from the first filled byte.
        let mut lines = b"one\ntwo\n".to_vec();
        lines.extend(std::iter::repeat_n(b'x', 9_000));
        lines.push(b'\n');
        h.recv(1_000, 100_000);
        h.send(&lines);
        h.wait_fill(lines.len());
        let (tag, _, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("error"));
        h.setopt(PACKET, 8);
        h.recv(5_000, 0);
        let (tag, line, _msg) = h.next_async();
        assert_eq!(tag, crate::atom!("ok"));
        assert_eq!(crate::binary::as_bytes(line).unwrap(), b"one\n");
        h.driver.close();
    }

    /// The peer ends its side while a `recv(N)` is filling: the recv gets `{error, closed}`,
    /// as OTP's does when the socket closes before N bytes; closing the port with a partial
    /// fill is an ordinary close (the fill goes with the port).
    #[cfg(target_os = "linux")]
    #[test]
    fn passive_recv_fill_ends_with_the_connection() {
        let mut h = FillHarness::new(990_343);
        let data = fill_data(30_000);
        h.recv(5_000, 100_000);
        h.send(&data);
        h.wait_fill(30_000);
        h.peer.shutdown(std::net::Shutdown::Write).unwrap();
        let (tag, reason, _msg) = h.next_async();
        assert_eq!((tag, reason), (crate::atom!("error"), crate::atom!("closed")));
        drop(h);

        let mut h = FillHarness::new(990_344);
        h.recv(5_000, 100_000);
        h.send(&data);
        h.wait_fill(30_000);
        h.driver.close();
        assert!(h.driver.state().fd.is_none());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn recv_timeout_cancels_persistent_read_watch() {
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_339);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let _peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let dup_fd = fd.as_raw_fd();
        let poller = io_poller::for_fd(dup_fd).unwrap();
        let port = Eterm::from_port(990_339);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
        }

        // Issue TCP_RECV with 30 ms timeout on an idle socket -> arms persistent read watch.
        let reply = driver.control_with_proc(
            owner.pid(),
            None,
            CONTROL_MAGIC + TCP_RECV,
            &[0, 0, 0, 30, 0, 0, 0, 0], // timeout=30ms, len=0
        );
        assert_eq!(reply[0], 1);
        assert!(poller.has_entry(dup_fd));

        // Wait for {inet_async, port, ref, {error, timeout}} and verify epoll entry is cleaned up.
        let deadline = Instant::now() + Duration::from_secs(2);
        let msg = loop {
            let p = unsafe { owner.cell.proc_mut() };
            scheduler::fetch_signals(p);
            if p.mbox.peek().is_some() {
                break p.mbox.remove().unwrap();
            }
            assert!(Instant::now() < deadline, "timed out waiting for recv timeout");
            std::thread::sleep(Duration::from_millis(1));
        };
        let elems = msg.term.tuple_elems();
        assert_eq!(elems[0], crate::atom!("inet_async"));
        assert_eq!(elems[1], port);
        let status = elems[3].tuple_elems();
        assert_eq!(status[0], crate::atom!("error"));
        assert_eq!(status[1], crate::atom!("timeout"));

        assert!(
            !poller.has_entry(dup_fd),
            "recv timeout must cancel epoll registration"
        );
        assert!(driver.state().armed[Interest::Read as usize].is_none());
        driver.close();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn ready_persistent_keeps_watch_armed_when_passive_fd_is_already_drained() {
        use std::io::Write as _;
        use std::net::{TcpListener, TcpStream};
        use std::time::{Duration, Instant};

        let owner = crate::scheduler::TestProcGuard::register(990_340);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (server, _) = listener.accept().unwrap();
        server.set_nonblocking(true).unwrap();

        let fd = SocketFd::from_existing(server.as_raw_fd(), true).unwrap();
        let dup_fd = fd.as_raw_fd();
        let poller = io_poller::for_fd(dup_fd).unwrap();
        let port = Eterm::from_port(990_340);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(fd);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
            st.opts.binary = true;
        }

        let reply = driver.control_with_proc(
            owner.pid(),
            None,
            CONTROL_MAGIC + SETOPTS,
            &[ACTIVE, 0, 0, 0, 2],
        );
        assert_eq!(reply[0], 1);
        let watch_id = driver.state().armed[Interest::Read as usize].unwrap();

        // Deliver a frame so the socket becomes passive with an empty kernel receive buffer.
        peer.write_all(b"ok").unwrap();
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            let p = unsafe { owner.cell.proc_mut() };
            scheduler::fetch_signals(p);
            if p.mbox.peek().is_some() {
                let _ = p.mbox.remove();
                break;
            }
            assert!(Instant::now() < deadline, "timed out waiting for frame");
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(driver.state().opts.active == Active::No);
        assert_eq!(driver.state().armed[Interest::Read as usize], Some(watch_id));
        assert!(poller.has_entry(dup_fd));

        // Simulate a stale duplicate LT notification arriving after the frame was drained:
        // off-lock poll(0) sees rc == 0 so the persistent watch must stay armed.
        driver.ready_persistent(Interest::Read, watch_id);
        assert_eq!(
            driver.state().armed[Interest::Read as usize],
            Some(watch_id),
            "stale duplicate LT notification on drained passive fd must keep watch armed"
        );
        assert!(
            poller.has_entry(dup_fd),
            "stale duplicate LT notification must not remove epoll entry"
        );
        driver.close();
    }

    #[test]
    fn send_sync_fast_path_raw_line_and_packet4() {
        use std::io::Read;
        use std::os::fd::IntoRawFd;

        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let client = std::net::TcpStream::connect(addr).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        client.set_nonblocking(true).unwrap();

        let owner = crate::scheduler::TestProcGuard::register(990_401);
        let p = unsafe { owner.cell.proc_mut() };
        let driver = Driver::new(Eterm::from_port(990_401), owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(SocketFd::from_existing(client.into_raw_fd(), false).unwrap());
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
        }

        // 1. Raw mode (packet = 0) with iolist.
        let b1 = crate::heap::make_binary(p, b"hello ");
        let b2 = crate::heap::make_binary(p, b"world");
        let tail = crate::heap::make_cons(p, b2, Eterm::NIL);
        let iolist = crate::heap::make_cons(p, b1, tail);
        assert_eq!(driver.send_sync(iolist, false), SendSyncOutcome::Ok);
        let mut got = [0u8; 11];
        peer.read_exact(&mut got).unwrap();
        assert_eq!(&got, b"hello world");

        // 2. Line mode (packet = 8) sends raw bytes with 0-byte prefix.
        driver.wr().packet = 8;
        let line = crate::heap::make_binary(p, b"PUB t1 1\n");
        assert_eq!(driver.send_sync(line, false), SendSyncOutcome::Ok);
        let mut got_line = [0u8; 9];
        peer.read_exact(&mut got_line).unwrap();
        assert_eq!(&got_line, b"PUB t1 1\n");

        // 3. {packet, 4} (packet = 3) prepends 4-byte big-endian length prefix.
        driver.wr().packet = 3;
        let payload = crate::heap::make_binary(p, b"abcdef");
        assert_eq!(driver.send_sync(payload, false), SendSyncOutcome::Ok);
        let mut got_p4 = [0u8; 10];
        peer.read_exact(&mut got_p4).unwrap();
        assert_eq!(&got_p4[..4], &6u32.to_be_bytes());
        assert_eq!(&got_p4[4..], b"abcdef");

        // No stray inet_reply in caller mailbox; send_stat counted all 3 writes.
        scheduler::fetch_signals(p);
        assert!(p.mbox.peek().is_none());
        assert_eq!(driver.wr().send_stat.count, 3);
        assert_eq!(driver.wr().send_stat.bytes, 11 + 9 + 10);
        driver.close();
    }

    #[test]
    fn send_sync_partial_write_queues_remainder_without_resend_or_inet_reply() {
        use std::io::Read;
        use std::os::fd::IntoRawFd;
        use std::time::Instant;

        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let client = std::net::TcpStream::connect(addr).unwrap();
        let (mut peer, _) = listener.accept().unwrap();
        client.set_nonblocking(true).unwrap();

        let owner = crate::scheduler::TestProcGuard::register(990_402);
        let p = unsafe { owner.cell.proc_mut() };
        let driver = Driver::new(Eterm::from_port(990_402), owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(SocketFd::from_existing(client.into_raw_fd(), false).unwrap());
            // Shrink SO_SNDBUF so a large write reliably triggers a partial kernel write.
            let _ = apply_family_opt(&fd, 1, SNDBUF, 16 * 1024);
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
        }

        // Construct a 2 MiB deterministic pattern so we can verify zero byte duplication.
        let chunk_len = 64 * 1024usize;
        let mut expected = Vec::new();
        let mut saw_queued_partial = false;
        for seq in 0u8..64 {
            let mut buf = vec![0u8; chunk_len];
            for (i, b) in buf.iter_mut().enumerate() {
                *b = seq.wrapping_add((i & 0xff) as u8);
            }
            let bin = crate::heap::make_binary(p, &buf);
            let outcome = driver.send_sync(bin, false);
            match outcome {
                SendSyncOutcome::Ok => {
                    expected.extend_from_slice(&buf);
                    // Check and read the queue under one guard: the poller may finish writing
                    // the remainder and dequeue it as soon as the socket becomes writable.
                    let queued_who = driver.wr().out.front().map(|e| e.who);
                    if let Some(who) = queued_who {
                        saw_queued_partial = true;
                        // Queued partial write must use silent `who = Eterm::NIL`.
                        assert_eq!(who, Eterm::NIL);
                        break;
                    }
                }
                SendSyncOutcome::Fallback => {
                    // Kernel buffer was already completely full (EWOULDBLOCK, 0 bytes written);
                    // stop sending and drain what was accepted.
                    break;
                }
                SendSyncOutcome::Error(e) => panic!("unexpected send_sync error: {e}"),
            }
        }
        assert!(
            !expected.is_empty(),
            "must have sent at least one chunk before buffer filled"
        );
        // If we hit a queued partial write, the next send_sync must fall back while wr.out is
        // non-empty. The poller may have drained the queue in the meantime, in which case a direct
        // write is correct; the byte-for-byte check below then proves it did not jump the queue.
        if saw_queued_partial {
            let tiny = crate::heap::make_binary(p, b"x");
            match driver.send_sync(tiny, false) {
                SendSyncOutcome::Fallback => {}
                SendSyncOutcome::Ok => expected.push(b'x'),
                SendSyncOutcome::Error(e) => panic!("unexpected send_sync error: {e}"),
            }
        }

        // Drain all accepted bytes on peer and verify exact byte-for-byte match (zero duplication).
        let mut received = vec![0u8; expected.len()];
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        peer.read_exact(&mut received).unwrap();
        assert_eq!(received, expected);

        // Wait for queued partial write to finish draining.
        let deadline = Instant::now() + Duration::from_secs(2);
        while !driver.wr().out.is_empty() && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(driver.wr().out.is_empty());

        // Caller mailbox must have ZERO stray `{inet_reply, ...}` messages.
        scheduler::fetch_signals(p);
        assert!(p.mbox.peek().is_none());
        driver.close();
    }

    #[test]
    fn send_sync_guardrails_closed_exiting_and_fallback_conditions() {
        use std::os::fd::IntoRawFd;

        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let client = std::net::TcpStream::connect(addr).unwrap();
        let (_peer, _) = listener.accept().unwrap();
        client.set_nonblocking(true).unwrap();

        let owner = crate::scheduler::TestProcGuard::register(990_403);
        let p = unsafe { owner.cell.proc_mut() };
        let driver = Driver::new(Eterm::from_port(990_403), owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            let mut wr = driver.wr();
            let fd = Arc::new(SocketFd::from_existing(client.into_raw_fd(), false).unwrap());
            st.fd = Some(Arc::clone(&fd));
            wr.fd = Some(fd);
            st.phase = Phase::Connected;
        }
        let ok_bin = crate::heap::make_binary(p, b"ok");

        // 1. Invalid iodata (atom) -> Fallback (so Erlang prim_inet raises badarg).
        assert_eq!(driver.send_sync(Eterm::OK, false), SendSyncOutcome::Fallback);

        // 2. pending_shutdown -> Fallback.
        driver.wr().pending_shutdown = Some(libc::SHUT_WR);
        assert_eq!(driver.send_sync(ok_bin, false), SendSyncOutcome::Fallback);
        driver.wr().pending_shutdown = None;

        // 3. delay_send -> Fallback.
        driver.wr().delay_send = true;
        assert_eq!(driver.send_sync(ok_bin, false), SendSyncOutcome::Fallback);
        driver.wr().delay_send = false;

        // 4. send_timeout -> Fallback.
        driver.wr().has_send_timeout = true;
        assert_eq!(driver.send_sync(ok_bin, false), SendSyncOutcome::Fallback);
        driver.wr().has_send_timeout = false;

        // 5. Unsupported packet mode (HTTP = 10) -> Fallback.
        driver.wr().packet = 10;
        assert_eq!(driver.send_sync(ok_bin, false), SendSyncOutcome::Fallback);
        driver.wr().packet = 0;

        // 6. nosuspend with high_watermark == 0 -> Fallback.
        let saved_hwm = driver.wr().high_watermark;
        driver.wr().high_watermark = 0;
        assert_eq!(driver.send_sync(ok_bin, true), SendSyncOutcome::Fallback);
        driver.wr().high_watermark = saved_hwm;

        // 7. exiting == true -> Fallback (matches OTP 29 prim_inet:send {error, einval} on closed port).
        driver.exiting.store(true, Ordering::Release);
        assert_eq!(driver.send_sync(ok_bin, false), SendSyncOutcome::Fallback);
        driver.exiting.store(false, Ordering::Release);

        // 8. closed == true -> Fallback (matches OTP 29 prim_inet:send {error, einval} on closed port).
        driver.wr().closed = true;
        assert_eq!(driver.send_sync(ok_bin, false), SendSyncOutcome::Fallback);
        driver.wr().closed = false;

        // 9. UDP protocol -> Fallback.
        let udp = Driver::new(Eterm::from_port(990_404), owner.pid(), Protocol::Udp);
        assert_eq!(udp.send_sync(ok_bin, false), SendSyncOutcome::Fallback);

        // 10. bif_send3 with unsupported option `[force]` -> Err(Exc::fallback()).
        let force_opt = crate::heap::make_cons(p, crate::atom!("force"), Eterm::NIL);
        let res = bif_send3(p, &[Eterm::from_port(990_403), ok_bin, force_opt]);
        assert!(res.is_err() && res.unwrap_err().is_fallback());

        driver.close();
    }

    #[test]
    fn getopts_omits_platform_unsupported_ip_options_and_roundtrips_accept_opts() {
        use std::net::{TcpListener, TcpStream};
        use std::os::fd::IntoRawFd;

        // Simulate OpenBSD, where `IP_RECVTOS` (43) and `TCP_KEEP*` (51..=53) are absent
        // from `kernel_opt`.
        fn openbsd_like_kernel_opt(family: u8, key: u8) -> Option<(i32, i32)> {
            match key {
                43 | 51 | 52 | 53 => None,
                other => kernel_opt(family, other),
            }
        }

        let listen = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let addr = listen.local_addr().unwrap();
        let _client = TcpStream::connect(addr).unwrap();
        let (accepted, _) = listen.accept().unwrap();

        let listen_drv = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = listen_drv.state();
            st.family = 1;
            st.fd = Some(Arc::new(
                SocketFd::from_existing(listen.into_raw_fd(), false).unwrap(),
            ));
            st.phase = Phase::Listen;
        }

        // Exact key list queried by OTP `prim_inet:accept_opts` + `inet_tcp:accept_family_opts`:
        // [active, nodelay, keepalive, delay_send, priority, linger, reuseaddr, tos, ttl, recvtos, recvttl]
        let accept_keys: &[u8] = &[ACTIVE, 10, 1, DELAY_SEND, 8, LINGER, 0, 9, 46, 43, 47];
        let mut reply = ControlReply::empty();
        {
            let st = listen_drv.state();
            for &key in accept_keys {
                st.option_with(Protocol::Tcp, key, &mut reply, openbsd_like_kernel_opt)
                    .expect("accept_opts getopts must not fail with einval");
            }
        }
        // `recvtos` (43) must be omitted, not cause einval or emit a bogus entry.
        let mut returned_keys = Vec::new();
        let mut b = Bytes(&reply);
        while !b.0.is_empty() {
            let key = b.byte().unwrap();
            let _val = b.u32().unwrap();
            if key == LINGER {
                let _secs = b.u32().unwrap();
            }
            returned_keys.push(key);
        }
        assert!(
            !returned_keys.contains(&43),
            "unsupported IP_RECVTOS (43) must be omitted from GETOPTS reply: {returned_keys:?}"
        );
        for &required in &[ACTIVE, 10, 1, DELAY_SEND, 8, LINGER, 0, 9, 46, 47] {
            assert!(
                returned_keys.contains(&required),
                "expected supported key {required} in reply: {returned_keys:?}"
            );
        }

        // Round-trip the GETOPTS payload directly into SETOPTS on the accepted socket, as
        // `prim_inet:accept_opts/3` does.
        let accept_drv = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        {
            let mut st = accept_drv.state();
            st.family = 1;
            st.fd = Some(Arc::new(
                SocketFd::from_existing(accepted.into_raw_fd(), false).unwrap(),
            ));
            st.phase = Phase::Connected;
        }
        let set_reply = accept_drv.control_with_proc(
            Eterm::NIL,
            None,
            CONTROL_MAGIC + SETOPTS,
            &reply,
        );
        assert_eq!(set_reply, [1], "SETOPTS on accepted socket must succeed");

        // Unsupported non-omitted options (e.g. TCP_KEEPIDLE=52 on OpenBSD) and unknown keys
        // still return `einval` as in OTP `inet_drv.c:inet_fill_opts`.
        {
            let st = listen_drv.state();
            let mut tmp = ControlReply::empty();
            assert_eq!(
                st.option_with(Protocol::Tcp, 52, &mut tmp, openbsd_like_kernel_opt),
                Err("einval")
            );
            assert_eq!(
                st.option_with(Protocol::Tcp, 255, &mut tmp, openbsd_like_kernel_opt),
                Err("einval")
            );
        }

        // Cross-family `getsockopt` failures (IPv6 tclass/recvtclass on an IPv4 socket) must
        // be omitted rather than fabricating `0` (matching OTP `inet_fill_opts`).
        let cross_reply = listen_drv.control_with_proc(
            Eterm::NIL,
            None,
            CONTROL_MAGIC + GETOPTS,
            &[41, 44, 1],
        );
        assert_eq!(cross_reply.len(), 6, "only SO_KEEPALIVE (1) should be returned: {cross_reply:?}");
        assert_eq!(cross_reply[0], 1);
        assert_eq!(cross_reply[1], 1);

        // Unopened socket omits unset kernel options instead of fabricating `0`.
        let unopened = Driver::new(Eterm::NIL, Eterm::NIL, Protocol::Tcp);
        let unopened_reply = unopened.control_with_proc(
            Eterm::NIL,
            None,
            CONTROL_MAGIC + GETOPTS,
            &[9, 46, ACTIVE],
        );
        assert_eq!(unopened_reply, [1, ACTIVE, 0, 0, 0, 0]);

        accept_drv.close();
        listen_drv.close();
        unopened.close();
    }

    #[test]
    fn setopts_active_once_drains_inbound_for_direct_delivery_preserving_fifo() {
        let owner = crate::scheduler::TestProcGuard::register(990_345);
        let port = Eterm::from_port(990_345);
        let driver = Driver::new(port, owner.pid(), Protocol::Tcp);
        {
            let mut st = driver.state();
            st.phase = Phase::Connected;
            st.opts.binary = true;
            st.inbuf_append(b"hello");
        }
        let p = unsafe { owner.cell.proc_mut() };
        p.shared().inbound.push(crate::mailbox::Signal::Msg(
            crate::heap::OwnedTerm::immediate(Eterm::small(77)),
        ));
        assert!(!p.shared().inbound.is_empty());

        let reply = driver.control_with_proc(
            owner.pid(),
            Some(p),
            CONTROL_MAGIC + SETOPTS,
            &[ACTIVE, 0, 0, 0, 2],
        );
        assert_eq!(reply, [1]);
        assert!(
            p.shared().inbound.is_empty(),
            "prior inbound signal should be drained and TCP frame delivered directly without SignalQueue fallback"
        );
        // FIFO: prior message `77` comes first, followed by `{tcp, port, <<"hello">>}`.
        assert_eq!(p.mbox.peek(), Some(Eterm::small(77)));
        let _ = p.mbox.remove();
        let tcp_msg = p.mbox.peek().expect("direct tcp message");
        assert!(tcp_msg.is_tuple());
        let elems = tcp_msg.tuple_elems();
        assert_eq!(elems.len(), 3);
        assert_eq!(elems[0], crate::atom!("tcp"));
        assert_eq!(elems[1], port);
        assert_eq!(crate::binary::as_bytes(elems[2]), Some(b"hello".as_slice()));
        let _ = p.mbox.remove();
        driver.close();
    }
}
