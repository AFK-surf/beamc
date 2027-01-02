//! OS ports: `open_port({spawn_executable, Path} | {spawn, Cmd}, Opts)` with `binary`,
//! `{packet, 1|2|4}`, `{line, L}`, `stream`, `exit_status`, `use_stdio`, `eof`,
//! `stderr_to_stdout`, `{args, _}`, `{arg0, _}`, `{cd, _}`, `{env, _}`, `in`, `out`, `hide`.
//!
//! On native targets child-process I/O runs on one poll(2)-driven thread (non-blocking pipes, a self-pipe for
//! wake-ups), so no scheduler ever blocks on a port. Incoming data is framed and delivered
//! to the connected process as `{Port, {data, Data}}`; on EOF the port reports
//! `{Port, {exit_status, Status}}` (if requested) and closes, sending exit signals to its
//! links (reason `normal`). Port commands are queued and written as the pipe drains.
//!
//! Wasm connects stdout/stderr directly and treats stdin as EOF. A reactor
//! `open_port({host, Name}, Options)` exchanges complete binary messages with the host.

#[cfg(not(target_arch = "wasm32"))]
mod inet_gethost;
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
#[path = "sys/wasm/inet_gethost.rs"]
mod inet_gethost;
#[cfg(not(target_os = "wasi"))]
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
mod inet_gethost_protocol;
mod ram_file;
#[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
mod serial;

use crate::bif::{BifResult, Exc};
use crate::heap::{self, OwnedTerm};
#[cfg(not(target_os = "wasi"))]
use crate::net::prim_inet::{Driver, Protocol};
use crate::process::Process;
use crate::scheduler;
#[cfg(not(target_arch = "wasm32"))]
use crate::sys::fd as sys;
use crate::term::Eterm;
#[cfg(not(target_arch = "wasm32"))]
use std::collections::VecDeque;
#[cfg(not(target_arch = "wasm32"))]
use std::io::{self, PipeReader, PipeWriter};
#[cfg(not(target_arch = "wasm32"))]
use std::os::fd::AsRawFd;
#[cfg(not(target_arch = "wasm32"))]
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::mpsc;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

#[cfg(not(target_arch = "wasm32"))]
struct SpawnRequest {
    command: Command,
    mask: libc::sigset_t,
    result: mpsc::Sender<io::Result<Child>>,
}

/// Start external commands on an OS stack with the caller's host signal mask.
/// This lets Command use posix_spawn where available.
#[cfg(not(target_arch = "wasm32"))]
fn spawn_child(mut command: Command) -> io::Result<Child> {
    let Some(mask) = crate::os_signals::child_mask()? else {
        return command.spawn();
    };
    static SPAWNER: Mutex<Option<mpsc::Sender<SpawnRequest>>> = Mutex::new(None);
    let spawner = {
        let mut slot = SPAWNER.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(spawner) = slot.as_ref() {
            spawner.clone()
        } else {
            let (send, receive) = mpsc::channel::<SpawnRequest>();
            crate::sys::thread::Builder::new()
                .name("beamrt-spawner".into())
                .spawn(move || {
                    for SpawnRequest {
                        mut command,
                        mask,
                        result,
                    } in receive
                    {
                        let child =
                            crate::os_signals::set_child_mask(&mask).and_then(|()| command.spawn());
                        drop(command); // close the parent's copies of the child's pipe ends
                        if let Err(mpsc::SendError(Ok(mut child))) = result.send(child) {
                            let _ = child.kill();
                            let _ = child.wait();
                        }
                    }
                })?;
            *slot = Some(send.clone());
            send
        }
    };
    let (result, receive) = mpsc::channel();
    spawner
        .send(SpawnRequest {
            command,
            mask,
            result,
        })
        .map_err(|_| io::ErrorKind::BrokenPipe)?;
    receive.recv().map_err(|_| io::ErrorKind::BrokenPipe)?
}

#[derive(Debug, Clone, Default)]
struct PortOpts {
    packet: u8,
    binary: bool,
    exit_status: bool,
    line: Option<usize>,
    eof: bool,
    parallelism: bool,
}

/// Compact port monitor set: keeps the single-monitor common case (e.g. `gen_tcp:send`'s
/// transient `monitor`/`demonitor`) inline with zero heap allocation and zero hashing,
/// spilling to a `FastIdMap` only when 2+ concurrent monitors exist on the same port.
#[derive(Default)]
struct PortMonitors {
    single: Option<(u64, Eterm)>,
    overflow: Option<Box<crate::pad::FastIdMap<u64, Eterm>>>,
}

impl PortMonitors {
    #[cfg(not(target_arch = "wasm32"))]
    fn is_empty(&self) -> bool {
        self.single.is_none() && self.overflow.as_ref().is_none_or(|map| map.is_empty())
    }

    #[inline]
    fn insert(&mut self, reference: u64, pid: Eterm) {
        if let Some(map) = &mut self.overflow {
            map.insert(reference, pid);
            return;
        }
        match self.single {
            None => self.single = Some((reference, pid)),
            Some((r, _)) if r == reference => self.single = Some((reference, pid)),
            Some((prev_ref, prev_pid)) => {
                self.single = None;
                let mut map = crate::pad::FastIdMap::default();
                map.insert(prev_ref, prev_pid);
                map.insert(reference, pid);
                self.overflow = Some(Box::new(map));
            }
        }
    }

    #[inline]
    fn remove(&mut self, reference: u64) -> bool {
        if let Some(map) = &mut self.overflow {
            return map.remove(&reference).is_some();
        }
        if self.single.is_some_and(|(r, _)| r == reference) {
            self.single = None;
            return true;
        }
        false
    }

    fn for_each(self, mut f: impl FnMut(u64, Eterm)) {
        if let Some((id, pid)) = self.single {
            f(id, pid);
        }
        if let Some(map) = self.overflow {
            for (id, pid) in *map {
                f(id, pid);
            }
        }
    }
}

/// Keep the usual owner-only port compact. Preserve insertion order for
/// port_info and close, even after an unlink in the middle of a large set.
#[derive(Debug)]
enum PortLinks {
    Small(Vec<Eterm>),
    Large(Box<OrderedLinks>),
}

#[derive(Debug, Default)]
struct OrderedLinks {
    next: u64,
    order: crate::peer_index::Records<(Eterm, u64)>,
    positions: crate::peer_index::Index,
}

impl OrderedLinks {
    fn insert(&mut self, pid: Eterm) {
        if self.positions.get(&(pid.0, 0)).is_none() {
            let slot = self.order.insert((0, self.next), (pid, self.next));
            self.positions.insert((pid.0, 0), slot);
            self.next += 1;
        }
    }

    fn peers(&self) -> Vec<Eterm> {
        self.order.index.values().map(|&i| self.order.at(i).0).collect()
    }
}

impl Default for PortLinks {
    fn default() -> Self { Self::Small(Vec::new()) }
}

impl PortLinks {
    fn insert(&mut self, pid: Eterm) {
        match self {
            Self::Small(v) if v.contains(&pid) => {}
            Self::Small(v) if v.len() < 8 => v.push(pid),
            Self::Small(v) => {
                let mut links = Box::<OrderedLinks>::default();
                for peer in v.drain(..).chain([pid]) {
                    links.insert(peer);
                }
                *self = Self::Large(links);
            }
            Self::Large(links) => links.insert(pid),
        }
    }

    fn remove(&mut self, pid: Eterm) -> bool {
        match self {
            Self::Small(v) => {
                let Some(i) = v.iter().position(|p| *p == pid) else { return false };
                v.remove(i);
            }
            Self::Large(links) => {
                let Some(i) = links.positions.remove(&(pid.0, 0)) else { return false };
                let id = links.order.at(i).1;
                links.order.remove(&(0, id));
                if links.positions.len() <= 4 {
                    *self = Self::Small(links.peers());
                }
            }
        }
        true
    }

    fn as_list(&self, p: &mut Process) -> Eterm {
        match self {
            Self::Small(v) => heap::make_list(p, v),
            Self::Large(links) => heap::make_list(p, &links.peers()),
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn is_empty(&self) -> bool { matches!(self, Self::Small(v) if v.is_empty()) }

    fn storage_bytes(&self) -> usize {
        match self {
            Self::Small(v) => v.capacity() * size_of::<Eterm>(),
            Self::Large(links) => size_of::<OrderedLinks>()
                + links.positions.len() * size_of::<(crate::peer_index::Key, usize)>()
                + links.order.storage_bytes(),
        }
    }
}

struct PortState {
    owner: Eterm,
    links: PortLinks,
    monitors: PortMonitors,
    data: Option<OwnedTerm>,
    #[cfg(not(target_arch = "wasm32"))]
    stdin: Option<PipeWriter>,
    #[cfg(not(target_arch = "wasm32"))]
    stdout: Option<PipeReader>,
    #[cfg(not(target_arch = "wasm32"))]
    child: Option<Child>,
    #[cfg(not(target_arch = "wasm32"))]
    out: VecDeque<u8>,
    #[cfg(not(target_arch = "wasm32"))]
    inbuf: Vec<u8>,
    #[cfg(not(target_arch = "wasm32"))]
    got_eof: bool,
    closed: bool,
    #[cfg(not(target_arch = "wasm32"))]
    close_after_flush: bool,
    /// `{fd, In, Out}` port: OS file descriptor written by `port_command` (blocking
    /// `write_all` on the caller's scheduler, like `erlang:display_string/2`), if `out`.
    fd_out: Option<i32>,
    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
    serial: Option<serial::Device>,
    ram_file: Option<Box<ram_file::RamFile>>,
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    host: bool,
    /// A reactor host port's queue: see [`HostQueue`].
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    host_queue: HostQueue,
    /// The port is the name resolver program of the executable's own release tree.
    #[cfg(not(target_os = "wasi"))]
    resolver: Option<inet_gethost::Resolver>,
}

impl PortState {
    fn new(owner: Eterm) -> Self {
        Self {
            owner,
            links: PortLinks::Small(vec![owner]),
            monitors: PortMonitors::default(),
            data: None,
            #[cfg(not(target_arch = "wasm32"))]
            stdin: None,
            #[cfg(not(target_arch = "wasm32"))]
            stdout: None,
            #[cfg(not(target_arch = "wasm32"))]
            child: None,
            #[cfg(not(target_arch = "wasm32"))]
            out: VecDeque::new(),
            #[cfg(not(target_arch = "wasm32"))]
            inbuf: Vec::new(),
            #[cfg(not(target_arch = "wasm32"))]
            got_eof: false,
            closed: false,
            #[cfg(not(target_arch = "wasm32"))]
            close_after_flush: false,
            fd_out: None,
            #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
            serial: None,
            ram_file: None,
            #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
            host: false,
            #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
            host_queue: HostQueue::default(),
            #[cfg(not(target_os = "wasi"))]
            resolver: None,
        }
    }
}

pub struct Port {
    pub id: u64,
    name: String,
    bytes_in: AtomicU64,
    bytes_out: AtomicU64,
    /// Cached immediate `erlang:port_get_data/1` value (e.g. `inet_tcp` atom), or `0` when
    /// unset / non-immediate / closed (falls back to `st`). Updated only while holding `st`.
    data_immed: AtomicU64,
    opts: PortOpts,
    #[cfg(not(target_os = "wasi"))]
    inet: Option<Arc<Driver>>,
    st: Mutex<PortState>,
    /// Serialises whole `port_command` writes of an `{fd, In, Out}` port.
    fd_write: Mutex<()>,
}

const PORT_SHARDS: usize = 32;
const PORT_SHARD_SHIFT: u32 = PORT_SHARDS.trailing_zeros();
const _: () = assert!(PORT_SHARDS.is_power_of_two());
/// Direct-indexed fast-path capacity for low monotonic port IDs (`id < 4096`),
/// covering 100% of active sockets in typical nodes without hashing or RwLock
/// traffic on `erlang:port_get_data/1`.
const PORT_DIRECT_CAP: usize = 4096;
const SHARD_DIRECT_CAP: usize = PORT_DIRECT_CAP / PORT_SHARDS;
const _: () = assert!(PORT_DIRECT_CAP.is_multiple_of(PORT_SHARDS));

type PortMap = crate::pad::FastIdMap<u64, Arc<Port>, { PORT_SHARDS.trailing_zeros() }>;

struct PortSlot {
    port: Arc<Port>,
    #[cfg(not(target_os = "wasi"))]
    inet: Option<Arc<Driver>>,
}

/// Per-shard port table: O(1) direct slice index for `id < PORT_DIRECT_CAP`
/// (`slot = id >> PORT_SHARD_SHIFT`), falling back to `FastIdMap` for higher IDs.
struct PortShardMap {
    direct: Vec<Option<PortSlot>>,
    overflow: PortMap,
    len: usize,
}

impl PortShardMap {
    fn new() -> Self {
        Self {
            direct: Vec::new(),
            overflow: PortMap::default(),
            len: 0,
        }
    }

    #[inline]
    fn direct_slot(id: u64) -> Option<usize> {
        let slot = (id as usize) >> PORT_SHARD_SHIFT;
        (slot < SHARD_DIRECT_CAP && id < PORT_DIRECT_CAP as u64).then_some(slot)
    }

    #[inline]
    fn get(&self, id: &u64) -> Option<&Arc<Port>> {
        if let Some(slot) = Self::direct_slot(*id) {
            self.direct.get(slot).and_then(|o| o.as_ref().map(|s| &s.port))
        } else {
            self.overflow.get(id)
        }
    }

    #[cfg(not(target_os = "wasi"))]
    #[inline]
    fn get_inet(&self, id: u64) -> Option<Arc<Driver>> {
        if let Some(slot) = Self::direct_slot(id) {
            self.direct
                .get(slot)
                .and_then(|o| o.as_ref())
                .and_then(|s| s.inet.clone())
        } else {
            self.overflow.get(&id).and_then(|port| port.inet.clone())
        }
    }

    fn insert(&mut self, id: u64, port: Arc<Port>) {
        if let Some(slot) = Self::direct_slot(id) {
            if slot >= self.direct.len() {
                self.direct.resize_with(slot + 1, || None);
            }
            #[cfg(not(target_os = "wasi"))]
            let inet = port.inet.clone();
            let entry = PortSlot {
                port,
                #[cfg(not(target_os = "wasi"))]
                inet,
            };
            if self.direct[slot].replace(entry).is_none() {
                self.len += 1;
            }
        } else if self.overflow.insert(id, port).is_none() {
            self.len += 1;
        }
    }

    fn remove(&mut self, id: &u64) -> Option<Arc<Port>> {
        let removed = if let Some(slot) = Self::direct_slot(*id) {
            self.direct.get_mut(slot).and_then(Option::take).map(|s| s.port)
        } else {
            self.overflow.remove(id)
        };
        if removed.is_some() {
            self.len -= 1;
        }
        removed
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    fn keys(&self) -> impl Iterator<Item = u64> + '_ {
        self.direct
            .iter()
            .filter_map(|o| o.as_ref().map(|s| s.port.id))
            .chain(self.overflow.keys().copied())
    }

    #[cfg(any(test, not(target_arch = "wasm32")))]
    fn values(&self) -> impl Iterator<Item = &Arc<Port>> + '_ {
        self.direct
            .iter()
            .filter_map(|o| o.as_ref().map(|s| &s.port))
            .chain(self.overflow.values())
    }
}

#[repr(align(64))]
struct PortShard(RwLock<PortShardMap>);

impl PortShard {
    fn new() -> Self {
        Self(RwLock::new(PortShardMap::new()))
    }
}

struct PortTable {
    ports: [PortShard; PORT_SHARDS],
    /// Lock-free cache of immediate `erlang:port_get_data/1` values for `id < PORT_DIRECT_CAP`.
    /// Port IDs are strictly monotonic (`next: AtomicU64`, never reused), so each slot maps 1:1
    /// to a single port lifetime; `0` means unset, non-immediate, or closed (falls back to shard).
    direct_data_immed: Box<[AtomicU64]>,
    next: AtomicU64,
    #[cfg(not(target_arch = "wasm32"))]
    wake_w: OnceLock<PipeWriter>,
    /// Children of closed ports still to be reaped.
    #[cfg(not(target_arch = "wasm32"))]
    zombies: Mutex<Vec<Child>>,
}

impl PortTable {
    #[inline]
    fn shard(&self, id: u64) -> &RwLock<PortShardMap> {
        &self.ports[(id as usize) & (PORT_SHARDS - 1)].0
    }

    #[inline]
    fn load_data_immed(&self, id: u64) -> u64 {
        if id < PORT_DIRECT_CAP as u64 {
            self.direct_data_immed[id as usize].load(Ordering::Acquire)
        } else {
            0
        }
    }

    #[inline]
    fn store_data_immed(&self, id: u64, raw: u64) {
        if id < PORT_DIRECT_CAP as u64 {
            self.direct_data_immed[id as usize].store(raw, Ordering::Release);
        }
    }

    fn insert(&self, id: u64, port: Arc<Port>) {
        self.shard(id)
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert(id, port);
    }

    fn remove(&self, id: u64) {
        self.store_data_immed(id, 0);
        let removed = self
            .shard(id)
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&id);
        #[cfg(not(target_os = "wasi"))]
        if let Some(port) = removed {
            if let Some(inet) = &port.inet {
                inet.mark_port_removed();
            }
        }
    }
}

/// Ignores `SIGPIPE` process-wide (once). A `beamc` binary has no Rust `lang_start` doing
/// it, and a write to a port whose program exited must fail with `EPIPE`, not kill the node.
pub use crate::sys::fd::ignore_sigpipe;

#[inline]
fn table() -> &'static PortTable {
    static T: OnceLock<PortTable> = OnceLock::new();
    T.get_or_init(|| {
        ignore_sigpipe();
        PortTable {
            ports: std::array::from_fn(|_| PortShard::new()),
            direct_data_immed: (0..PORT_DIRECT_CAP)
                .map(|_| AtomicU64::new(0))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            next: AtomicU64::new(1),
            #[cfg(not(target_arch = "wasm32"))]
            wake_w: OnceLock::new(),
            #[cfg(not(target_arch = "wasm32"))]
            zombies: Mutex::new(Vec::new()),
        }
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn wake_io() {
    let w = table().wake_w.get_or_init(|| {
        let (r, w) = std::io::pipe().expect("port wake pipe");
        sys::set_nonblocking(r.as_raw_fd());
        sys::set_nonblocking(w.as_raw_fd());
        crate::sys::thread::Builder::new()
            .name("beamrt-port-io".into())
            .spawn(move || io_loop(r))
            .expect("port I/O thread");
        w
    });
    unsafe { sys::write(w.as_raw_fd(), [1u8].as_ptr().cast(), 1) };
}

pub(crate) fn is_open(port: Eterm) -> bool {
    if !port.is_local_port() {
        return false;
    }
    let id = port.port_id();
    table()
        .shard(id)
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .is_some()
}

#[inline]
fn with_port<R>(port: Eterm, f: impl FnOnce(&Port) -> R) -> Option<R> {
    if !port.is_local_port() {
        return None;
    }
    let id = port.port_id();
    let shard = table().shard(id).read().unwrap_or_else(|e| e.into_inner());
    shard.get(&id).map(|pt| f(pt))
}

fn get(port: Eterm) -> Option<Arc<Port>> {
    if !port.is_local_port() {
        return None;
    }
    let id = port.port_id();
    table()
        .shard(id)
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .get(&id)
        .cloned()
}

/// Looks up the `inet` [`Driver`] for `port` directly under the shard read lock without
/// cloning/dropping the outer `Arc<Port>` (which shares a cache line with `bytes_in`/`bytes_out`).
/// Releases the shard read lock before returning so callers never hold a shard lock across I/O
/// or `Driver` internal mutexes.
#[cfg(not(target_os = "wasi"))]
#[inline]
pub(crate) fn inet_driver(port: Eterm) -> Option<Arc<Driver>> {
    if !port.is_local_port() {
        return None;
    }
    let id = port.port_id();
    table()
        .shard(id)
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .get_inet(id)
}

/// Invokes `f` with the `inet` [`Driver`] for `port`, consulting `p.inet_cache` first to
/// bypass `PortShard` RwLock acquisition and `Arc<Driver>` refcount traffic on steady-state
/// socket operations. Invalidated lock-free on `PortTable::remove()`.
#[cfg(not(target_os = "wasi"))]
#[inline]
pub(crate) fn with_inet_driver_cached<R>(
    p: &mut Process,
    port: Eterm,
    f: impl FnOnce(&mut Process, &Arc<Driver>) -> R,
) -> Option<R> {
    if !port.is_local_port() {
        return None;
    }
    let id = port.port_id();
    if p.inet_cache[0].0 == id {
        if let Some(driver) = p.inet_cache[0].1.take() {
            if !driver.is_port_removed() {
                let res = f(p, &driver);
                if !driver.is_port_removed() && p.inet_cache[0].1.is_none() {
                    p.inet_cache[0] = (id, Some(driver));
                }
                return Some(res);
            }
            p.inet_cache[0].0 = 0;
        }
    } else if p.inet_cache[1].0 == id {
        if let Some(driver) = p.inet_cache[1].1.take() {
            p.inet_cache[1].0 = 0;
            if !driver.is_port_removed() {
                let res = f(p, &driver);
                if !driver.is_port_removed() {
                    let prev0 = std::mem::replace(&mut p.inet_cache[0], (id, Some(driver)));
                    if prev0.1.is_some() {
                        p.inet_cache[1] = prev0;
                    }
                }
                return Some(res);
            }
        }
    }
    let driver = inet_driver(port)?;
    let res = f(p, &driver);
    if !driver.is_port_removed() {
        let prev0 = std::mem::replace(&mut p.inet_cache[0], (id, Some(driver)));
        if prev0.1.is_some() {
            p.inet_cache[1] = prev0;
        }
    }
    Some(res)
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn close_distribution(port: Eterm) {
    let Some(pt) = get(port) else { return };
    // A socket its peer closed, or that failed to read, ends as ERTS ends it (`driver_exit`
    // once inet_drv has sent `tcp_closed`): `normal` after a close, the POSIX error after a
    // read error; the owner gets no exit signal, other linked processes that trap exits get
    // `{'EXIT', Port, Reason}` (OTP 29.1.2). Any other end is `noconnection`.
    if let Some(inet) = pt.inet.as_ref().filter(|inet| inet.exiting()) {
        driver_exit(port, inet.serial(), inet.exit_reason());
        return;
    }
    close(&pt, crate::atom!("noconnection"));
}

pub fn open_count() -> usize {
    table()
        .ports
        .iter()
        .map(|s| s.0.read().unwrap_or_else(|e| e.into_inner()).len())
        .sum()
}

pub fn ports(p: &mut Process, _: &[Eterm]) -> crate::bif::BifResult {
    let mut ports = Vec::new();
    for s in &table().ports {
        let guard = s.0.read().unwrap_or_else(|e| e.into_inner());
        ports.extend(guard.keys().map(Eterm::from_port));
    }
    Ok(heap::make_list(p, &ports))
}

pub fn get_data(p: &mut Process, args: &[Eterm]) -> crate::bif::BifResult {
    let target = port_id(args[0]);
    if !target.is_local_port() {
        return Err(Exc::badarg());
    }
    let id = target.port_id();
    let is_direct = id < PORT_DIRECT_CAP as u64;
    if is_direct {
        let cached = table().load_data_immed(id);
        if cached != 0 {
            return Ok(Eterm(cached));
        }
    }
    let port = {
        let shard = table().shard(id).read().unwrap_or_else(|e| e.into_inner());
        let Some(port) = shard.get(&id) else {
            return Err(Exc::badarg());
        };
        if !is_direct {
            let cached = port.data_immed.load(Ordering::Acquire);
            if cached != 0 {
                return Ok(Eterm(cached));
            }
        }
        port.clone()
    };
    let state = port.st.lock().unwrap_or_else(|e| e.into_inner());
    if state.closed {
        return Err(Exc::badarg());
    }
    Ok(state
        .data
        .as_ref()
        .map_or(Eterm::UNDEFINED, |data| heap::copy_term(data.term, p)))
}

pub fn set_data(_: &mut Process, args: &[Eterm]) -> crate::bif::BifResult {
    let port = get(port_id(args[0])).ok_or_else(Exc::badarg)?;
    let data = OwnedTerm::copy_of(args[1]);
    let immed_raw = if data.term.is_immed() && !data.term.is_non_value() {
        data.term.0
    } else {
        0
    };
    let mut state = port.st.lock().unwrap_or_else(|e| e.into_inner());
    if state.closed {
        return Err(Exc::badarg());
    }
    state.data = Some(data);
    // Single-atomic SSOT per port ID: low IDs publish exclusively to
    // `direct_data_immed[id]`; high IDs publish exclusively to `port.data_immed`.
    if port.id < PORT_DIRECT_CAP as u64 {
        table().store_data_immed(port.id, immed_raw);
    } else {
        port.data_immed.store(immed_raw, Ordering::Release);
    }
    Ok(Eterm::TRUE)
}

// ------------------------------------------------------------------------------------------
// open_port
// ------------------------------------------------------------------------------------------

fn port_id(port: Eterm) -> Eterm {
    if port.is_atom() {
        scheduler::whereis(port).unwrap_or(Eterm::UNDEFINED)
    } else {
        port
    }
}

fn text(t: Eterm) -> Result<String, Exc> {
    crate::bif::text_of(t).ok_or_else(Exc::badarg)
}

/// `erlang:open_port/2`.
pub fn open_port(p: &mut Process, name: Eterm, opts: Eterm) -> Result<Eterm, Exc> {
    open_port_checked(p, name, opts).map_err(|error| {
        if error.reason == crate::atom!("badopt") {
            Exc::badarg()
        } else {
            error
        }
    })
}

fn open_port_checked(p: &mut Process, name: Eterm, opts: Eterm) -> Result<Eterm, Exc> {
    if !name.is_tuple() || !matches!(name.tuple_elems().len(), 2 | 3) {
        return Err(Exc::badarg());
    }
    let badopt = || Exc::error(crate::atom!("badopt"));
    if opts.proper_list_len().is_none() {
        return Err(badopt());
    }
    let kind = name.tuple_elems()[0];
    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
    if kind == crate::atom!("serial") {
        return serial::open(p, name.tuple_elems(), opts);
    }
    let mut o = PortOpts::default();
    let (mut want_in, mut want_out) = (false, false);
    #[cfg(not(target_arch = "wasm32"))]
    let mut spawn = SpawnOpts::default();
    let a = crate::atom::atom;
    for opt in opts.list_iter() {
        if opt.is_atom() {
            match crate::atom::name(opt.atom_id()).unwrap_or("") {
                "binary" => o.binary = true,
                "exit_status" => o.exit_status = true,
                "in" => want_in = true,
                "out" => want_out = true,
                "use_stdio" | "stream" | "hide" | "overlapped_io" => {}
                "eof" => o.eof = true,
                "stderr_to_stdout" => {
                    #[cfg(not(target_arch = "wasm32"))]
                    {
                        spawn.stderr_to_stdout = true;
                    }
                    #[cfg(target_arch = "wasm32")]
                    return Err(unsupported());
                }
                _ => return Err(badopt()),
            }
            continue;
        }
        if !opt.is_tuple() || opt.tuple_elems().len() != 2 {
            return Err(badopt());
        }
        let (k, v) = (opt.tuple_elems()[0], opt.tuple_elems()[1]);
        if k == a("packet") {
            o.packet = match v.as_small() {
                Some(n @ (1 | 2 | 4)) => n as u8,
                _ => return Err(badopt()),
            };
        } else if k == a("line") {
            o.line = Some(
                crate::bif::as_usize(v)
                    .ok()
                    .filter(|n| *n > 0)
                    .ok_or_else(badopt)?,
            );
        } else if k == a("args") || k == a("arg0") || k == a("cd") || k == a("env") {
            #[cfg(not(target_arch = "wasm32"))]
            spawn.parse(k, v)?;
            // No program runs here, but the reactor serves `inet_gethost` (below).
            #[cfg(target_arch = "wasm32")]
            if kind != a("spawn_executable") {
                return Err(unsupported());
            }
        } else if k == a("parallelism") {
            if !v.is_boolean() {
                return Err(badopt());
            }
            o.parallelism = v == Eterm::TRUE;
        } else if k == a("busy_limits_port") || k == a("busy_limits_msgq") {
        } else {
            return Err(badopt());
        }
    }
    if kind == a("fd") {
        if name.tuple_elems().len() != 3 {
            return Err(Exc::badarg());
        }
        // Neither `in` nor `out` given means both, as in ERTS.
        if !want_in && !want_out {
            (want_in, want_out) = (true, true);
        }
        let fd = |t: Eterm| {
            t.as_small()
                .filter(|n| (0..=i32::MAX as i64).contains(n))
                .map(|n| n as i32)
                .ok_or_else(Exc::badarg)
        };
        let (fd_in, fd_out) = (fd(name.tuple_elems()[1])?, fd(name.tuple_elems()[2])?);
        let name = format!("{fd_in}/{fd_out}");
        let (fd_in, fd_out) = (want_in.then_some(fd_in), want_out.then_some(fd_out));
        #[cfg(target_arch = "wasm32")]
        if !matches!(fd_in, None | Some(crate::sys::fd::STDIN_FILENO))
            || !matches!(
                fd_out,
                None | Some(crate::sys::fd::STDOUT_FILENO | crate::sys::fd::STDERR_FILENO)
            )
        {
            return Err(unsupported());
        }
        return Ok(open_fd_port(p, o, name, fd_in, fd_out));
    }
    if name.tuple_elems().len() != 2 {
        return Err(Exc::badarg());
    }
    let target = text(name.tuple_elems()[1])?;
    let spawn_driver = kind == a("spawn_driver");
    if (kind == a("spawn") || spawn_driver) && target.split(' ').next() == Some(ram_file::NAME) {
        if o.exit_status {
            return Err(badopt());
        }
        return Ok(open_ram_file(p, o, target));
    }
    #[cfg(target_arch = "wasm32")]
    {
        #[cfg(not(target_os = "wasi"))]
        if kind == a("host") {
            if o.exit_status || o.eof || o.line.is_some() || o.packet != 0 {
                return Err(badopt());
            }
            return open_host(p, o, target);
        }
        #[cfg(not(target_os = "wasi"))]
        if spawn_driver {
            return open_inet(p, &target);
        }
        #[cfg(not(target_os = "wasi"))]
        if kind == a("spawn_executable") && is_inet_gethost(&target) {
            return Ok(open_inet_gethost(p, o, target, |_| inet_gethost::Resolver));
        }
        // No driver is linked in here (ram_file is answered above), and OTP raises
        // `badarg` for a driver it does not have (`erts_open_driver`, `erts/emulator/beam/io.c`):
        // `prim_inet:open/6` turns that into `{error, eprotonosupport}`.
        #[cfg(target_os = "wasi")]
        if spawn_driver {
            return Err(Exc::badarg());
        }
        if kind == a("spawn") || kind == a("spawn_executable") || kind == a("host") {
            return Err(unsupported());
        }
        Err(Exc::badarg())
    }
    #[cfg(not(target_arch = "wasm32"))]
    open_native_port(p, kind, target, o, spawn)
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Default)]
struct SpawnOpts {
    args: Vec<String>,
    arg0: Option<String>,
    cd: Option<String>,
    env: Vec<(String, Option<String>)>,
    stderr_to_stdout: bool,
}

#[cfg(not(target_arch = "wasm32"))]
impl SpawnOpts {
    fn parse(&mut self, key: Eterm, value: Eterm) -> Result<(), Exc> {
        let badopt = || Exc::error(crate::atom!("badopt"));
        let a = crate::atom::atom;
        if key == a("args") {
            if value.proper_list_len().is_none() {
                return Err(badopt());
            }
            for item in value.list_iter() {
                self.args.push(text(item).map_err(|_| badopt())?);
            }
        } else if key == a("arg0") {
            self.arg0 = Some(text(value).map_err(|_| badopt())?);
        } else if key == a("cd") {
            self.cd = Some(text(value).map_err(|_| badopt())?);
        } else {
            if value.proper_list_len().is_none() {
                return Err(badopt());
            }
            for item in value.list_iter() {
                if !item.is_tuple() || item.tuple_elems().len() != 2 {
                    return Err(badopt());
                }
                let name = text(item.tuple_elems()[0]).map_err(|_| badopt())?;
                let val = item.tuple_elems()[1];
                self.env.push((
                    name,
                    if val == Eterm::FALSE {
                        None
                    } else {
                        Some(text(val).map_err(|_| badopt())?)
                    },
                ));
            }
        }
        Ok(())
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn open_native_port(
    p: &mut Process,
    kind: Eterm,
    target: String,
    o: PortOpts,
    spawn: SpawnOpts,
) -> Result<Eterm, Exc> {
    let a = crate::atom::atom;
    let SpawnOpts {
        args,
        arg0,
        cd,
        env,
        stderr_to_stdout,
    } = spawn;
    if kind == a("spawn_driver") {
        return open_inet(p, &target);
    }
    // A release on disk has helper programs beside the emulator. The executable's own
    // release tree has none: the one the kernel application cannot do without, its name
    // resolver, is served by the runtime itself.
    if kind == a("spawn_executable") && is_inet_gethost(&target) {
        return Ok(open_inet_gethost(p, o, target, |tag| threaded_resolver(tag, &args)));
    }
    let mut cmd = if kind == a("spawn_executable") {
        // Like OTP, report a missing / non-executable program from `open_port` itself.
        match std::fs::metadata(&target) {
            Err(error) => return Err(Exc::error(crate::os_error::atom(&error))),
            Ok(m) => {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    if m.is_dir() || m.permissions().mode() & 0o111 == 0 {
                        return Err(Exc::error(a("eacces")));
                    }
                }
            }
        }
        let mut c = Command::new(&target);
        c.args(&args);
        #[cfg(unix)]
        if let Some(a0) = arg0 {
            use std::os::unix::process::CommandExt;
            c.arg0(a0);
        }
        c
    } else if kind == a("spawn") {
        let mut c = Command::new("/bin/sh");
        c.arg("-c").arg(&target);
        c
    } else {
        return Err(Exc::badarg());
    };
    if let Some(d) = cd {
        cmd.current_dir(d);
    }
    for (k, v) in env {
        match v {
            Some(v) => cmd.env(k, v),
            None => cmd.env_remove(k),
        };
    }
    let os_error = |error| Exc::error(crate::os_error::atom(&error));
    let (in_r, in_w) = std::io::pipe().map_err(os_error)?;
    let (out_r, out_w) = std::io::pipe().map_err(os_error)?;
    cmd.stdin(Stdio::from(in_r));
    if stderr_to_stdout {
        cmd.stderr(Stdio::from(out_w.try_clone().map_err(os_error)?));
    }
    cmd.stdout(Stdio::from(out_w));
    let child = spawn_child(cmd).map_err(os_error)?;
    sys::set_nonblocking(in_w.as_raw_fd());
    sys::set_nonblocking(out_r.as_raw_fd());
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let port = Arc::new(Port {
        id,
        name: target,
        bytes_in: AtomicU64::new(0),
        bytes_out: AtomicU64::new(0),
        data_immed: AtomicU64::new(0),
        opts: o,
        inet: None,
        st: Mutex::new(PortState {
            stdin: Some(in_w),
            stdout: Some(out_r),
            child: Some(child),
            ..PortState::new(p.pid())
        }),
        fd_write: Mutex::new(()),
    });
    t.insert(id, port);
    let pt = Eterm::from_port(id);
    p.add_link(pt, None);
    p.ports.push(id);
    wake_io();
    Ok(pt)
}

/// `open_port({fd, In, Out}, Opts)` (ERTS's fd driver): output goes straight to `Out`
/// from `port_command`; with `in`, a dedicated reader thread blocks in read(2) on `In` (no
/// scheduler and no other port waits on it) and delivers `{Port, {data, ...}}` framed like
/// the spawn driver (`binary`, `{line, L}`, `{packet, N}`), then at end of input
/// `{Port, eof}` (with `eof`) or closes the port with reason `normal`, which sends the
/// owner `{'EXIT', Port, normal}`. The descriptors are never closed or made non-blocking:
/// they are the OS process's own (normally stdin/stdout).
fn open_fd_port(
    p: &mut Process,
    o: PortOpts,
    name: String,
    fd_in: Option<i32>,
    fd_out: Option<i32>,
) -> Eterm {
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let port = Arc::new(Port {
        id,
        name,
        bytes_in: AtomicU64::new(0),
        bytes_out: AtomicU64::new(0),
        data_immed: AtomicU64::new(0),
        opts: o,
        #[cfg(not(target_os = "wasi"))]
        inet: None,
        st: Mutex::new(PortState {
            fd_out,
            ..PortState::new(p.pid())
        }),
        fd_write: Mutex::new(()),
    });
    t.insert(id, Arc::clone(&port));
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(fd) = fd_in {
        FD_READERS.fetch_add(1, Ordering::SeqCst);
        let spawned = crate::sys::thread::Builder::new()
            .name(format!("beamrt-fd{fd}-reader"))
            .stack_size(256 << 10)
            .spawn(move || {
                fd_reader(&port, fd);
                FD_READERS.fetch_sub(1, Ordering::SeqCst);
            });
        if spawned.is_err() {
            FD_READERS.fetch_sub(1, Ordering::SeqCst);
        }
    }
    let pt = Eterm::from_port(id);
    p.add_link(pt, None);
    p.ports.push(id);
    #[cfg(target_arch = "wasm32")]
    if fd_in.is_some() {
        if port.opts.eof {
            scheduler::send_external(p.pid(), |f| heap::make_tuple(f, &[pt, crate::atom!("eof")]));
        } else if fd_out.is_none() {
            close(&port, Eterm::NORMAL);
        }
    }
    pt
}

fn open_ram_file(p: &mut Process, opts: PortOpts, name: String) -> Eterm {
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let port = Arc::new(Port {
        id,
        name,
        bytes_in: AtomicU64::new(0),
        bytes_out: AtomicU64::new(0),
        data_immed: AtomicU64::new(0),
        opts,
        #[cfg(not(target_os = "wasi"))]
        inet: None,
        st: Mutex::new(PortState {
            ram_file: Some(Box::default()),
            ..PortState::new(p.pid())
        }),
        fd_write: Mutex::new(()),
    });
    t.insert(id, port);
    let tag = Eterm::from_port(id);
    p.add_link(tag, None);
    p.ports.push(id);
    tag
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
static HOST_PORTS: AtomicU64 = AtomicU64::new(0);

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
#[link(wasm_import_module = "beamrt_host")]
extern "C" {
    #[link_name = "port_command"]
    fn host_port_command(port: u64, bytes: *const u8, len: usize) -> i32;
    #[link_name = "port_open"]
    fn host_port_open(port: u64, name: *const u8, len: usize) -> i32;
    #[link_name = "port_closed"]
    fn host_port_closed(port: u64);
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
fn host_reason(reason: beamc_wasm_abi::HostReason) -> Eterm {
    crate::atom::atom(reason.name())
}

/// The host admits the port before it exists. A refused port takes an ID that is
/// never reused but leaves no table entry, link or count behind.
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
fn open_host(p: &mut Process, mut opts: PortOpts, name: String) -> Result<Eterm, Exc> {
    opts.binary = true;
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let tag = Eterm::from_port(id);
    // The name stays borrowed through the synchronous host call.
    let status = unsafe { host_port_open(tag.0, name.as_ptr(), name.len()) };
    if status != beamc_wasm_abi::HOST_OK {
        let reason = beamc_wasm_abi::HostReason::from_code(status);
        return Err(Exc::error(host_reason(reason)));
    }
    let port = Arc::new(Port {
        id,
        name,
        bytes_in: AtomicU64::new(0),
        bytes_out: AtomicU64::new(0),
        data_immed: AtomicU64::new(0),
        opts,
        inet: None,
        st: Mutex::new(PortState {
            host: true,
            ..PortState::new(p.pid())
        }),
        fd_write: Mutex::new(()),
    });
    t.insert(id, port);
    HOST_PORTS.fetch_add(1, Ordering::Relaxed);
    p.add_link(tag, None);
    p.ports.push(id);
    Ok(tag)
}

/// Commands a busy reactor host did not take, queued as OTP queues the output of a busy port.
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
mod host_queue {
    use super::*;
    use std::collections::VecDeque;
    use std::sync::atomic::AtomicU8;

    /// The ops of a host port that answered `HOST_BUSY`, in order. OTP puts the output of a
    /// busy port in the port's busy queue and suspends the sender (`io.c` `erts_port_output`,
    /// `ERTS_PT_FLG_WAIT_BUSY`).
    ///
    /// - A command waits here while the queue is not empty, so none passes another. A command
    ///   for an empty queue asks the host, and is queued if the host answers `HOST_BUSY`.
    /// - Any other signal a process sends the port while the queue holds an op of its own
    ///   (`close`, `connect`, `exit/2`, its exit as the owner or a linked process) is queued
    ///   behind it, as OTP moves a signal whose caller has tasks in the busy queue behind them
    ///   (`erl_port_task.c` `check_sig_dep_move_to_busy_queue`; every process-to-port signal
    ///   carries `ERTS_PT_FLG_SIG_DEP`). Signals of other processes run at once: a close drops
    ///   the queue, as OTP aborts the tasks of a port that ends.
    /// - The queue is sent at the start of a step ([`host_ports_new_step`]). An op stays queued
    ///   if its sender ends: a scheduled command is the port's.
    #[derive(Default)]
    pub(in super) struct HostQueue {
        ops: VecDeque<HostOp>,
    }

    struct HostOp {
        kind: HostOpKind,
        /// The process that sent it (`UNDEFINED` without one), woken when it is done.
        sender: Eterm,
        slot: HostSlot,
    }

    pub(in super) enum HostOpKind {
        /// `connected` is the process named by `Port ! {Pid, {command, Data}}`, checked when the
        /// command is sent, as OTP checks a `!` command when it runs (`call_driver_output`).
        Command { bytes: Vec<u8>, connected: Option<Eterm> },
        Close { connected: Eterm },
        Connect { connected: Eterm, to: Eterm },
        /// `exit(Port, Reason)` from `from`.
        Exit { from: Eterm, reason: OwnedTerm },
        /// `from`, linked to the port or its owner, ended.
        LinkExit { from: Eterm, reason: OwnedTerm },
    }

    /// What became of a queued op, shared between the queue and the process waiting on it.
    pub(crate) type HostSlot = Arc<AtomicU8>;
    const OP_QUEUED: u8 = 0;
    const OP_DONE: u8 = 1;
    /// The port ended before the op ran: `port_command` raises `badarg`, as OTP replies to an
    /// aborted output task (`io.c` `port_sig_output`).
    const OP_DROPPED: u8 = 2;
    /// The host refused the command for good: `port_command` raises `eio`.
    const OP_FAILED: u8 = 3;

    /// Host ports with queued ops, in the order the next step sends them.
    static QUEUED_PORTS: Mutex<VecDeque<u64>> = Mutex::new(VecDeque::new());

    /// Sends a command to the host port, or queues it. `Ok(false)` is a `nosuspend` command the
    /// host did not take. A queued command suspends its sender until it is sent: `port_command`
    /// waits at once (its `EXC_WAIT` trap), a `!` sender at its next reduction check.
    pub(in super) fn send_host(
        port: &Port,
        bytes: Vec<u8>,
        sender: Eterm,
        caller: Option<&mut Process>,
        connected: Option<Eterm>,
        nosuspend: bool,
    ) -> Result<bool, Exc> {
        let mut st = port.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.host_queue.ops.is_empty() {
            // The runtime is single-threaded on Wasm and the import cannot reenter it: nothing
            // changes the port during the call.
            drop(st);
            match command(port, &bytes) {
                beamc_wasm_abi::HOST_OK => return Ok(true),
                beamc_wasm_abi::HOST_BUSY => {}
                _ => return Err(Exc::error(crate::atom!("eio"))),
            }
            if nosuspend {
                return Ok(false);
            }
            st = port.st.lock().unwrap_or_else(|e| e.into_inner());
        } else if nosuspend {
            return Ok(false);
        }
        let slot = push(&mut st.host_queue, port.id, HostOpKind::Command { bytes, connected }, sender);
        drop(st);
        let Some(p) = caller else { return Ok(true) };
        p.host_port_wait = Some(slot.clone());
        if connected.is_some() {
            // `!`: the send has returned. Its sender is suspended at its next reduction check
            // (`scheduler::prepare_slice`), so it adds at most the sends of the straight-line
            // code before that check.
            p.ctx.reds_left = p.ctx.reds_left.min(0);
            return Ok(true);
        }
        Err(wait(p, HostWait(Some(slot))))
    }

    /// One `port_command` import call; the port's byte count includes what the host took.
    fn command(port: &Port, bytes: &[u8]) -> i32 {
        let tag = Eterm::from_port(port.id);
        let status = unsafe { host_port_command(tag.0, bytes.as_ptr(), bytes.len()) };
        if status == beamc_wasm_abi::HOST_OK {
            port.bytes_out
                .fetch_add(bytes.len() as u64, Ordering::Relaxed);
        }
        status
    }

    fn push(queue: &mut HostQueue, id: u64, kind: HostOpKind, sender: Eterm) -> HostSlot {
        if queue.ops.is_empty() {
            QUEUED_PORTS
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push_back(id);
        }
        let slot = HostSlot::default();
        queue.ops.push_back(HostOp { kind, sender, slot: slot.clone() });
        slot
    }

    /// Queues a signal of `sender` behind its own queued ops, if the port holds any; `Err`
    /// gives it back to run now.
    pub(in super) fn behind_own(pt: &Port, sender: Eterm, kind: HostOpKind) -> Result<(), HostOpKind> {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.closed || !st.host_queue.ops.iter().any(|op| op.sender == sender) {
            return Err(kind);
        }
        push(&mut st.host_queue, pt.id, kind, sender);
        Ok(())
    }

    /// The state of a port BIF waiting on a queued op: its own command (`port_command`), or the
    /// last op of the caller that queued before it (`port_close/1`, `port_connect/2`).
    struct HostWait(Option<HostSlot>);

    fn wait(p: &mut Process, state: HostWait) -> Exc {
        let mut trap = crate::bif::set_trap(p, crate::bif::BIF_HOST_PORT_WAIT, state);
        trap.class = crate::bif::EXC_WAIT;
        trap
    }

    /// The outcome of a `port_command` back from waiting on its queued command.
    pub(in super) fn command_waited(p: &mut Process) -> Option<Result<bool, Exc>> {
        let HostWait(slot) = *crate::bif::take_trap::<HostWait>(p, crate::bif::BIF_HOST_PORT_WAIT)?;
        let slot = slot?;
        Some(match slot.load(Ordering::Acquire) {
            OP_DONE => Ok(true),
            OP_DROPPED => Err(Exc::badarg()),
            OP_FAILED => Err(Exc::error(crate::atom!("eio"))),
            _ => Err(wait(p, HostWait(Some(slot)))),
        })
    }

    /// Takes the wait a retried `port_close/1` / `port_connect/2` left: the first thing they
    /// do, before any check that can return, so no return leaves it pending.
    pub(in super) fn take_own_wait(p: &mut Process) {
        let _ = crate::bif::take_trap::<HostWait>(p, crate::bif::BIF_HOST_PORT_WAIT);
    }

    /// `port_close/1` and `port_connect/2` run after the caller's own queued ops: `Some` trap
    /// to wait for the last of them, retried when it is done (`take_own_wait` first).
    pub(in super) fn wait_own_ops(p: &mut Process, pt: &Port) -> Option<Exc> {
        let pid = p.pid();
        let slot = {
            let st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
            st.host_queue.ops.iter().rev().find(|op| op.sender == pid)?.slot.clone()
        };
        p.host_port_wait = Some(slot);
        Some(wait(p, HostWait(None)))
    }

    /// Whether a process waiting on a queued op stays suspended.
    pub(crate) fn host_op_queued(slot: &HostSlot) -> bool {
        slot.load(Ordering::Acquire) == OP_QUEUED
    }

    fn finish(op: HostOp, outcome: u8) {
        op.slot.store(outcome, Ordering::Release);
        if op.sender.is_local_pid() {
            if let Some(proc) = scheduler::lookup(op.sender.pid_id()) {
                scheduler::push_signal(&proc, crate::mailbox::Signal::RequestComplete, false);
            }
        }
    }

    /// The ops a closing port drops: a waiting `port_command` raises `badarg`, a `!` sender
    /// goes on as after a send to a closed port.
    pub(in super) fn drop_queue(queue: HostQueue) {
        for op in queue.ops {
            finish(op, OP_DROPPED);
        }
    }

    /// Whether a host port holds queued ops: the step reports `MORE_WORK`, not `IDLE`, so that
    /// the host runs the next step, which sends them.
    pub(crate) fn host_ports_pending() -> bool {
        let queued = QUEUED_PORTS.lock().unwrap_or_else(|e| e.into_inner());
        queued.iter().any(|&id| {
            get(Eterm::from_port(id)).is_some_and(|pt| {
                let st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
                !st.closed && !st.host_queue.ops.is_empty()
            })
        })
    }

    /// Start of a step, when the host renews its budget: the queued ports send their ops in
    /// order, port after port, until the host answers `HOST_BUSY`. The ports not reached go
    /// first in the next step and the refused one last, so each queued port is reached within
    /// as many steps as ports queue, and the host takes at least the first command of a step.
    pub(crate) fn host_ports_new_step() {
        let mut order = std::mem::take(&mut *QUEUED_PORTS.lock().unwrap_or_else(|e| e.into_inner()));
        while let Some(id) = order.pop_front() {
            let Some(port) = get(Eterm::from_port(id)) else { continue };
            if !flush(&port) {
                order.push_back(id);
                break;
            }
        }
        let mut queued = QUEUED_PORTS.lock().unwrap_or_else(|e| e.into_inner());
        // Ports queued during the flush (none can be: it runs no process) go after.
        order.extend(queued.drain(..));
        *queued = order;
    }

    /// Runs a port's ops in order. `false` when the host answered `HOST_BUSY`: the command stays
    /// at the front.
    fn flush(port: &Arc<Port>) -> bool {
        let tag = Eterm::from_port(port.id);
        let mut st = port.st.lock().unwrap_or_else(|e| e.into_inner());
        while !st.closed {
            let Some(op) = st.host_queue.ops.pop_front() else { return true };
            let owner = st.owner;
            match &op.kind {
                // A `!` naming a process the port is no longer connected to.
                HostOpKind::Command { connected: Some(c), .. }
                | HostOpKind::Close { connected: c }
                | HostOpKind::Connect { connected: c, .. }
                    if *c != owner =>
                {
                    drop(st);
                    super::bad_signal(port);
                    finish(op, OP_DONE);
                    st = port.st.lock().unwrap_or_else(|e| e.into_inner());
                }
                HostOpKind::Command { bytes, .. } => {
                    drop(st);
                    let status = command(port, bytes);
                    st = port.st.lock().unwrap_or_else(|e| e.into_inner());
                    match status {
                        beamc_wasm_abi::HOST_BUSY => {
                            st.host_queue.ops.push_front(op);
                            return false;
                        }
                        beamc_wasm_abi::HOST_OK => finish(op, OP_DONE),
                        _ => finish(op, OP_FAILED),
                    }
                }
                &HostOpKind::Connect { to, .. } => {
                    st.owner = to;
                    drop(st);
                    finish(op, OP_DONE);
                    scheduler::send_external(owner, |f| heap::make_tuple(f, &[tag, crate::atom!("connected")]));
                    st = port.st.lock().unwrap_or_else(|e| e.into_inner());
                }
                HostOpKind::Close { .. } | HostOpKind::Exit { .. } | HostOpKind::LinkExit { .. } => {
                    drop(st);
                    match &op.kind {
                        HostOpKind::Close { .. } => close_by_message(port, owner),
                        HostOpKind::Exit { from, reason } => exit_signal_now(port, *from, reason.term()),
                        HostOpKind::LinkExit { from, reason } => link_exited_now(port, *from, reason.term()),
                        _ => unreachable!(),
                    }
                    finish(op, OP_DONE);
                    st = port.st.lock().unwrap_or_else(|e| e.into_inner());
                }
            }
        }
        true
    }
}
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
use host_queue::{HostOpKind, HostQueue};
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub(crate) use host_queue::{host_op_queued, host_ports_new_step, host_ports_pending, HostSlot};

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub(crate) fn host_deliver(tag: Eterm, bytes: &[u8]) -> bool {
    let Some(port) = get(tag) else { return false };
    let owner = {
        let st = port.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.closed || !st.host {
            return false;
        }
        st.owner
    };
    if !scheduler::is_alive(owner) {
        // The owner ended with ops of its own still queued, which keep the port open until
        // they are sent (`HostQueue`): data for it is taken and dropped, as ERTS drops driver
        // output for a process that is gone.
        return true;
    }
    deliver_data(&port, owner, bytes);
    true
}

#[cfg(all(target_arch = "wasm32", target_os = "wasi"))]
pub(crate) fn host_deliver(_: Eterm, _: &[u8]) -> bool {
    false
}

/// The reactor host ends an open host port. A normal end is an ERTS `driver_exit`:
/// the owner leaves the links first and is unlinked without an exit signal, so only
/// other linked processes get one and monitors get `DOWN`. Another reason is a
/// `driver_failure_posix`, which also ends an owner that does not trap exits. The host
/// does not hear `port_closed` for it.
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub(crate) fn host_exit(tag: Eterm, code: i32) -> bool {
    use beamc_wasm_abi::HostReason;
    let Some(port) = get(tag) else { return false };
    let reason = HostReason::from_code(code);
    {
        let st = port.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.closed || !st.host {
            return false;
        }
    }
    let normal = reason == HostReason::Normal;
    if let Some(owner) = close_with(&port, host_reason(reason), Closer::Host, normal) {
        if normal {
            unlink_owner(tag, owner);
        }
    }
    true
}

/// Is `path` the name resolver program of the executable's own release tree?
#[cfg(not(target_os = "wasi"))]
fn is_inet_gethost(path: &str) -> bool {
    crate::code_reg::embedded_path(path.as_bytes()).as_deref()
        == Some(inet_gethost_protocol::PROGRAM)
}

/// Opens the built-in `inet_gethost`. Natively its worker threads answer the requests: they send
/// the owner `{Port, {data, Reply}}` as the program's output would be delivered.
#[cfg(not(target_os = "wasi"))]
fn open_inet_gethost(
    p: &mut Process,
    opts: PortOpts,
    name: String,
    resolver: impl FnOnce(Eterm) -> inet_gethost::Resolver,
) -> Eterm {
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let tag = Eterm::from_port(id);
    let resolver = resolver(tag);
    let port = Arc::new(Port {
        id,
        name,
        bytes_in: AtomicU64::new(0),
        bytes_out: AtomicU64::new(0),
        data_immed: AtomicU64::new(0),
        opts,
        inet: None,
        st: Mutex::new(PortState {
            resolver: Some(resolver),
            ..PortState::new(p.pid())
        }),
        fd_write: Mutex::new(()),
    });
    t.insert(id, port);
    p.add_link(tag, None);
    p.ports.push(id);
    tag
}

/// The resolver whose workers reply through the port `tag`.
#[cfg(not(target_arch = "wasm32"))]
fn threaded_resolver(tag: Eterm, args: &[String]) -> inet_gethost::Resolver {
    let reply = move |packet: Vec<u8>| {
        let Some(port) = get(tag) else { return };
        let owner = {
            let st = port.st.lock().unwrap_or_else(|e| e.into_inner());
            if st.closed {
                return;
            }
            st.owner
        };
        deliver_data(&port, owner, &packet);
    };
    inet_gethost::Resolver::new(inet_gethost::workers(args), Box::new(reply))
}

/// `open_port({spawn_driver, "tcp_inet" | "udp_inet"}, _)`: a socket of `prim_inet`.
#[cfg(not(target_os = "wasi"))]
fn open_inet(p: &mut Process, driver: &str) -> Result<Eterm, Exc> {
    let protocol = match driver {
        "tcp_inet" => Protocol::Tcp,
        "udp_inet" => Protocol::Udp,
        _ => return Err(Exc::badarg()),
    };
    let owner = p.pid();
    let pt = insert_inet(owner, |tag| Driver::new(tag, owner, protocol));
    p.add_link(pt, None);
    p.ports.push(pt.port_id());
    Ok(pt)
}

#[cfg(not(target_os = "wasi"))]
fn insert_inet(owner: Eterm, init: impl FnOnce(Eterm) -> Arc<Driver>) -> Eterm {
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let tag = Eterm::from_port(id);
    let driver = init(tag);
    let port = Arc::new(Port {
        id,
        name: driver.name().to_owned(),
        bytes_in: AtomicU64::new(0),
        bytes_out: AtomicU64::new(0),
        data_immed: AtomicU64::new(0),
        opts: PortOpts::default(),
        inet: Some(driver),
        st: Mutex::new(PortState::new(owner)),
        fd_write: Mutex::new(()),
    });
    t.insert(id, port);
    tag
}

/// An accepted socket is created on the I/O thread on behalf of the acceptor.
#[cfg(not(target_os = "wasi"))]
pub(crate) fn accept_inet(owner: Eterm, init: impl FnOnce(Eterm) -> Arc<Driver>) -> Option<Eterm> {
    let proc = scheduler::lookup(owner.pid_id())?;
    let port = insert_inet(owner, init);
    scheduler::push_signal(&proc, crate::mailbox::Signal::Link { from: port }, false);
    // Close if the acceptor finished processing its final signal queue between
    // lookup and insertion.
    if !scheduler::is_alive(owner) {
        exit_signal(port, owner, crate::atom!("noproc"));
        return None;
    }
    Some(port)
}

#[cfg(not(target_os = "wasi"))]
pub(crate) fn port_control(
    p: &mut Process,
    port: Eterm,
    command: Eterm,
    data: Eterm,
) -> Result<Eterm, Exc> {
    let target = port_id(port);
    let command = command
        .as_small()
        .and_then(|x| u32::try_from(x).ok())
        .ok_or_else(Exc::badarg)?;
    let pid = p.pid();
    let mut stack_buf = [0u8; 64];
    let mut heap_buf = Vec::new();
    let bytes: &[u8] = if data == Eterm::NIL {
        &[]
    } else if let Some(slice) = crate::binary::as_bytes(data) {
        if slice.len() <= stack_buf.len() {
            stack_buf[..slice.len()].copy_from_slice(slice);
            &stack_buf[..slice.len()]
        } else {
            heap_buf.extend_from_slice(slice);
            &heap_buf
        }
    } else if let Some(n) = try_flatten_small_bytelist(data, &mut stack_buf) {
        &stack_buf[..n]
    } else {
        crate::binary::flatten_iolist(data, &mut heap_buf).map_err(|_| Exc::badarg())?;
        &heap_buf
    };
    let result = with_inet_driver_cached(p, target, |p, driver| {
        driver.control_with_proc(pid, Some(p), command, bytes)
    })
    .ok_or_else(Exc::badarg)?;
    Ok(heap::make_bytelist(p, &result))
}

#[cfg(target_arch = "wasm32")]
fn unsupported() -> Exc {
    Exc::error(crate::atom!("enotsup"))
}

#[cfg(target_os = "wasi")]
pub(crate) fn port_control(_: &mut Process, _: Eterm, _: Eterm, _: Eterm) -> BifResult {
    Err(unsupported())
}

/// Fast path for flat proper byte-lists (`[b0, b1, ...]`, e.g. `inet:setopts` `[21, 2]`)
/// fitting in `out`, avoiding heap `Vec` allocation on every `port_control` call.
/// Returns `None` on nested iolists, binaries, improper lists, out-of-range integers, or overflow
/// so the caller falls back to `flatten_iolist` (which preserves exact error semantics).
#[inline]
#[cfg(not(target_os = "wasi"))]
fn try_flatten_small_bytelist(mut term: Eterm, out: &mut [u8]) -> Option<usize> {
    let mut len = 0;
    while term.is_cons() {
        let b = term.head().as_small()?;
        let byte = u8::try_from(b).ok()?;
        if len >= out.len() {
            return None;
        }
        out[len] = byte;
        len += 1;
        term = term.tail();
    }
    term.is_nil().then_some(len)
}

pub(crate) fn monitor(port: Eterm, pid: Eterm, reference: u64) -> bool {
    // Lock order: shard.read -> pt.st.lock (`close()` drops `pt.st` before `table().remove()`).
    with_port(port, |pt| {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.closed {
            return false;
        }
        st.monitors.insert(reference, pid);
        true
    })
    .unwrap_or(false)
}

pub(crate) fn demonitor(port: Eterm, reference: u64) -> bool {
    with_port(port, |pt| {
        pt.st
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .monitors
            .remove(reference)
    })
    .unwrap_or(false)
}

/// Blocking `write_all` on an OS file descriptor (`Err(errno)` on failure, e.g. `EPIPE`).
pub use crate::sys::fd::write_fd_all;

/// `{fd, In, _}` reader threads still able to deliver input, and [`Delivering`] guards held.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) static FD_READERS: AtomicU64 = AtomicU64::new(0);

/// Held by a thread that is no scheduler from before it takes away what made [`may_deliver`]
/// true (a port's open output, a pending lookup) until the messages this leads to are sent.
#[cfg(not(target_arch = "wasm32"))]
struct Delivering;

#[cfg(not(target_arch = "wasm32"))]
impl Delivering {
    fn new() -> Self {
        FD_READERS.fetch_add(1, Ordering::SeqCst);
        Self
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for Delivering {
    fn drop(&mut self) {
        FD_READERS.fetch_sub(1, Ordering::SeqCst);
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn fd_reader(pt: &Arc<Port>, fd: i32) {
    let mut buf = vec![0u8; 64 * 1024];
    loop {
        let r = unsafe { sys::read(fd, buf.as_mut_ptr().cast(), buf.len()) };
        if r < 0 {
            match std::io::Error::last_os_error().raw_os_error() {
                Some(sys::EINTR) => continue,
                Some(sys::EAGAIN) => {
                    let mut pf = sys::pollfd {
                        fd,
                        events: sys::POLLIN,
                        revents: 0,
                    };
                    unsafe { sys::poll(&mut pf, 1, 100) };
                    continue;
                }
                _ => {}
            }
        }
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.closed {
            return;
        }
        if r > 0 {
            st.inbuf.extend_from_slice(&buf[..r as usize]);
            drain_input(pt, &mut st);
            continue;
        }
        // End of input (or a read error, reported the same way as by the fd driver).
        flush_partial_input(pt, &mut st);
        let owner = st.owner;
        drop(st);
        let port = Eterm::from_port(pt.id);
        if pt.opts.eof {
            scheduler::send_external(owner, |f| heap::make_tuple(f, &[port, crate::atom!("eof")]));
        } else {
            close(pt, Eterm::NORMAL);
        }
        return;
    }
}

/// At end of input: an unterminated last line goes out as `{noeol, Line}` (line mode).
#[cfg(not(target_arch = "wasm32"))]
fn flush_partial_input(pt: &Port, st: &mut PortState) {
    if pt.opts.packet == 0 && pt.opts.line.is_some() && !st.inbuf.is_empty() {
        let rest = std::mem::take(&mut st.inbuf);
        deliver_line(pt, st.owner, &rest, false);
    }
}

/// True while some port can still deliver a message to a process on its own (a spawned
/// program's output and exit, a pending lookup, an `{fd, In, _}` reader): with none, processes
/// blocked in `receive` without a timer can never be woken by I/O. A port left open by a connected
/// process that unlinked it and ended has nobody to tell, unless another process is linked to it or
/// monitors it.
#[cfg(not(target_arch = "wasm32"))]
pub fn may_deliver() -> bool {
    let mut connected = Vec::new();
    let heard = table().ports.iter().any(|s| {
        s.0.read()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .filter(|pt| pt.inet.is_none())
            .any(|pt| {
                let st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
                let pending = st.resolver.as_ref().is_some_and(|r| r.pending());
                #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
                let pending = pending || st.serial.is_some();
                if st.closed || (st.stdout.is_none() && !pending) {
                    return false;
                }
                connected.push(st.owner);
                !st.links.is_empty() || !st.monitors.is_empty()
            })
    });
    // The counts last: a delivery that began during the look above is seen here.
    heard
        || connected.into_iter().any(scheduler::is_alive)
        || FD_READERS.load(Ordering::SeqCst) != 0
        || crate::net::prim_inet::sendfile_may_deliver()
}

/// A reactor host port can receive an event even while its owner is idle.
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn may_deliver() -> bool {
    HOST_PORTS.load(Ordering::Relaxed) != 0
}

#[cfg(all(target_arch = "wasm32", target_os = "wasi"))]
pub fn may_deliver() -> bool {
    false
}

pub fn internal_open_port(p: &mut Process, args: &[Eterm]) -> BifResult {
    Ok(open_port_checked(p, args[0], args[1]).unwrap_or_else(|error| error.reason))
}

pub fn internal_close(p: &mut Process, args: &[Eterm]) -> BifResult {
    match port_close(p, args[0]) {
        Ok(()) => Ok(Eterm::TRUE),
        Err(e) if e.class == crate::bif::EXC_WAIT => Err(e),
        Err(_) => Ok(Eterm::BADARG),
    }
}

pub fn internal_connect(p: &mut Process, args: &[Eterm]) -> BifResult {
    match port_connect(p, args[0], args[1]) {
        Ok(()) => Ok(Eterm::TRUE),
        Err(e) if e.class == crate::bif::EXC_WAIT => Err(e),
        Err(_) => Ok(Eterm::BADARG),
    }
}

pub fn internal_command(p: &mut Process, args: &[Eterm]) -> BifResult {
    let mut options = args[2];
    let mut force = false;
    let mut nosuspend = false;
    while options.is_cons() {
        match options.head() {
            head if head == crate::atom!("force") => force = true,
            head if head == crate::atom!("nosuspend") => nosuspend = true,
            _ => return Ok(crate::atom!("badopt")),
        }
        options = options.tail();
    }
    if !options.is_nil() {
        return Ok(crate::atom!("badopt"));
    }
    let port = port_id(args[0]);
    if force {
        if is_open(port) {
            // The supported drivers do not advertise ERL_DRV_FLAG_SOFT_BUSY.
            return Ok(crate::atom!("notsup"));
        }
        return Ok(Eterm::BADARG);
    }
    match enqueue_port_command(p, port, args[1], nosuspend) {
        Ok(sent) => Ok(Eterm::from_bool(sent)),
        Err(e) if e.class == crate::bif::EXC_WAIT => Err(e),
        Err(_) => Ok(Eterm::BADARG),
    }
}

/// The runtime's native fd and spawn drivers expose byte I/O and have no call or
/// control entry point. OTP returns badarg for both operations on these drivers.
pub fn internal_driver_request(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::BADARG)
}

pub(crate) fn internal_control(p: &mut Process, args: &[Eterm]) -> BifResult {
    Ok(port_control(p, args[0], args[1], args[2]).unwrap_or_else(|err| err.reason))
}

const INFO_KEYS: &[&str] = &[
    "name",
    "links",
    "id",
    "connected",
    "input",
    "output",
    "os_pid",
];

fn info_value(p: &mut Process, port: &Port, state: &PortState, key: &str) -> Option<Eterm> {
    #[cfg(not(target_arch = "wasm32"))]
    let (buffer_bytes, queued) = (
        state.inbuf.capacity() + state.out.capacity(),
        state.out.len(),
    );
    #[cfg(target_arch = "wasm32")]
    let (buffer_bytes, queued) = (0, 0);
    let value = match key {
        "name" => heap::make_bytelist(p, port.name.as_bytes()),
        "links" => state.links.as_list(p),
        "id" => heap::make_int_i128(p, i128::from(port.id)),
        "connected" => state.owner,
        "input" => heap::make_int_i128(p, i128::from(port.bytes_in.load(Ordering::Relaxed))),
        "output" => heap::make_int_i128(p, i128::from(port.bytes_out.load(Ordering::Relaxed))),
        #[cfg(not(target_arch = "wasm32"))]
        "os_pid" => state.child.as_ref().map_or(Eterm::UNDEFINED, |child| {
            heap::make_int(p, i64::from(child.id()))
        }),
        #[cfg(target_arch = "wasm32")]
        "os_pid" => Eterm::UNDEFINED,
        "memory" => heap::make_int_i128(
            p,
            (size_of::<Port>()
                + port.name.capacity()
                + state.links.storage_bytes()
                + buffer_bytes) as i128,
        ),
        "queue_size" => heap::make_int_i128(p, queued as i128),
        "monitors" => Eterm::NIL,
        "locking" => crate::atom!("driver_level"),
        "parallelism" => Eterm::from_bool(port.opts.parallelism),
        _ => return None,
    };
    Some(value)
}

pub fn internal_info(p: &mut Process, args: &[Eterm]) -> BifResult {
    let id = args[0];
    if !id.is_atom() && !id.is_local_port() {
        if id.is_port() && crate::term::node_of(id) == crate::term::local_node() {
            return Ok(Eterm::UNDEFINED);
        }
        return Ok(if args.len() == 1 {
            Eterm::BADARG
        } else {
            crate::atom!("badtype")
        });
    }
    let id = port_id(id);
    let Some(port) = get(id) else {
        return Ok(Eterm::UNDEFINED);
    };
    let state = port.st.lock().unwrap_or_else(|e| e.into_inner());
    if state.closed {
        return Ok(Eterm::UNDEFINED);
    }
    if let Some(&key) = args.get(1) {
        if key == crate::atom!("registered_name") {
            return Ok(scheduler::registered_name(id)
                .map_or(Eterm::NIL, |name| heap::make_tuple(p, &[key, name])));
        }
        let Some(name) = crate::atom::name(key.atom_id()).filter(|_| key.is_atom()) else {
            return Ok(Eterm::BADARG);
        };
        return Ok(info_value(p, &port, &state, name)
            .map_or(Eterm::BADARG, |value| heap::make_tuple(p, &[key, value])));
    }
    let mut result = Eterm::NIL;
    for &key in INFO_KEYS.iter().rev() {
        let value = info_value(p, &port, &state, key).expect("standard port information item");
        let pair = heap::make_tuple(p, &[crate::atom::atom(key), value]);
        result = heap::make_cons(p, pair, result);
    }
    Ok(result)
}

// ------------------------------------------------------------------------------------------
// Commands
// ------------------------------------------------------------------------------------------

fn frame_out(opts: &PortOpts, data: &[u8]) -> Result<Vec<u8>, Exc> {
    let mut v = Vec::with_capacity(data.len() + 4);
    match opts.packet {
        0 => {}
        1 if data.len() <= 0xFF => v.push(data.len() as u8),
        2 if data.len() <= 0xFFFF => v.extend_from_slice(&(data.len() as u16).to_be_bytes()),
        4 => {
            let len = u32::try_from(data.len()).map_err(|_| Exc::badarg())?;
            v.extend_from_slice(&len.to_be_bytes());
        }
        _ => return Err(Exc::badarg()),
    }
    v.extend_from_slice(data);
    Ok(v)
}

/// `connected` is the process a `Port ! {Pid, {command, Data}}` names, `None` for
/// `port_command/2,3`.
fn enqueue_command(
    port: &Arc<Port>,
    sender: Eterm,
    caller: Option<&mut Process>,
    data: Eterm,
    nosuspend: bool,
    connected: Option<Eterm>,
) -> Result<bool, Exc> {
    #[cfg(not(target_os = "wasi"))]
    if let Some(driver) = &port.inet {
        let _ = connected;
        return driver.command_with_proc(sender, caller, data, nosuspend);
    }
    #[cfg(all(target_arch = "wasm32", target_os = "wasi"))]
    let _ = (sender, &caller, nosuspend, connected);
    let mut bytes = Vec::new();
    crate::binary::flatten_iolist(data, &mut bytes).map_err(|_| Exc::badarg())?;
    let mut st = port.st.lock().unwrap_or_else(|e| e.into_inner());
    if st.closed {
        return Err(Exc::badarg());
    }
    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
    if st.serial.is_some() {
        return serial::command(port, &mut st, bytes, nosuspend);
    }
    let owner = st.owner;
    if let Some(file) = &mut st.ram_file {
        port.bytes_out
            .fetch_add(bytes.len() as u64, Ordering::Relaxed);
        if let Some(reply) = file.command(&bytes) {
            let tag = Eterm::from_port(port.id);
            scheduler::send_external(owner, |heap| {
                let (data, len) = reply.encode(heap, port.opts.binary);
                port.bytes_in.fetch_add(len as u64, Ordering::Relaxed);
                let data = heap::make_tuple(heap, &[crate::atom!("data"), data]);
                heap::make_tuple(heap, &[tag, data])
            });
        }
        return Ok(true);
    }
    #[cfg(not(target_os = "wasi"))]
    if let Some(resolver) = &mut st.resolver {
        // The port's packet framing is between it and the program: a request is one packet.
        port.bytes_out
            .fetch_add(bytes.len() as u64, Ordering::Relaxed);
        // The workers' replies take this port's lock: one there is to give at once is
        // delivered here, after the lock is released.
        let immediate = resolver.command(&bytes);
        drop(st);
        if let Some(reply) = immediate {
            deliver_data(port, owner, &reply);
        }
        return Ok(true);
    }
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    if st.host {
        drop(st);
        return host_queue::send_host(port, bytes, sender, caller, connected, nosuspend);
    }
    let framed = if port.opts.packet == 0 {
        bytes.as_slice()
    } else {
        &frame_out(&port.opts, &bytes)?
    };
    if let Some(fd) = st.fd_out {
        drop(st);
        let w = port.fd_write.lock().unwrap_or_else(|e| e.into_inner());
        #[cfg(not(target_arch = "wasm32"))]
        let r = sys::write_all(fd, framed);
        #[cfg(target_arch = "wasm32")]
        let r = write_fd_all(fd, framed);
        drop(w);
        if let Err(errno) = r {
            // Like the fd driver: a failed write (e.g. EPIPE) closes the port.
            let reason = crate::os_error::atom(&std::io::Error::from_raw_os_error(errno));
            if let Some(pt) = get(Eterm::from_port(port.id)) {
                close(&pt, reason);
            }
        } else {
            port.bytes_out
                .fetch_add(bytes.len() as u64, Ordering::Relaxed);
        }
        return Ok(true);
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        if st.stdin.is_none() {
            return Err(Exc::badarg());
        }
        st.out.extend(framed.iter().copied());
        port.bytes_out
            .fetch_add(bytes.len() as u64, Ordering::Relaxed);
        drop(st);
        wake_io();
        Ok(true)
    }
    #[cfg(target_arch = "wasm32")]
    Err(Exc::badarg())
}

/// `port_command(Port, Data)`.
pub fn port_command(p: &mut Process, port: Eterm, data: Eterm) -> Result<(), Exc> {
    port_command_opts(p, port, data, Eterm::NIL).map(|_| ())
}

#[inline]
fn enqueue_port_command(
    p: &mut Process,
    port: Eterm,
    data: Eterm,
    nosuspend: bool,
) -> Result<bool, Exc> {
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    if let Some(outcome) = host_queue::command_waited(p) {
        return outcome;
    }
    let pt = get(port).ok_or_else(Exc::badarg)?;
    let pid = p.pid();
    enqueue_command(&pt, pid, Some(p), data, nosuspend, None)
}

pub(crate) fn port_command_opts(
    p: &mut Process,
    port: Eterm,
    data: Eterm,
    opts: Eterm,
) -> Result<bool, Exc> {
    let nosuspend = if opts == Eterm::NIL {
        false
    } else {
        if opts.proper_list_len().is_none() {
            return Err(Exc::badarg());
        }
        let mut ns = false;
        for option in opts.list_iter() {
            match option {
                a if a == crate::atom!("nosuspend") => ns = true,
                a if a == crate::atom!("force") => {}
                _ => return Err(Exc::badarg()),
            }
        }
        ns
    };
    enqueue_port_command(p, port_id(port), data, nosuspend)
}

/// `port_close(Port)`.
pub fn port_close(p: &mut Process, port: Eterm) -> Result<(), Exc> {
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    host_queue::take_own_wait(p);
    let port = port_id(port);
    let pt = get(port).ok_or_else(Exc::badarg)?;
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    if let Some(wait) = host_queue::wait_own_ops(p, &pt) {
        return Err(wait);
    }
    // A caller that traps exits and is linked gets `{'EXIT', Port, normal}`, as the others linked do.
    if !p.trap_exit {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        st.links.remove(p.pid());
        drop(st);
        p.remove_link(port);
    }
    p.ports.retain(|x| *x != pt.id);
    close_with(&pt, Eterm::NORMAL, Closer::PortClose, false);
    Ok(())
}

/// `port_connect(Port, Pid)`.
pub fn port_connect(p: &mut Process, port: Eterm, pid: Eterm) -> Result<(), Exc> {
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    host_queue::take_own_wait(p);
    let port = port_id(port);
    let pt = get(port).ok_or_else(Exc::badarg)?;
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    if let Some(wait) = host_queue::wait_own_ops(p, &pt) {
        return Err(wait);
    }
    #[cfg(not(all(target_arch = "wasm32", not(target_os = "wasi"))))]
    let _ = p;
    if !pid.is_local_pid() {
        return Err(Exc::badarg());
    }
    let proc = scheduler::lookup(pid.pid_id()).ok_or_else(Exc::badarg)?;
    let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
    if st.closed {
        return Err(Exc::badarg());
    }
    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
    if st.serial.is_some() {
        return Err(Exc::badarg());
    }
    st.owner = pid;
    #[cfg(not(target_os = "wasi"))]
    if let Some(inet) = &pt.inet {
        inet.change_owner(pid);
    }
    st.links.insert(pid);
    drop(st);
    scheduler::push_signal(&proc, crate::mailbox::Signal::Link { from: port }, false);
    if !scheduler::is_alive(pid) {
        exit_signal(port, pid, crate::atom!("noproc"));
        return Err(Exc::badarg());
    }
    Ok(())
}

/// `Port ! {Pid, {command, Data}} | {Pid, close} | {Pid, {connect, NewPid}}`, sent by `from`
/// when a process sends it. `Ok(false)` is a `nosuspend` command a busy port did not take.
pub fn port_message(
    from: Option<&mut Process>,
    port: Eterm,
    sender: Eterm,
    msg: Eterm,
    nosuspend: bool,
) -> Result<bool, crate::binary::BadArg> {
    let Some(pt) = get(port) else { return Ok(true) };
    let st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
    let owner = st.owner;
    #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
    let serial = st.serial.is_some();
    drop(st);
    if !msg.is_tuple() || msg.tuple_elems().len() != 2 || msg.tuple_elems()[0] != owner {
        return Ok(bad_signal(&pt));
    }
    let (connected, cmd) = (msg.tuple_elems()[0], msg.tuple_elems()[1]);
    // Only a reactor host port suspends a `!` sender. Serial ports also
    // answer nosuspend, without needing a process to enqueue the command.
    #[cfg(not(all(target_arch = "wasm32", not(target_os = "wasi"))))]
    let (from, nosuspend): (Option<&mut Process>, bool) = {
        let _ = (from, nosuspend);
        #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "openbsd")))]
        let serial = false;
        (None, serial && nosuspend)
    };
    let a = crate::atom::atom;
    if cmd == a("close") {
        #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
        if host_queue::behind_own(&pt, sender, HostOpKind::Close { connected }).is_ok() {
            return Ok(true);
        }
        close_by_message(&pt, owner);
        return Ok(true);
    }
    if cmd.is_tuple() && cmd.tuple_elems().len() == 2 {
        let (k, v) = (cmd.tuple_elems()[0], cmd.tuple_elems()[1]);
        if k == a("command") {
            return Ok(enqueue_command(&pt, sender, from, v, nosuspend, Some(connected))
                .unwrap_or_else(|_| bad_signal(&pt)));
        }
        if k == a("connect") && v.is_local_pid() {
            #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
            if serial { return Ok(bad_signal(&pt)); }
            #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
            if host_queue::behind_own(&pt, sender, HostOpKind::Connect { connected, to: v }).is_ok() {
                return Ok(true);
            }
            let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
            st.owner = v;
            #[cfg(not(target_os = "wasi"))]
            if let Some(inet) = &pt.inet {
                inet.change_owner(v);
            }
            drop(st);
            scheduler::send_external(owner, |f| heap::make_tuple(f, &[port, a("connected")]));
            return Ok(true);
        }
    }
    Ok(bad_signal(&pt))
}

/// A message to a port that is no request, or names a process it is not connected to: the port
/// stays open and the connected process, linked or not and whoever sent the message, gets an exit
/// signal `badsig` (ERTS `badsig_received`). The send itself succeeds.
/// A port that has closed takes any message and does nothing with it.
fn bad_signal(pt: &Port) -> bool {
    let connected = {
        let st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        (!st.closed).then_some(st.owner)
    };
    if let Some(connected) = connected {
        scheduler::send_exit(Eterm::from_port(pt.id), connected, crate::atom!("badsig"), false);
    }
    true
}

/// `{Pid, close}`: the port closes and its owner gets `{Port, closed}`.
fn close_by_message(pt: &Arc<Port>, owner: Eterm) {
    close(pt, Eterm::NORMAL);
    let port = Eterm::from_port(pt.id);
    scheduler::send_external(owner, |f| heap::make_tuple(f, &[port, crate::atom!("closed")]));
}

pub fn link(port: Eterm, pid: Eterm) {
    match get(port) {
        Some(pt) => {
            let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
            st.links.insert(pid);
        }
        None => scheduler::send_exit(port, pid, crate::atom!("noproc"), true),
    }
}

pub fn unlink(port: Eterm, pid: Eterm) {
    if let Some(pt) = get(port) {
        pt.st
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .links
            .remove(pid);
    }
}

/// A linked process exited.
pub fn owner_exited(port: Eterm, pid: Eterm, reason: Eterm) {
    let Some(pt) = get(port) else { return };
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    if host_queue::behind_own(&pt, pid, HostOpKind::LinkExit { from: pid, reason: OwnedTerm::copy_of(reason) })
        .is_ok()
    {
        return;
    }
    link_exited_now(&pt, pid, reason);
}

/// OTP 29.1.2: the end of a linked process closes the port, but a `normal` one only when it is the
/// connected process. The end of a process that is not linked, the connected one included, does not.
fn link_exited_now(pt: &Arc<Port>, pid: Eterm, reason: Eterm) {
    let should_close = {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        let linked = st.links.remove(pid);
        // A serial device belongs to its opener even after unlink/1.
        #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
        let linked = linked || (st.serial.is_some() && st.owner == pid);
        linked && (st.owner == pid || reason != Eterm::NORMAL)
    };
    if should_close {
        close(pt, reason);
    }
}

/// The driver ends its port (ERTS `driver_exit`), e.g. a TCP socket with `exit_on_close`
/// after its peer closed in active mode. `serial` names the driver that asks: a port number
/// reused by a newer port is left alone.
#[cfg(not(target_os = "wasi"))]
pub(crate) fn driver_exit(port: Eterm, serial: u64, reason: Eterm) {
    if let Some(pt) = get(port) {
        if pt.inet.as_ref().is_some_and(|inet| inet.serial() == serial) {
            // As in ERTS (OTP 29.1.2): the owner (the connected process, which has had
            // `tcp_closed`, and `tcp_error` first for a read error) gets no exit signal, also
            // when it traps exits, whatever the reason; other linked processes that trap exits
            // get `{'EXIT', Port, Reason}`: `normal` after a close, `econnreset` (with
            // `show_econnreset`), `etimedout`, ... after a read error.
            if let Some(owner) = close_with(&pt, reason, Closer::Runtime, true) {
                unlink_owner(port, owner);
            }
        }
    }
}

/// A port that ended normally without an exit signal to its owner: the owner drops its
/// side of the link and the port from the ports it owns, as an exit signal would make it.
/// Sent also when the owner had unlinked, so no closed port stays in its port list.
#[cfg(not(all(target_arch = "wasm32", target_os = "wasi")))]
fn unlink_owner(port: Eterm, owner: Eterm) {
    if !owner.is_local_pid() {
        return;
    }
    if let Some(process) = scheduler::lookup(owner.pid_id()) {
        scheduler::push_signal(&process, crate::mailbox::Signal::Unlink { from: port }, false);
    }
}

/// `exit(Port, Reason)`.
pub fn exit_signal(port: Eterm, from: Eterm, reason: Eterm) {
    let Some(pt) = get(port) else { return };
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    if host_queue::behind_own(&pt, from, HostOpKind::Exit { from, reason: OwnedTerm::copy_of(reason) })
        .is_ok()
    {
        return;
    }
    exit_signal_now(&pt, from, reason);
}

fn exit_signal_now(pt: &Arc<Port>, from: Eterm, reason: Eterm) {
    let _ = from;
    close(pt, reason);
}

/// Closes a port: pipes closed, child left to finish and be reaped, links notified.
fn close(pt: &Arc<Port>, reason: Eterm) {
    close_with(pt, reason, Closer::Runtime, false);
}

/// What closes a port. A reactor host hears of every close of its ports except its own.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Closer {
    /// The port ended by itself, or a linked or owning process ended it.
    Runtime,
    /// `erlang:port_close/1`.
    PortClose,
    /// The reactor host, with `beamrt_wasm_port_exit`.
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    Host,
}

/// Returns the owner when this call closed the port, `None` when it was closed already.
/// With `without_owner` the owner leaves the links under the same lock that closes the
/// port, so it gets no exit signal from this close and still gets one from any close
/// that came first.
fn close_with(
    pt: &Arc<Port>,
    reason: Eterm,
    closer: Closer,
    without_owner: bool,
) -> Option<Eterm> {
    // A port ended with `kill` (`exit(Port, kill)`, a linked process exiting with `kill`)
    // exits `killed`, as a process does (OTP's `erts_deliver_port_exit`, io.c).
    let raw_reason = reason;
    let reason = if reason == Eterm::KILL {
        Eterm::KILLED
    } else {
        reason
    };
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    let mut notify_host = false;
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    let mut dropped = None;
    let (owner, links, monitors) = {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.closed {
            return None;
        }
        st.closed = true;
        let owner = st.owner;
        if without_owner {
            st.links.remove(owner);
        }
        st.data = None;
        if pt.id < PORT_DIRECT_CAP as u64 {
            table().store_data_immed(pt.id, 0);
        } else {
            pt.data_immed.store(0, Ordering::Release);
        }
        st.ram_file = None;
        #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
        if st.host {
            HOST_PORTS.fetch_sub(1, Ordering::Relaxed);
            notify_host = closer != Closer::Host;
            // The queued ops are dropped, as OTP aborts the tasks of a port that ends: a
            // waiting `port_command` raises `badarg`, and a `!` sender goes on as after a
            // send to a closed port.
            dropped = Some(std::mem::take(&mut st.host_queue));
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            // Ends the resolver's workers; a lookup in progress ends without a reply.
            st.resolver = None;
            #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
            { st.serial = None; }
            st.stdin = None;
            st.stdout = None;
            if let Some(c) = st.child.take() {
                table()
                    .zombies
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push(c);
            }
        }
        (
            owner,
            std::mem::take(&mut st.links),
            std::mem::take(&mut st.monitors),
        )
    };
    // ERTS `erts_deliver_port_exit`: for any reason but `kill`, a TCP port with output
    // queued writes it out before its descriptor closes (`flush_port`); its links and
    // monitors are told now, as below.
    #[cfg(not(target_os = "wasi"))]
    if let Some(inet) = &pt.inet {
        if raw_reason == Eterm::KILL || !inet.flush_then_close() {
            inet.close();
        }
    }
    table().remove(pt.id);
    let me = Eterm::from_port(pt.id);
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    {
        if notify_host {
            // Every command of this port the host took reached it before this call.
            unsafe { host_port_closed(me.0) };
        }
        if let Some(queue) = dropped {
            host_queue::drop_queue(queue);
        }
    }
    if let Some(name) = scheduler::registered_name(me) {
        scheduler::unregister_name_of(name, me);
    }
    #[cfg(not(target_arch = "wasm32"))]
    crate::dist::control::owner_exited(me, reason);
    let notify = |l: Eterm| {
        if closer == Closer::PortClose && reason == Eterm::NORMAL && l.is_local_pid() {
            scheduler::send_port_closed(me, l);
        } else {
            scheduler::send_exit(me, l, reason, true);
        }
    };
    match links {
        PortLinks::Small(v) => v.into_iter().for_each(notify),
        PortLinks::Large(links) => links.order.into_values().map(|(pid, _)| pid).for_each(notify),
    }
    monitors.for_each(|id, pid| {
        scheduler::port_down(pid, id, reason);
    });
    #[cfg(not(target_arch = "wasm32"))]
    if pt.inet.is_none() && table().wake_w.get().is_some() {
        wake_io();
    }
    Some(owner)
}

// ------------------------------------------------------------------------------------------
// I/O thread
// ------------------------------------------------------------------------------------------

#[cfg(not(all(target_arch = "wasm32", target_os = "wasi")))]
fn deliver_data(pt: &Port, owner: Eterm, payload: &[u8]) {
    pt.bytes_in
        .fetch_add(payload.len() as u64, Ordering::Relaxed);
    let port = Eterm::from_port(pt.id);
    let binary = pt.opts.binary;
    scheduler::send_external(owner, |f| {
        let d = if binary {
            heap::make_binary(f, payload)
        } else {
            heap::make_bytelist(f, payload)
        };
        let data = heap::make_tuple(f, &[crate::atom!("data"), d]);
        heap::make_tuple(f, &[port, data])
    });
}

#[cfg(not(target_arch = "wasm32"))]
fn deliver_line(pt: &Port, owner: Eterm, line: &[u8], eol: bool) {
    pt.bytes_in
        .fetch_add((line.len() + usize::from(eol)) as u64, Ordering::Relaxed);
    let port = Eterm::from_port(pt.id);
    let binary = pt.opts.binary;
    scheduler::send_external(owner, |f| {
        let d = if binary {
            heap::make_binary(f, line)
        } else {
            heap::make_bytelist(f, line)
        };
        let tag = if eol {
            crate::atom!("eol")
        } else {
            crate::atom!("noeol")
        };
        let l = heap::make_tuple(f, &[tag, d]);
        let data = heap::make_tuple(f, &[crate::atom!("data"), l]);
        heap::make_tuple(f, &[port, data])
    });
}

/// Frames buffered input and delivers complete messages.
#[cfg(not(target_arch = "wasm32"))]
fn drain_input(pt: &Port, st: &mut PortState) {
    let owner = st.owner;
    match (pt.opts.packet, pt.opts.line) {
        (0, None) => {
            if !st.inbuf.is_empty() {
                let b = std::mem::take(&mut st.inbuf);
                deliver_data(pt, owner, &b);
            }
        }
        (0, Some(max)) => loop {
            if let Some(nl) = st.inbuf.iter().position(|&c| c == b'\n') {
                let mut line: Vec<u8> = st.inbuf.drain(..=nl).collect();
                line.pop();
                if line.last() == Some(&b'\r') {
                    line.pop();
                }
                let mut chunks = line.chunks(max).peekable();
                if line.is_empty() {
                    deliver_line(pt, owner, &[], true);
                }
                while let Some(c) = chunks.next() {
                    deliver_line(pt, owner, c, chunks.peek().is_none());
                }
            } else if st.inbuf.len() >= max {
                let c: Vec<u8> = st.inbuf.drain(..max).collect();
                deliver_line(pt, owner, &c, false);
            } else {
                break;
            }
        },
        (n, _) => {
            let n = n as usize;
            loop {
                if st.inbuf.len() < n {
                    break;
                }
                let len = st.inbuf[..n]
                    .iter()
                    .fold(0usize, |a, &b| (a << 8) | b as usize);
                if st.inbuf.len() < n + len {
                    break;
                }
                let payload: Vec<u8> = st.inbuf[n..n + len].to_vec();
                st.inbuf.drain(..n + len);
                deliver_data(pt, owner, &payload);
            }
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn exit_code(status: std::process::ExitStatus) -> i64 {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            return 128 + sig as i64;
        }
    }
    status.code().unwrap_or(0) as i64
}

#[cfg(not(target_arch = "wasm32"))]
fn io_loop(wake_r: PipeReader) {
    let mut buf = vec![0u8; 64 * 1024];
    loop {
        let mut ports: Vec<Arc<Port>> = Vec::new();
        for s in &table().ports {
            let guard = s.0.read().unwrap_or_else(|e| e.into_inner());
            ports.extend(guard.values().filter(|port| port.inet.is_none()).cloned());
        }
        let mut fds = vec![sys::pollfd {
            fd: wake_r.as_raw_fd(),
            events: sys::POLLIN,
            revents: 0,
        }];
        let mut map: Vec<(usize, bool)> = Vec::new(); // (port index, is_read)
        let mut pending_exit = false;
        for (i, pt) in ports.iter().enumerate() {
            let st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(r) = &st.stdout {
                if !st.got_eof {
                    fds.push(sys::pollfd {
                        fd: r.as_raw_fd(),
                        events: sys::POLLIN,
                        revents: 0,
                    });
                    map.push((i, true));
                }
            }
            if let Some(w) = &st.stdin {
                if !st.out.is_empty() {
                    fds.push(sys::pollfd {
                        fd: w.as_raw_fd(),
                        events: sys::POLLOUT,
                        revents: 0,
                    });
                    map.push((i, false));
                }
            }
            if st.got_eof {
                pending_exit = true;
            }
        }
        let zombies = !table()
            .zombies
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_empty();
        let timeout = if pending_exit || zombies { 5 } else { 1000 };
        let n = unsafe { sys::poll(fds.as_mut_ptr(), fds.len() as sys::nfds_t, timeout) };
        if n > 0 && fds[0].revents != 0 {
            while unsafe { sys::read(wake_r.as_raw_fd(), buf.as_mut_ptr().cast(), buf.len()) } > 0 {
            }
        }
        if n > 0 {
            for (k, (i, is_read)) in map.iter().enumerate() {
                let fd = &fds[k + 1];
                if fd.revents == 0 {
                    continue;
                }
                let pt = &ports[*i];
                let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
                if st.closed {
                    continue;
                }
                if *is_read {
                    loop {
                        let r = unsafe { sys::read(fd.fd, buf.as_mut_ptr().cast(), buf.len()) };
                        if r > 0 {
                            st.inbuf.extend_from_slice(&buf[..r as usize]);
                            drain_input(pt, &mut st);
                            continue;
                        }
                        if r == 0
                            || std::io::Error::last_os_error().kind()
                                != std::io::ErrorKind::WouldBlock
                        {
                            st.got_eof = true;
                        }
                        break;
                    }
                } else {
                    let (a, b) = st.out.as_slices();
                    let chunk = if a.is_empty() { b } else { a };
                    let w = unsafe { sys::write(fd.fd, chunk.as_ptr().cast(), chunk.len()) };
                    if w > 0 {
                        st.out.drain(..w as usize);
                    } else if w < 0
                        && std::io::Error::last_os_error().kind() != std::io::ErrorKind::WouldBlock
                    {
                        st.out.clear();
                    }
                    if st.out.is_empty() && st.close_after_flush {
                        st.stdin = None;
                    }
                }
            }
        }
        // EOF handling: report exit status once the child is gone, then close.
        for pt in &ports {
            let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
            if st.closed || !st.got_eof {
                continue;
            }
            flush_partial_input(pt, &mut st);
            // OTP 29.1.2: with `exit_status` the program's end comes first, then `eof` if that was asked
            // for too; with `eof` alone nobody waits for the end.
            let status = if pt.opts.eof && !pt.opts.exit_status {
                None
            } else {
                match st.child.as_mut().map(|c| c.try_wait()) {
                    Some(Ok(Some(s))) => Some(exit_code(s)),
                    Some(Ok(None)) => continue, // still running: poll again shortly
                    _ => None,
                }
            };
            let owner = st.owner;
            let _delivering = Delivering::new();
            if pt.opts.eof {
                st.got_eof = false;
                st.stdout = None;
            }
            drop(st);
            let port = Eterm::from_port(pt.id);
            if let (true, Some(code)) = (pt.opts.exit_status, status) {
                scheduler::send_external(owner, |f| {
                    let s = heap::make_tuple(f, &[crate::atom!("exit_status"), Eterm::small(code)]);
                    heap::make_tuple(f, &[port, s])
                });
            }
            if pt.opts.eof {
                scheduler::send_external(owner, |f| heap::make_tuple(f, &[port, crate::atom!("eof")]));
                continue;
            }
            close(pt, Eterm::NORMAL);
        }
        // Reap children of closed ports.
        let mut z = table().zombies.lock().unwrap_or_else(|e| e.into_inner());
        z.retain_mut(|c| !matches!(c.try_wait(), Ok(Some(_)) | Err(_)));
    }
}

/// Owned message for tests that want to inspect port traffic without a process.
pub fn debug_frame(packet: u8, data: &[u8]) -> Vec<u8> {
    frame_out(
        &PortOpts {
            packet,
            ..Default::default()
        },
        data,
    )
    .unwrap_or_default()
}

/// Delivers an owned term (keeps `OwnedTerm` in the public API surface for port users).
pub fn deliver(dest: Eterm, msg: OwnedTerm) {
    scheduler::deliver_owned(dest, msg);
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let PortTable {
        ports, next,
        direct_data_immed: _, // a copy of `PortState::data`
        wake_w: _, zombies: _, // ways to the I/O thread; children to be reaped
    } = table();
    let mut open: Vec<String> = Vec::new();
    for shard in ports.iter() {
        for port in shard.0.read().unwrap_or_else(|e| e.into_inner()).values() {
            let Port { id, name, bytes_in, bytes_out, data_immed, opts: _, inet, st, fd_write: _ } = &**port;
            let mut st = st.lock().unwrap_or_else(|e| e.into_inner());
            if change {
                static TURN: AtomicU64 = AtomicU64::new(0);
                match TURN.fetch_add(1, Ordering::SeqCst) % 6 {
                    0 => st.out.push_back(1),
                    1 => st.inbuf.push(1),
                    2 => st.data = Some(OwnedTerm::immediate(Eterm::OK)),
                    3 => st.monitors.insert(1, Eterm::OK),
                    4 => st.links.insert(Eterm::OK),
                    _ => drop(next.fetch_add(1, Ordering::SeqCst)),
                }
            }
            let PortState {
                owner, links, monitors, data, stdin, stdout, child, out, inbuf, got_eof, closed, close_after_flush,
                fd_out, ram_file, resolver,
                #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
                serial,
            } = &*st;
            let PortMonitors { single, overflow } = monitors;
            let present = [
                stdin.is_some(), stdout.is_some(), child.is_some(), ram_file.is_some(), resolver.is_some(), inet.is_some(),
                #[cfg(any(target_os = "linux", target_os = "macos", target_os = "openbsd"))]
                serial.is_some(),
            ];
            open.push(format!(
                "{id} {name} {bytes_in:?} {bytes_out:?} {data_immed:?} {owner:?} {links:?} {single:?} {:?} {:?} {out:?} \
                 {inbuf:?} {got_eof} {closed} {close_after_flush} {fd_out:?} {present:?}",
                overflow.as_ref().map(|all| all.len()),
                data.as_ref().map(|data| crate::rt_calls::show(data.term)),
            ));
        }
    }
    open.sort();
    format!("{next:?} {open:?}")
}

/// Called on a replacement scheduler whose host had SIGUSR2 unblocked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn check_child_mask_after_handoff() {
    use std::os::unix::process::ExitStatusExt;
    let mut shell = Command::new("/bin/sh");
    shell.args(["-c", "kill -USR2 $$; exit 42"]);
    assert_eq!(spawn_child(shell).unwrap().wait().unwrap().signal(), Some(libc::SIGUSR2));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn port_links_keep_order_through_promotion_and_shrink() {
        let mut links = PortLinks::default();
        for i in 0..2048 {
            links.insert(Eterm::from_pid(i));
            links.insert(Eterm::from_pid(i));
        }
        for i in 2..2046 {
            assert!(links.remove(Eterm::from_pid(i)));
            assert!(!links.remove(Eterm::from_pid(i)));
        }
        let PortLinks::Small(peers) = links else { panic!() };
        assert_eq!(peers, [0, 1, 2046, 2047].map(Eterm::from_pid));
    }

    #[cfg(not(target_arch = "wasm32"))]
    use std::os::unix::process::ExitStatusExt;

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn spawner_preserves_each_callers_host_mask() {
        let spawn_with_host_mask = |how| {
            std::thread::spawn(move || {
                // Change the host mask on this test thread before it acts as a scheduler.
                unsafe {
                    let mut mask = core::mem::zeroed();
                    assert_eq!(libc::sigemptyset(&mut mask), 0);
                    assert_eq!(libc::sigaddset(&mut mask, libc::SIGUSR2), 0);
                    assert_eq!(libc::pthread_sigmask(how, &mask, core::ptr::null_mut()), 0);
                }
                crate::os_signals::block_on_scheduler().unwrap();
                let mut shell = Command::new("/bin/sh");
                shell.args(["-c", "kill -USR2 $$; exit 42"]);
                spawn_child(shell).unwrap().wait().unwrap()
            })
            .join()
            .unwrap()
        };
        assert_eq!(spawn_with_host_mask(libc::SIG_BLOCK).code(), Some(42));
        assert_eq!(
            spawn_with_host_mask(libc::SIG_UNBLOCK).signal(),
            Some(libc::SIGUSR2)
        );
    }

    /// A TCP port that ends normally (`exit_on_close`, ERTS `driver_exit`) sends its owner no
    /// exit signal, and the owner forgets the port: no link and no owned port remain, whether
    /// the owner was still linked or had unlinked. Another linked process gets the exit.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn normal_driver_exit_unlinks_the_owner_without_an_exit_signal() {
        use crate::net::prim_inet::{Driver, Protocol};

        for (pid, unlinked_first) in [(990_331u64, false), (990_332, true)] {
            let owner = scheduler::TestProcGuard::register(pid);
            let other = scheduler::TestProcGuard::register(pid + 100);
            let owner_pid = owner.pid();
            let port = insert_inet(owner_pid, |tag| Driver::new(tag, owner_pid, Protocol::Tcp));
            {
                let p = unsafe { owner.cell.proc_mut() };
                p.add_link(port, None);
                p.ports.push(port.port_id());
                if unlinked_first {
                    scheduler::unlink(p, port);
                }
                let q = unsafe { other.cell.proc_mut() };
                q.trap_exit = true;
                scheduler::link(q, port);
            }
            let serial = get(port).unwrap().inet.as_ref().unwrap().serial();
            driver_exit(port, serial, Eterm::NORMAL);
            assert!(get(port).is_none());

            let p = unsafe { owner.cell.proc_mut() };
            scheduler::fetch_signals(p);
            assert!(p.links.iter().all(|l| l.peer != port), "owner still linked");
            assert!(!p.ports.contains(&port.port_id()), "owner still owns the closed port");
            assert!(p.mbox.peek().is_none(), "owner got an exit message");

            let q = unsafe { other.cell.proc_mut() };
            scheduler::fetch_signals(q);
            let exit = q.mbox.peek().expect("linked process gets the exit");
            assert_eq!(exit.tuple_elems()[0], crate::atom!("EXIT"));
            assert_eq!(exit.tuple_elems()[1], port);
            assert!(q.links.iter().all(|l| l.peer != port));
        }
    }

    /// A port ended with `kill` exits `killed`, whether by `exit(Port, kill)` or because its
    /// owner exits with `kill` (OTP 29.1.2 gives a linked process that traps exits
    /// `{'EXIT', Port, killed}` in both cases).
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn a_port_ended_with_kill_exits_killed() {
        use crate::net::prim_inet::{Driver, Protocol};

        for (pid, by_exit_signal) in [(990_351u64, true), (990_352, false)] {
            let owner = scheduler::TestProcGuard::register(pid);
            let other = scheduler::TestProcGuard::register(pid + 100);
            let owner_pid = owner.pid();
            let port = insert_inet(owner_pid, |tag| Driver::new(tag, owner_pid, Protocol::Tcp));
            {
                let p = unsafe { owner.cell.proc_mut() };
                p.add_link(port, None);
                p.ports.push(port.port_id());
                let q = unsafe { other.cell.proc_mut() };
                q.trap_exit = true;
                scheduler::link(q, port);
            }
            if by_exit_signal {
                exit_signal(port, other.pid(), Eterm::KILL);
            } else {
                owner_exited(port, owner_pid, Eterm::KILL);
            }
            assert!(get(port).is_none());
            let q = unsafe { other.cell.proc_mut() };
            scheduler::fetch_signals(q);
            let exit = q.mbox.peek().expect("linked process gets the exit");
            assert_eq!(exit.tuple_elems(), [crate::atom!("EXIT"), port, Eterm::KILLED]);
        }
    }

    /// The owner leaves a port's links in the same step that closes it. A close for another
    /// reason that comes first reaches the owner as its exit signal, and the normal end
    /// that follows neither closes the port again nor unlinks the owner separately.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn abnormal_close_before_a_normal_end_still_exits_the_owner() {
        use crate::net::prim_inet::{Driver, Protocol};

        let owner = scheduler::TestProcGuard::register(990_341);
        let owner_pid = owner.pid();
        let port = insert_inet(owner_pid, |tag| Driver::new(tag, owner_pid, Protocol::Tcp));
        let pt = get(port).unwrap();
        {
            let p = unsafe { owner.cell.proc_mut() };
            p.trap_exit = true;
            p.add_link(port, None);
            p.ports.push(port.port_id());
        }
        let reason = crate::atom!("killed");
        assert_eq!(close_with(&pt, reason, Closer::Runtime, false), Some(owner_pid));
        assert_eq!(close_with(&pt, Eterm::NORMAL, Closer::Runtime, true), None);

        let p = unsafe { owner.cell.proc_mut() };
        scheduler::fetch_signals(p);
        let exit = p.mbox.peek().expect("owner gets the exit of the first close");
        assert_eq!(exit.tuple_elems()[0], crate::atom!("EXIT"));
        assert_eq!(exit.tuple_elems()[1], port);
        assert_eq!(exit.tuple_elems()[2], reason);
        let _ = p.mbox.remove();
        assert!(p.mbox.peek().is_none());
        assert!(p.links.iter().all(|l| l.peer != port));
        assert!(!p.ports.contains(&port.port_id()));
    }

    #[test]
    fn port_id_hasher_distributes_same_shard_ids_across_low_buckets() {
        use std::collections::HashSet;
        use std::hash::{BuildHasher, BuildHasherDefault};

        let bh = BuildHasherDefault::<crate::pad::FastIdHasher<{ PORT_SHARDS.trailing_zeros() }>>::default();
        for shard in 0..PORT_SHARDS as u64 {
            let low_buckets: HashSet<u64> = (0..16u64)
                .map(|k| bh.hash_one(shard + k * (PORT_SHARDS as u64)) & 31)
                .collect();
            assert!(
                low_buckets.len() >= 10,
                "same-shard IDs must not collide into the same low-5-bit bucket (shard={shard}, distinct={})",
                low_buckets.len()
            );
        }
    }

    #[test]
    fn port_data_immediate_cache_tracks_set_boxed_and_close() {
        let mut proc = Process::new(
            990_319,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let pt = open_ram_file(&mut proc, PortOpts::default(), "ram_file".to_owned());

        // Initially unset -> `undefined`.
        assert_eq!(get_data(&mut proc, &[pt]).unwrap(), Eterm::UNDEFINED);

        // Immediate atom -> cached lock-free path.
        let inet_tcp = crate::atom!("inet_tcp");
        assert_eq!(set_data(&mut proc, &[pt, inet_tcp]).unwrap(), Eterm::TRUE);
        assert_eq!(get_data(&mut proc, &[pt]).unwrap(), inet_tcp);

        // Boxed tuple -> clears immediate cache and returns copied tuple.
        let tup = heap::make_tuple(&mut proc, &[Eterm::OK, Eterm::small(7)]);
        assert_eq!(set_data(&mut proc, &[pt, tup]).unwrap(), Eterm::TRUE);
        let got = get_data(&mut proc, &[pt]).unwrap();
        assert!(got.is_tuple());
        assert_eq!(got.tuple_elems()[0], Eterm::OK);
        assert_eq!(got.tuple_elems()[1], Eterm::small(7));

        // Back to immediate -> re-populates single SSOT cache.
        assert_eq!(set_data(&mut proc, &[pt, inet_tcp]).unwrap(), Eterm::TRUE);
        assert_eq!(get_data(&mut proc, &[pt]).unwrap(), inet_tcp);
        // Sequential immediate overwrite A -> B must be linearizable in a single atomic slot.
        let inet6_tcp = crate::atom::atom("inet6_tcp");
        assert_eq!(set_data(&mut proc, &[pt, inet6_tcp]).unwrap(), Eterm::TRUE);
        assert_eq!(get_data(&mut proc, &[pt]).unwrap(), inet6_tcp);

        // Closing invalidates cache and rejects further `get_data`.
        let port = get(pt).unwrap();
        let pid = pt.port_id();
        if (pid as usize) < PORT_DIRECT_CAP {
            assert_eq!(table().load_data_immed(pid), inet6_tcp.0);
            assert_eq!(port.data_immed.load(Ordering::Acquire), 0);
        } else {
            assert_eq!(port.data_immed.load(Ordering::Acquire), inet6_tcp.0);
        }
        close(&port, crate::atom!("normal"));
        assert_eq!(table().load_data_immed(pid), 0);
        assert_eq!(port.data_immed.load(Ordering::Acquire), 0);
        assert!(get_data(&mut proc, &[pt]).is_err());

        // High-ID (`>= PORT_DIRECT_CAP`) uses `port.data_immed` as its sole SSOT.
        let high_id = PORT_DIRECT_CAP as u64 + 777;
        let high_port = Arc::new(Port {
            id: high_id,
            name: "high_ssot".into(),
            bytes_in: AtomicU64::new(0),
            bytes_out: AtomicU64::new(0),
            data_immed: AtomicU64::new(0),
            opts: PortOpts::default(),
            #[cfg(not(target_os = "wasi"))]
            inet: None,
            st: Mutex::new(PortState {
                links: PortLinks::default(),
                ..PortState::new(Eterm::UNDEFINED)
            }),
            fd_write: Mutex::new(()),
        });
        table().insert(high_id, Arc::clone(&high_port));
        let high_term = Eterm::from_port(high_id);
        assert_eq!(
            set_data(&mut proc, &[high_term, inet_tcp]).unwrap(),
            Eterm::TRUE
        );
        assert_eq!(high_port.data_immed.load(Ordering::Acquire), inet_tcp.0);
        assert_eq!(get_data(&mut proc, &[high_term]).unwrap(), inet_tcp);
        assert_eq!(
            set_data(&mut proc, &[high_term, inet6_tcp]).unwrap(),
            Eterm::TRUE
        );
        assert_eq!(high_port.data_immed.load(Ordering::Acquire), inet6_tcp.0);
        assert_eq!(get_data(&mut proc, &[high_term]).unwrap(), inet6_tcp);
        close(&high_port, crate::atom!("normal"));
        assert_eq!(high_port.data_immed.load(Ordering::Acquire), 0);
        assert!(get_data(&mut proc, &[high_term]).is_err());
    }

    #[test]
    fn port_shard_map_direct_and_overflow_roundtrip() {
        let make_dummy_port = |id: u64| {
            Arc::new(Port {
                id,
                name: "dummy".into(),
                bytes_in: AtomicU64::new(0),
                bytes_out: AtomicU64::new(0),
                data_immed: AtomicU64::new(0),
                opts: PortOpts::default(),
                #[cfg(not(target_os = "wasi"))]
                inet: None,
                st: Mutex::new(PortState {
                    links: PortLinks::default(),
                    ..PortState::new(Eterm::UNDEFINED)
                }),
                fd_write: Mutex::new(()),
            })
        };
        let mut map = PortShardMap::new();
        let low_id = 32u64;
        // The high identifier shares the low 32 bits, including the shard.
        let high_id = (1u64 << 32) + low_id;
        map.insert(low_id, make_dummy_port(low_id));
        map.insert(high_id, make_dummy_port(high_id));
        assert_eq!(map.len(), 2);
        assert_eq!(map.get(&low_id).unwrap().id, low_id);
        assert_eq!(map.get(&high_id).unwrap().id, high_id);
        let mut keys: Vec<u64> = map.keys().collect();
        keys.sort_unstable();
        assert_eq!(keys, vec![low_id, high_id]);
        assert_eq!(map.values().count(), 2);

        assert!(map.remove(&low_id).is_some());
        assert_eq!(map.len(), 1);
        assert!(map.get(&low_id).is_none());
        assert!(map.get(&high_id).is_some());

        assert!(map.remove(&high_id).is_some());
        assert_eq!(map.len(), 0);
        assert!(map.get(&high_id).is_none());
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn small_bytelist_fast_path_and_make_bytelist_roundtrip() {
        let mut proc = Process::new(
            990_323,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let mut buf = [0u8; 64];

        // Empty list.
        assert_eq!(heap::make_bytelist(&mut proc, &[]), Eterm::NIL);
        assert_eq!(try_flatten_small_bytelist(Eterm::NIL, &mut buf), Some(0));

        // Common `inet:setopts` payload `[21, 2]` and boundary 64-byte payload.
        let small = heap::make_bytelist(&mut proc, &[21, 2]);
        assert_eq!(try_flatten_small_bytelist(small, &mut buf), Some(2));
        assert_eq!(&buf[..2], &[21, 2]);

        let exact: Vec<u8> = (0u8..64).collect();
        let exact_term = heap::make_bytelist(&mut proc, &exact);
        assert_eq!(try_flatten_small_bytelist(exact_term, &mut buf), Some(64));
        assert_eq!(&buf[..], exact.as_slice());

        // > 64 bytes falls back to `None` (handled by `flatten_iolist`).
        let over: Vec<u8> = (0u8..65).collect();
        let over_term = heap::make_bytelist(&mut proc, &over);
        assert_eq!(try_flatten_small_bytelist(over_term, &mut buf), None);

        // Nested list, out-of-range integer, and improper list all fall back to `None`.
        let nested = heap::make_list(&mut proc, &[small]);
        assert_eq!(try_flatten_small_bytelist(nested, &mut buf), None);
        let out_of_range = heap::make_list(&mut proc, &[Eterm::small(256)]);
        assert_eq!(try_flatten_small_bytelist(out_of_range, &mut buf), None);
        let improper = heap::make_cons(&mut proc, Eterm::small(1), Eterm::small(2));
        assert_eq!(try_flatten_small_bytelist(improper, &mut buf), None);
    }

    #[test]
    fn port_monitors_single_slot_and_overflow_roundtrip() {
        let p1 = Eterm::from_pid(101);
        let p2 = Eterm::from_pid(102);
        let p3 = Eterm::from_pid(103);

        // Single-monitor fast path: zero overflow allocation.
        let mut mons = PortMonitors::default();
        assert!(!mons.remove(1));
        mons.insert(1, p1);
        assert!(mons.overflow.is_none());
        assert!(!mons.remove(2));
        assert!(mons.remove(1));
        assert!(!mons.remove(1));

        // Second concurrent monitor spills cleanly to overflow map and preserves both.
        mons.insert(10, p1);
        mons.insert(20, p2);
        assert!(mons.single.is_none());
        assert!(mons.overflow.is_some());
        mons.insert(30, p3);
        assert!(mons.remove(20));
        assert!(!mons.remove(20));

        let mut remaining = Vec::new();
        mons.for_each(|id, pid| remaining.push((id, pid)));
        remaining.sort_by_key(|(id, _)| *id);
        assert_eq!(remaining, vec![(10, p1), (30, p3)]);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn inet_cache_hits_promotes_invalidates_on_remove_and_clears_on_gc() {
        use crate::net::prim_inet::{Driver, Protocol};

        let owner = scheduler::TestProcGuard::register(990_421);
        let owner_pid = owner.pid();
        let port1 = insert_inet(owner_pid, |tag| Driver::new(tag, owner_pid, Protocol::Tcp));
        let port2 = insert_inet(owner_pid, |tag| Driver::new(tag, owner_pid, Protocol::Tcp));
        let id1 = port1.port_id();
        let id2 = port2.port_id();
        let serial1 = get(port1).unwrap().inet.as_ref().unwrap().serial();
        let serial2 = get(port2).unwrap().inet.as_ref().unwrap().serial();

        let p = unsafe { owner.cell.proc_mut() };
        assert_eq!(
            with_inet_driver_cached(p, port1, |_p, d| d.serial()),
            Some(serial1)
        );
        assert_eq!(p.inet_cache[0].0, id1);
        assert_eq!(
            with_inet_driver_cached(p, port2, |_p, d| d.serial()),
            Some(serial2)
        );
        // Most recently used moves to slot 0, previous shifts to slot 1.
        assert_eq!(p.inet_cache[0].0, id2);
        assert_eq!(p.inet_cache[1].0, id1);
        // Hitting slot 1 promotes port1 back to slot 0 without touching PortTable.
        assert_eq!(
            with_inet_driver_cached(p, port1, |_p, d| d.serial()),
            Some(serial1)
        );
        assert_eq!(p.inet_cache[0].0, id1);
        assert_eq!(p.inet_cache[1].0, id2);

        // Removing port1 marks its driver removed; cached lookup observes invalidation
        // and returns None instead of serving a closed driver.
        driver_exit(port1, serial1, Eterm::NORMAL);
        assert_eq!(with_inet_driver_cached(p, port1, |_p, d| d.serial()), None);
        assert_eq!(p.inet_cache[0].0, 0);
        assert!(p.inet_cache[0].1.is_none());

        // Removing port2 while still cached in slot 1 is reclaimed by GC cleanup.
        driver_exit(port2, serial2, Eterm::NORMAL);
        assert!(p.inet_cache[1].1.is_some());
        p.clear_removed_inet_cache();
        assert_eq!(p.inet_cache[1].0, 0);
        assert!(p.inet_cache[1].1.is_none());
    }
}
