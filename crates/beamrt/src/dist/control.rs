//! Distribution entries managed by an Erlang transport process.

use super::node_monitor::{NodeMonitor, NodeType, Subscriptions};
use super::{
    decode_payload, encode_payload, local_node_identity, set_local_node, Control, BEAMRT_DFLAGS,
    DFLAGS_MANDATORY, DFLAG_ALIAS, DFLAG_PUBLISHED, DFLAG_SEND_SENDER, DFLAG_SPAWN,
};
use crate::bif::{BifResult, Exc};
use crate::heap::{self, OwnedTerm};
use crate::mailbox::RemoteSignal;
use crate::net::prim_inet::Driver;
use crate::nif::heap as nh;
use crate::nif_bridge::{from_nif, to_nif};
use crate::process::Process;
use crate::term::{boxed_view, BoxedView};
use crate::{atom::atom, scheduler, Eterm};
use crate::peer_index::{Index, Records as Slots};
use std::collections::{HashMap, VecDeque};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};

#[derive(Default)]
struct Table {
    kernel: Option<Eterm>,
    peers: HashMap<Eterm, Entry>,
    node_monitors: Subscriptions,
}

#[derive(Default)]
struct Entry {
    generation: u32,
    id: u64,
    controller: Option<Eterm>,
    input: Option<Eterm>,
    port_receiver: Option<Eterm>,
    flags: u64,
    notify: bool,
    get_size: bool,
    pending: bool,
    // Set when the connection is being taken down (its controller was sent `kill`) and the
    // controller has not exited yet: OTP's `ERTS_DE_STATE_EXITING`, not a connection for
    // `noconnect` (`dist.c` `erts_dsig_prepare`).
    exiting: bool,
    outgoing: VecDeque<Vec<u8>>,
    bytes: u64,
    received: u64,
    sent: u64,
    // Links and monitors between local processes and processes of this node, kept on the
    // connection as OTP keeps them on the distribution entry (`dist.c`): when the
    // connection goes down, each link and each local monitor ends with `noconnection`.
    links: Records<RemoteLink>,
    monitors: Index,
    monitored: Records<Monitored>,
    // Spawn requests of local processes to this node not answered yet: OTP's pending spawn
    // monitors, which the connection going down answers with `noconnection`.
    spawns: Slots<PendingSpawn>,
}

/// A link between local process `local` and process `remote` of the entry's node.
struct RemoteLink {
    local: Eterm,
    remote: OwnedTerm,
}

/// A connection must answer two different questions: what did a remote
/// unlink/demonitor name, and what belongs to an exiting local process?
/// Keep the owned terms only in the primary tree. The index uses scalar
/// hashes, never pointers into a moving heap or term comparisons in Ord.
/// Sequence numbers preserve duplicates and delivery order per local pid.
struct Records<T> {
    next: u64,
    local: Slots<T>,
    remote: Index,
}

impl<T> Default for Records<T> {
    fn default() -> Self {
        Self { next: 0, local: Slots::default(), remote: Index::default() }
    }
}

trait Record {
    fn owner(&self) -> Eterm;
    fn hash(&self) -> u64;
}

impl Record for RemoteLink {
    fn owner(&self) -> Eterm { self.local }
    fn hash(&self) -> u64 { crate::term::hash_term(self.remote.term, self.local.0) }
}

impl Record for Monitored {
    fn owner(&self) -> Eterm { self.target }
    fn hash(&self) -> u64 { monitor_hash(self.watcher.term, self.reference.term) }
}

fn monitor_hash(watcher: Eterm, reference: Eterm) -> u64 {
    crate::term::hash_term(reference, crate::map::key_hash(watcher))
}

impl<T: Record> Records<T> {
    fn push(&mut self, record: T) {
        let id = self.next;
        self.next += 1;
        let owner = record.owner().0;
        let hash = record.hash();
        let slot = self.local.insert((owner, id), record);
        self.remote.insert((hash, id), slot);
    }

    fn forget(&mut self, hash: u64, mut matches: impl FnMut(&T) -> bool) {
        let hits: Vec<_> = self.remote.group(hash)
            .filter_map(|(&(_, id), &slot)| {
                let record = self.local.at(slot);
                matches(record).then(|| (record.owner().0, id))
            }).collect();
        for (owner, id) in hits {
            self.remote.remove(&(hash, id));
            self.local.remove(&(owner, id));
        }
    }

    fn end(&mut self, who: Eterm) -> impl Iterator<Item = T> + '_ {
        std::iter::from_fn(move || {
            let (&key, _) = self.local.index.group(who.0).next()?;
            let record = self.local.remove(&key).unwrap();
            self.remote.remove(&(record.hash(), key.1));
            Some(record)
        })
    }
}


/// Spawn request `ref_id` of local process `requester` to the entry's node.
struct PendingSpawn {
    requester: Eterm,
    ref_id: u64,
    link: bool,
    monitor: bool,
    /// What the request asked for; `monitor` becomes what the reply brings.
    monitor_requested: bool,
    monitor_tag: Option<OwnedTerm>,
    priority: bool,
    /// The tag of the reply message on success and on failure, `None` for none (`{reply, _}`).
    on_success: Option<OwnedTerm>,
    on_error: Option<OwnedTerm>,
    /// Set once the requester is gone: the exit reason its link to the new process ends with,
    /// `abandoned` after `spawn_request_abandon/1`.
    ended: Option<OwnedTerm>,
}

impl PendingSpawn {
    /// The reply signal for `result`, the new process or the reason the spawn failed.
    fn reply(self, result: OwnedTerm) -> RemoteSignal {
        let tag = if result.term.is_pid() {
            self.on_success
        } else {
            self.on_error
        };
        RemoteSignal::SpawnReply {
            ref_id: self.ref_id,
            result,
            link: self.link,
            monitor: self.monitor,
            monitor_requested: self.monitor_requested,
            monitor_tag: self.monitor_tag,
            priority: self.priority,
            tag,
        }
    }
}

/// A monitor of process `watcher` of the entry's node on local process `target`. `watched`
/// is what the watcher named, the pid or the registered name, which `MONITOR_P_EXIT`
/// gives back.
struct Monitored {
    target: Eterm,
    watched: OwnedTerm,
    watcher: OwnedTerm,
    reference: OwnedTerm,
}

/// The links and local monitors of a connection that went down.
#[must_use]
struct Broken {
    links: Records<RemoteLink>,
    monitors: Index,
    spawns: Slots<PendingSpawn>,
}

impl Broken {
    /// Ends each with `noconnection` (`erts_proc_sig_send_link_exit_noconnection`, and the
    /// `'DOWN'` of a monitor whose connection is lost). Called without the table lock.
    fn deliver(self) {
        let reason = atom("noconnection");
        for link in self.links.local.into_values() {
            let signal = RemoteSignal::Exit {
                from: link.remote,
                reason: OwnedTerm::immediate(reason),
                link: true,
            };
            scheduler::deliver_remote(link.local, signal);
        }
        for ((watcher, ref_id), _) in self.monitors.drain() {
            let reason = OwnedTerm::immediate(reason);
            scheduler::remote_monitor_down(Eterm(watcher), ref_id, reason);
        }
        for spawn in self.spawns.into_values() {
            if spawn.ended.is_some() {
                continue;
            }
            let requester = spawn.requester;
            scheduler::deliver_remote(requester, spawn.reply(OwnedTerm::immediate(reason)));
        }
    }
}

static TABLE: OnceLock<Mutex<Table>> = OnceLock::new();

fn table() -> MutexGuard<'static, Table> {
    TABLE
        .get_or_init(Mutex::default)
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

impl NodeType {
    fn of(flags: u64) -> Self {
        if flags & DFLAG_PUBLISHED != 0 {
            Self::Visible
        } else {
            Self::Hidden
        }
    }

    fn atom(self) -> Eterm {
        match self {
            Self::Visible => atom("visible"),
            Self::Hidden => atom("hidden"),
            Self::All => atom("all"),
        }
    }
}

impl NodeMonitor {
    fn matches(self, node_type: NodeType) -> bool {
        let wanted = self.node_type.unwrap_or(NodeType::Visible);
        wanted == NodeType::All || wanted == node_type
    }

    fn message(
        self,
        heap: &mut heap::HeapFrag,
        node: Eterm,
        connection_id: Eterm,
        node_type: NodeType,
        reason: Option<Eterm>,
    ) -> Eterm {
        let event = if reason.is_some() {
            atom("nodedown")
        } else {
            atom("nodeup")
        };
        if self == Self::default() {
            return heap::make_tuple(heap, &[event, node]);
        }
        let mut info = Vec::new();
        if self.connection_id {
            info.push((atom("connection_id"), connection_id));
        }
        if let Some(reason) = reason.filter(|_| self.reason) {
            let reason = heap::copy_term(reason, heap);
            info.push((atom("nodedown_reason"), reason));
        }
        if self.node_type.is_some() {
            info.push((atom("node_type"), node_type.atom()));
        }
        let info = if self.map {
            crate::map::from_pairs(heap, &info)
        } else {
            let entries: Vec<_> = info
                .into_iter()
                .map(|(key, value)| heap::make_tuple(heap, &[key, value]))
                .collect();
            heap::make_list(heap, &entries)
        };
        heap::make_tuple(heap, &[event, node, info])
    }
}

pub(crate) fn monitor_nodes(p: &mut Process, flag: Eterm, options: Eterm) -> BifResult {
    let previous = super::node_monitor::subscribe(&mut table().node_monitors, p.pid(), flag, options)?;
    Ok(heap::make_int_i128(p, i128::from(previous)))
}

impl Table {
    // Publish while holding the table lock so a reconnect cannot overtake a nodedown.
    fn node_event(
        &self,
        node: Eterm,
        connection_id: Eterm,
        node_type: NodeType,
        reason: Option<Eterm>,
    ) {
        for (&pid, monitors) in &self.node_monitors {
            for &monitor in monitors.keys().filter(|monitor| monitor.matches(node_type)) {
                scheduler::send_external(pid, |heap| {
                    monitor.message(heap, node, connection_id, node_type, reason)
                });
            }
        }
    }
}

impl Entry {
    fn start(&mut self) -> bool {
        if self.pending || self.controller.is_some() {
            return false;
        }
        if self.id == 0 {
            self.id = scheduler::new_ref_id();
        }
        self.generation = self.generation.wrapping_add(1);
        self.pending = true;
        true
    }

    /// Whether a `noconnect` send can use this connection: up or being set up (a pending
    /// connection queues what is sent until it is up), and not being taken down.
    fn usable(&self) -> bool {
        (self.pending || self.controller.is_some()) && !self.exiting
    }

    fn handle<A: heap::TermAlloc + ?Sized>(&self, a: &mut A) -> Eterm {
        make_handle(a, self.id, self.generation)
    }

    fn finish(&mut self) -> Broken {
        let old = std::mem::replace(
            self,
            Self {
                generation: self.generation,
                id: self.id,
                ..Default::default()
            },
        );
        Broken {
            links: old.links,
            monitors: old.monitors,
            spawns: old.spawns,
        }
    }

    fn is_handle(&self, term: Eterm) -> bool {
        handle_parts(term) == Some((self.id, self.generation))
    }

    fn take_outbound(&mut self) -> Option<Vec<u8>> {
        let bytes = self.outgoing.pop_front()?;
        self.bytes -= bytes.len() as u64;
        self.sent = self.sent.saturating_add(1);
        Some(bytes)
    }
}

fn make_handle<A: heap::TermAlloc + ?Sized>(a: &mut A, id: u64, generation: u32) -> Eterm {
    let reference = heap::make_ref(a, id, 0);
    heap::make_tuple(a, &[Eterm::small(i64::from(generation)), reference])
}

fn handle_parts(term: Eterm) -> Option<(u64, u32)> {
    if !term.is_tuple() {
        return None;
    }
    let [generation, reference] = term.tuple_elems() else {
        return None;
    };
    let generation = u32::try_from(generation.as_small()?).ok()?;
    reference
        .is_local_ref()
        .then(|| (reference.word(0), generation))
}

fn named(term: Eterm) -> Option<&'static str> {
    if !term.is_atom() {
        return None;
    }
    let name = crate::atom::name(term.atom_id())?;
    let (alive, host) = name.split_once('@')?;
    (!alive.is_empty() && !host.is_empty() && !host.contains('@')).then_some(name)
}

pub(crate) fn setnode(_: &mut Process, a: &[Eterm]) -> BifResult {
    let name = named(a[0])
        .filter(|n| *n != "nonode@nohost")
        .ok_or_else(Exc::badarg)?;
    let creation = a[1]
        .unsigned_u64()
        .and_then(|i| u32::try_from(i).ok())
        .ok_or_else(Exc::badarg)?;
    let kernel = scheduler::whereis(atom("net_kernel"))
        .filter(|p| p.is_local_pid() && scheduler::is_alive(*p))
        .ok_or_else(Exc::badarg)?;
    let mut table = table();
    if table.kernel.is_some() || Eterm(local_node_identity().0) != atom("nonode@nohost") {
        return Err(Exc::badarg());
    }
    table.kernel = Some(kernel);
    set_local_node(name, creation.max(4));
    table.node_event(a[0], Eterm::UNDEFINED, NodeType::Visible, None);
    Ok(Eterm::TRUE)
}

pub(crate) fn get_creation(p: &mut Process, _: &[Eterm]) -> BifResult {
    let creation = local_node_identity().1;
    Ok(if creation == 0 {
        Eterm::UNDEFINED
    } else {
        heap::make_int(p, i64::from(creation))
    })
}

pub(crate) fn get_dflags(p: &mut Process, _: &[Eterm]) -> BifResult {
    let defaults = heap::make_int_i128(p, i128::from(BEAMRT_DFLAGS));
    let mandatory = heap::make_int_i128(p, i128::from(DFLAGS_MANDATORY));
    let rejectable = heap::make_int_i128(p, i128::from(BEAMRT_DFLAGS & !DFLAGS_MANDATORY));
    Ok(heap::make_tuple(
        p,
        &[
            atom("erts_dflags"),
            defaults,
            mandatory,
            defaults,
            rejectable,
            Eterm::small(0),
        ],
    ))
}

pub(crate) fn new_connection(p: &mut Process, a: &[Eterm]) -> BifResult {
    named(a[0])
        .filter(|_| a[0] != Eterm(local_node_identity().0))
        .ok_or_else(Exc::badarg)?;
    let mut table = table();
    let entry = table.peers.entry(a[0]).or_default();
    entry.start();
    Ok(entry.handle(p))
}

pub(crate) fn abort_pending(_: &mut Process, a: &[Eterm]) -> BifResult {
    let (id, generation) = handle_parts(a[1]).ok_or_else(Exc::badarg)?;
    let mut table = table();
    let entry = table
        .peers
        .get_mut(&a[0])
        .filter(|e| e.id == id)
        .ok_or_else(Exc::badarg)?;
    if entry.generation == generation {
        if entry.controller.is_some() {
            return Ok(Eterm::FALSE);
        }
        let broken = entry.finish();
        drop(table);
        broken.deliver();
    }
    Ok(Eterm::TRUE)
}

pub(crate) fn create_channel(p: &mut Process, a: &[Eterm]) -> BifResult {
    let badarg = atom("badarg");
    let node = a[0];
    let controller = a[1];
    let driver = crate::port::inet_driver(controller);
    if !a[2].is_tuple()
        || driver.is_none() && !scheduler::is_alive(controller)
        || named(node).is_none()
        || a[0] == Eterm(local_node_identity().0)
    {
        return Ok(badarg);
    }
    let [flags, creation] = a[2].tuple_elems() else {
        return Ok(badarg);
    };
    let Some(flags) = flags
        .unsigned_u64()
        .filter(|f| f & DFLAGS_MANDATORY == DFLAGS_MANDATORY)
    else {
        return Ok(badarg);
    };
    if creation
        .unsigned_u64()
        .and_then(|n| u32::try_from(n).ok())
        .is_none()
    {
        return Ok(badarg);
    }
    let (kernel, key) = {
        let mut table = table();
        let Some(kernel) = table.kernel else {
            return Ok(badarg);
        };
        if table
            .peers
            .values()
            .any(|entry| entry.controller == Some(controller))
        {
            return Ok(badarg);
        }
        let entry = table.peers.entry(node).or_default();
        if entry.controller.is_some() {
            return Ok(badarg);
        }
        entry.start();
        entry.controller = Some(controller);
        entry.flags = flags;
        (kernel, (entry.id, entry.generation))
    };
    let receiver = if let Some(driver) = driver {
        let service = Receiver { driver: Arc::clone(&driver), node, key };
        let (cell, _) = scheduler::make_process(
            crate::process::Entry::Port(Some(Box::new(service))),
            &scheduler::SpawnOpts::default(),
            Some(p),
        );
        let receiver = cell.pid();
        scheduler::enqueue(cell);
        if !driver.attach_distribution(receiver) {
            let broken = table()
                .peers
                .get_mut(&node)
                .filter(|e| (e.id, e.generation) == key)
                .map(Entry::finish);
            if let Some(broken) = broken {
                broken.deliver();
            }
            scheduler::send_exit(controller, receiver, Eterm::KILL, false);
            return Ok(badarg);
        }
        Some(receiver)
    } else {
        None
    };
    let caller = p.pid();
    let queued = {
        let mut table = table();
        let Some(entry) = table
            .peers
            .get_mut(&node)
            .filter(|e| e.controller == Some(controller))
        else {
            return Ok(badarg);
        };
        entry.pending = false;
        entry.port_receiver = receiver;
        entry.input = receiver.or(Some(controller));
        let queued = !entry.outgoing.is_empty();
        table.node_event(
            node,
            Eterm::small(i64::from(key.1)),
            NodeType::of(flags),
            None,
        );
        queued
    };
    scheduler::send_external(kernel, |f| {
        heap::make_tuple(f, &[atom("dist_ctrlr"), controller, node, caller])
    });
    if let Some(who) = receiver.filter(|_| queued) {
        notify(who);
    }
    if controller.is_local_pid() && controller != caller {
        let reply = scheduler::new_ref_id();
        scheduler::send_external(caller, |f| {
            let result = make_handle(f, key.0, key.1);
            let reference = heap::make_ref(f, reply, 0);
            heap::make_tuple(f, &[reference, result])
        });
        let reference = heap::make_ref(p, reply, 0);
        return Ok(heap::make_tuple(p, &[atom("message"), reference]));
    }
    let handle = make_handle(p, key.0, key.1);
    Ok(heap::make_tuple(p, &[Eterm::OK, handle]))
}

/// The process that reads a port-controlled connection. Invariant: the connection never
/// outlives its reader. Whatever ends the read loop (the reader killed, the socket gone, a
/// frame that cannot be decoded or acted on, a write that fails), the reader then exits, and
/// its exit takes the connection down ([`owner_exited`]: the port closes with
/// `noconnection`), so every node sees `nodedown` and no later frame is silently dropped. A
/// frame the node cannot act on first kills the controller, as OTP's
/// `erts_kill_dist_connection` on bad distribution data (`dist.c`), so the port's links see
/// `killed` there; on the other ends the port's own `noconnection` stays.
pub struct Receiver {
    driver: Arc<Driver>,
    node: Eterm,
    key: (u64, u32),
}

pub(crate) extern "C" fn port_entry(ctx: *mut crate::ProcessCtx) -> u64 {
    use crate::asm_ctx::{drive, Step};
    let step = |_| {
        let p = unsafe { crate::process::from_ctx(ctx) };
        let crate::process::Entry::Port(state) = &mut p.entry else { unreachable!() };
        let receiver = state.take().expect("port receiver");
        let Receiver { driver, node, key } = &*receiver;
        match read_connection(p, driver, *node, *key) {
            None => {
                p.entry = crate::process::Entry::Port(Some(receiver));
                Step::Suspend
            }
            Some(bad_frame) => {
                let (node, key) = (*node, *key);
                drop(receiver);
                if bad_frame {
                    kill_connection(p.pid(), node, key);
                }
                Step::Done(Eterm::NORMAL.0)
            }
        }
    };
    unsafe { drive(ctx, None, step) }
}

/// Takes down connection `key` to `node` (if it is still the current one) by killing its
/// controller, as OTP's `erts_kill_dist_connection`: the controller's exit ends the
/// connection, so every node sees `nodedown`.
fn kill_connection(from: Eterm, node: Eterm, key: (u64, u32)) {
    let controller = table()
        .peers
        .get_mut(&node)
        .filter(|e| (e.id, e.generation) == key)
        .and_then(|e| {
            e.exiting = true;
            e.controller
        });
    if let Some(controller) = controller {
        scheduler::send_exit(from, controller, Eterm::KILL, false);
    }
}

/// Reads and writes connection `key` until it waits (None) or ends: `true` when it ended on a frame the node
/// cannot act on.
fn read_connection(
    proc: &mut Process,
    driver: &Arc<Driver>,
    node: Eterm,
    key: (u64, u32),
) -> Option<bool> {
    loop {
        scheduler::fetch_signals(proc);
        if proc.pending_exit.is_some() {
            return Some(false);
        }
        if proc.mbox.peek().is_none() {
            proc.yield_reason = crate::process::Y_WAIT;
            return None;
        }
        let message = scheduler::recv_remove(proc);
        if message == atom("dist_input") {
            let mut drained = 0;
            for _ in 0..32 {
                let Some(bytes) = driver.receive_distribution() else {
                    if !driver.distribution_attached() {
                        return Some(false);
                    }
                    break;
                };
                drained += 1;
                if let Some(entry) = table()
                    .peers
                    .get_mut(&node)
                    .filter(|e| (e.id, e.generation) == key)
                {
                    entry.received = entry.received.saturating_add(1);
                }
                if receive_frame(node, &bytes).is_err() {
                    return Some(true);
                }
            }
            if drained == 32 {
                scheduler::deliver_owned(
                    proc.pid(),
                    heap::OwnedTerm::immediate(atom("dist_input")),
                );
            }
        } else if message == atom("dist_data") {
            for _ in 0..32 {
                let Some(bytes) = take_outbound(node, key) else {
                    break;
                };
                if !driver.send_distribution(bytes) {
                    return Some(false);
                }
            }
            if table()
                .peers
                .get(&node)
                .is_some_and(|e| !e.outgoing.is_empty())
            {
                notify(proc.pid());
            }
        }
    }
}

fn take_outbound(node: Eterm, key: (u64, u32)) -> Option<Vec<u8>> {
    let mut table = table();
    let entry = table
        .peers
        .get_mut(&node)
        .filter(|e| (e.id, e.generation) == key)?;
    entry.take_outbound()
}

fn owned(table: &mut Table, who: Eterm, handle: Eterm) -> Result<&mut Entry, Exc> {
    table
        .peers
        .values_mut()
        .find(|entry| entry.controller == Some(who))
        .ok_or_else(|| Exc::error(atom("notsup")))
        .and_then(|entry| {
            if entry.is_handle(handle) {
                Ok(entry)
            } else {
                Err(Exc::badarg())
            }
        })
}

pub(crate) fn get_opt(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut table = table();
    let entry = owned(&mut table, p.pid(), a[0])?;
    if a[1] != atom("get_size") {
        return Err(Exc::badarg());
    }
    Ok(Eterm::from_bool(entry.get_size))
}

pub(crate) fn set_opt(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut table = table();
    let entry = owned(&mut table, p.pid(), a[0])?;
    if a[1] != atom("get_size") || !matches!(a[2], Eterm::TRUE | Eterm::FALSE) {
        return Err(Exc::badarg());
    }
    let previous = std::mem::replace(&mut entry.get_size, a[2] == Eterm::TRUE);
    Ok(Eterm::from_bool(previous))
}

pub(crate) fn input_handler(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut table = table();
    let entry = table
        .peers
        .values_mut()
        .find(|entry| entry.is_handle(a[0]))
        .ok_or_else(|| Exc::error(atom("notsup")))?;
    if entry.controller != Some(p.pid()) && !entry.controller.is_some_and(Eterm::is_local_port)
        || !a[1].is_local_pid()
    {
        return Err(Exc::badarg());
    }
    entry.input = Some(a[1]);
    Ok(Eterm::OK)
}

fn notify(who: Eterm) {
    scheduler::deliver_owned(who, heap::OwnedTerm::immediate(atom("dist_data")));
}

pub(crate) fn get_data_notification(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut table = table();
    let entry = owned(&mut table, p.pid(), a[0])?;
    if entry.outgoing.is_empty() {
        entry.notify = true;
    } else {
        drop(table);
        notify(p.pid());
    }
    Ok(Eterm::OK)
}

pub(crate) fn get_data(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut table = table();
    let entry = owned(&mut table, p.pid(), a[0])?;
    let Some(bytes) = entry.take_outbound() else {
        return Ok(atom("none"));
    };
    let with_size = entry.get_size;
    drop(table);
    let len = bytes.len() as i64;
    let data = heap::make_binary_from_vec(p, bytes);
    let iovec = heap::make_list(p, &[data]);
    Ok(if with_size {
        heap::make_tuple(p, &[Eterm::small(len), iovec])
    } else {
        iovec
    })
}

pub(crate) fn get_stat(p: &mut Process, a: &[Eterm]) -> BifResult {
    let (received, sent, bytes) = {
        let table = table();
        let entry = table
            .peers
            .values()
            .find(|entry| entry.is_handle(a[0]))
            .ok_or_else(Exc::badarg)?;
        (entry.received, entry.sent, entry.bytes)
    };
    let received = heap::make_int_i128(p, i128::from(received));
    let sent = heap::make_int_i128(p, i128::from(sent));
    let bytes = heap::make_int_i128(p, i128::from(bytes));
    Ok(heap::make_tuple(p, &[Eterm::OK, received, sent, bytes]))
}

fn ensure_peer(node: Eterm) -> Option<u64> {
    let table_lock = TABLE.get()?;
    let mut table = table_lock.lock().unwrap_or_else(|e| e.into_inner());
    let kernel = table.kernel?;
    let entry = table.peers.entry(node).or_default();
    if entry.start() {
        let (id, generation) = (entry.id, entry.generation);
        drop(table);
        scheduler::send_external(kernel, |f| {
            let handle = make_handle(f, id, generation);
            heap::make_tuple(f, &[atom("auto_connect"), node, handle])
        });
        return Some(0);
    }
    Some(entry.flags)
}

fn enqueue(node: Eterm, body: Vec<u8>) -> bool {
    let mut table = table();
    let Some(entry) = table.peers.get_mut(&node) else {
        return false;
    };
    if !entry.pending && entry.controller.is_none() {
        return false;
    }
    let was_empty = entry.outgoing.is_empty();
    entry.bytes += body.len() as u64;
    entry.outgoing.push_back(body);
    let who = if entry.port_receiver.is_some() {
        entry.port_receiver.filter(|_| was_empty)
    } else if std::mem::take(&mut entry.notify) {
        entry.controller
    } else {
        None
    };
    drop(table);
    if let Some(who) = who {
        notify(who);
    }
    true
}

fn transmit(node: Eterm, control: &Control, payload: Option<nh::Term>) -> bool {
    encode_payload(control, payload).is_ok_and(|bytes| enqueue(node, bytes))
}

/// Sends a control message without payload over the connection to `node`, if there is one.
fn send_control(node: Eterm, build: impl FnOnce(&mut nh::Heap) -> Control) -> bool {
    let mut h = nh::Heap::new();
    let control = build(&mut h);
    transmit(node, &control, None)
}

/// The node of `pid` when it is a process of another node.
fn pid_node(pid: Eterm) -> Option<Eterm> {
    if !pid.is_boxed() {
        return None;
    }
    match boxed_view(pid) {
        BoxedView::ExtPid { node, .. } => Some(node),
        _ => None,
    }
}

/// Whether `node` is this node's name: a pid of it that is not local is of an earlier
/// incarnation (another creation), and so is not alive.
fn is_own_name(node: Eterm) -> bool {
    node == Eterm(local_node_identity().0)
}

/// Records a link or monitor on the connection to `node`, setting one up as a send does
/// (`auto_connect`). False when there is none and none can be set up (this node is not
/// distributed, or `node` is not a node name).
fn on_connection(node: Eterm, record: impl FnOnce(&mut Entry)) -> bool {
    if named(node).is_none() || ensure_peer(node).is_none() {
        return false;
    }
    let mut table = table();
    match table
        .peers
        .get_mut(&node)
        .filter(|entry| entry.pending || entry.controller.is_some())
    {
        Some(entry) => {
            record(entry);
            true
        }
        None => false,
    }
}

fn forget_link(node: Eterm, local: Eterm, remote: Eterm) {
    if let Some(entry) = table().peers.get_mut(&node) {
        entry.links.forget(crate::term::hash_term(remote, local.0), |link| {
            link.local == local && crate::term::eq_exact(link.remote.term, remote)
        });
    }
}

/// `link/1` from local process `from` to `to`, a process of another node (`DOP_LINK`).
/// The link is kept on the connection, so that the connection going down ends it with
/// `noconnection`. `Err` is the reason of the link exit `from` gets at once: `noproc` for a
/// pid of an earlier incarnation of this node, `noconnection` when the node cannot be
/// reached.
pub(crate) fn link(from: Eterm, to: Eterm) -> Result<(), Eterm> {
    let node = pid_node(to).ok_or_else(|| atom("noproc"))?;
    if is_own_name(node) {
        return Err(atom("noproc"));
    }
    let remote = OwnedTerm::copy_of(to);
    if !on_connection(node, |entry| entry.links.push(RemoteLink { local: from, remote })) {
        return Err(atom("noconnection"));
    }
    // Should the connection go down before the frame is out, it has already ended the link.
    send_control(node, |h| Control::Link {
        from: from.0,
        to: to_nif(to, h),
    });
    Ok(())
}

/// `unlink/1` of a linked process of another node (`DOP_UNLINK_ID`). The link is gone on
/// this side at once; the `DOP_UNLINK_ID_ACK` that answers carries nothing to act on, as a
/// link exit from `to` for the old link finds no link.
pub(crate) fn unlink(from: Eterm, to: Eterm) {
    let Some(node) = pid_node(to) else { return };
    forget_link(node, from, to);
    let id = scheduler::new_ref_id();
    send_control(node, |h| Control::UnlinkId {
        id: h.uint(id),
        from: from.0,
        to: to_nif(to, h),
    });
}

/// An exit signal from local `from` to `to`, a process of another node: a link exit
/// (`DOP_EXIT`) when `from` exits or answers a link it cannot take, or `exit/2`
/// (`DOP_EXIT2`), which sets up a connection as a send does.
pub(crate) fn exit(from: Eterm, to: Eterm, reason: Eterm, link: bool) {
    let Some(node) = pid_node(to).filter(|&node| !is_own_name(node)) else {
        return;
    };
    if link {
        forget_link(node, from, to);
    } else if named(node).is_none() || ensure_peer(node).is_none() {
        return;
    }
    send_control(node, |h| {
        let (from, to, reason) = (to_nif(from, h), to_nif(to, h), to_nif(reason, h));
        if link {
            Control::Exit { from, to, reason }
        } else {
            Control::Exit2 { from, to, reason }
        }
    });
}

/// `group_leader(Leader, Pid)` for `to`, a process of another node (`DOP_GROUP_LEADER`), which
/// sets up a connection as a send does. `true` whether or not the node is reached, as in OTP;
/// `badarg` for a pid of an earlier incarnation of this node.
pub(crate) fn group_leader(leader: Eterm, to: Eterm) -> BifResult {
    let node = pid_node(to)
        .filter(|&node| !is_own_name(node))
        .ok_or_else(Exc::badarg)?;
    if named(node).is_some() && ensure_peer(node).is_some() {
        send_control(node, |h| Control::GroupLeader {
            from: to_nif(leader, h),
            to: to_nif(to, h),
        });
    }
    Ok(Eterm::TRUE)
}

/// `monitor(process, Target)` of local `watcher` for `target`, a process of another node
/// or the `{Name, Node}` of one (`DOP_MONITOR_P`, with the pid or the name). `Err` is the
/// reason of the `'DOWN'` the watcher gets at once, as for [`link`].
pub(crate) fn monitor(watcher: Eterm, ref_id: u64, target: Eterm) -> Result<(), Eterm> {
    let (node, watched) = match pid_node(target) {
        Some(node) => (node, target),
        None => match target.tuple_elems() {
            [name, node] => (*node, *name),
            _ => return Err(atom("noproc")),
        },
    };
    if is_own_name(node) {
        return Err(atom("noproc"));
    }
    if !on_connection(node, |entry| { entry.monitors.insert((watcher.0, ref_id), 0); }) {
        return Err(atom("noconnection"));
    }
    let reference = OwnedTerm::build(|f| heap::make_ref(f, ref_id, watcher.pid_id()));
    send_control(node, |h| Control::MonitorP {
        from: watcher.0,
        to_proc: to_nif(watched, h),
        reference: to_nif(reference.term, h),
    });
    Ok(())
}

/// `demonitor/1` of a monitor on a process (or name) of another node (`DOP_DEMONITOR_P`).
pub(crate) fn demonitor(watcher: Eterm, ref_id: u64, target: Eterm) {
    let (node, watched) = match pid_node(target) {
        Some(node) => (node, target),
        None => match target.tuple_elems() {
            [name, node] => (*node, *name),
            _ => return,
        },
    };
    let connected = {
        let mut table = table();
        let entry = table.peers.get_mut(&node);
        entry.map(|entry| {
            entry.monitors.remove(&(watcher.0, ref_id));
        })
    };
    if connected.is_none() {
        return;
    }
    let reference = OwnedTerm::build(|f| heap::make_ref(f, ref_id, watcher.pid_id()));
    send_control(node, |h| Control::DemonitorP {
        from: watcher.0,
        to_proc: to_nif(watched, h),
        reference: to_nif(reference.term, h),
    });
}

/// Sends `msg` to `dest` of another node: `Some(true)` when sent (or dropped, as a send to
/// a node whose connection goes down drops it), `Some(false)` for a destination that is not
/// one, `None` when `connect` is false (`noconnect`) and there is no connection to its node.
pub(crate) fn send_remote(sender: Eterm, dest: Eterm, msg: Eterm, connect: bool) -> Option<bool> {
    let (node, name) = if dest.is_tuple() {
        match dest.tuple_elems() {
            [name, node] if name.is_atom() && node.is_atom() => (*node, Some(*name)),
            _ => return Some(false),
        }
    } else if dest.is_boxed() {
        use crate::term::BoxedView;
        match crate::term::boxed_view(dest) {
            BoxedView::ExtPid { node, .. } | BoxedView::ExtRef { node, .. } => (node, None),
            _ => return Some(false),
        }
    } else {
        return Some(false);
    };
    if named(node).is_none() {
        return Some(false);
    }
    let peer = if connect {
        ensure_peer(node).map(Some)
    } else {
        existing_peer(node)
    };
    let flags = match peer {
        // Not distributed: OTP's `NOT_ALIVE`, dropped (`ok`) or, with `noconnect`, `noconnect`
        // (`bif.c` `remote_send`).
        None if connect => return Some(true),
        None | Some(None) => return None,
        Some(Some(flags)) => flags,
    };
    if !sender.is_local_pid() {
        return Some(false);
    }
    let mut h = nh::Heap::new();
    let control = match name {
        Some(name) => Control::RegSend {
            from: sender.0,
            to_name: name.0,
        },
        None if dest.is_pid() => {
            let to = to_nif(dest, &mut h);
            if flags & DFLAG_SEND_SENDER != 0 {
                Control::SendSender { from: sender.0, to }
            } else {
                Control::Send { to }
            }
        }
        None if flags & DFLAG_ALIAS != 0 => {
            let alias = to_nif(dest, &mut h);
            Control::AliasSend {
                from: sender.0,
                alias,
            }
        }
        _ => return Some(false),
    };
    let Ok(bytes) = encode_payload(&control, Some(to_nif(msg, &mut h))) else {
        return Some(false);
    };
    // The connection can go down after `ensure_peer` saw it: the message is then dropped, as
    // OTP drops a message to a node whose connection is gone, and the send does not fail.
    let _ = enqueue(node, bytes);
    Some(true)
}

/// The flags of the connection to `node` without setting one up: `None` when this node is
/// not distributed, `Some(None)` when there is no usable connection ([`Entry::usable`]).
fn existing_peer(node: Eterm) -> Option<Option<u64>> {
    let table = TABLE.get()?.lock().unwrap_or_else(|e| e.into_inner());
    table.kernel?;
    Some(
        table
            .peers
            .get(&node)
            .filter(|entry| entry.usable())
            .map(|entry| entry.flags),
    )
}

pub(crate) fn put_data(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut bytes = Vec::new();
    crate::binary::flatten_iolist(a[1], &mut bytes).map_err(|_| Exc::badarg())?;
    let (node, key) = {
        let mut table = table();
        let (node, entry) = table
            .peers
            .iter_mut()
            .find(|(_, entry)| entry.is_handle(a[0]))
            .ok_or_else(Exc::badarg)?;
        if entry.input != Some(p.pid()) {
            return Err(Exc::error(atom("notsup")));
        }
        entry.received = entry.received.saturating_add(1);
        (*node, (entry.id, entry.generation))
    };
    // A frame this runtime cannot act on takes the connection down here, whatever the
    // controller does with the result: the call itself returns `ok`, as OTP's
    // `dist_ctrl_put_data/2` ignores `erts_net_message` failures after killing the connection.
    if receive_frame(node, &bytes).is_err() {
        kill_connection(p.pid(), node, key);
    }
    Ok(Eterm::OK)
}

/// Acts on one frame from `node`. `Err` for a frame this runtime cannot decode or act on, as
/// OTP's `erts_net_message` `invalid_message`: the caller then takes the connection down.
/// Acts on one frame from `node`. Nothing is built on the heap of the process that reads
/// the connection (the reader of a port connection is a Rust process, which never collects):
/// what a frame carries goes, copied, to the processes it is for.
fn receive_frame(node: Eterm, bytes: &[u8]) -> BifResult {
    if bytes.is_empty() {
        return Ok(Eterm::OK);
    }
    let packet = decode_payload(bytes).map_err(|_| Exc::badarg())?;
    let invalid = || Exc::error(atom("notsup"));
    // A process of the sending node, as `dist.c` checks each sender against the entry.
    let of_node = |pid: u64| pid_node(Eterm(pid)) == Some(node);
    let owned = |t: u64| OwnedTerm::copy_of(Eterm(t));
    match packet.control {
        Control::Send { to } | Control::SendSender { to, .. } => {
            let dest = Eterm(to);
            if dest.is_local_pid() {
                if let Some(data) = packet.payload {
                    scheduler::send_external(dest, |f| from_nif(data, f));
                }
            }
        }
        Control::RegSend { to_name, .. } => {
            if let Some(data) = packet.payload {
                scheduler::send_external(Eterm(to_name), |f| from_nif(data, f));
            }
        }
        Control::AliasSend { alias, .. } => {
            if !Eterm(alias).is_ref() {
                return Err(invalid());
            }
            if let Some(data) = packet.payload {
                let msg = OwnedTerm::build(|f| from_nif(data, f));
                scheduler::deliver_alias(Eterm(alias), msg);
            }
        }
        Control::Link { from, to } => {
            if !of_node(from) {
                return Err(invalid());
            }
            let to = Eterm(to);
            let linked = to.is_local_pid() && {
                let mut table = table();
                let entry = table.peers.get_mut(&node);
                match entry.filter(|_| scheduler::is_alive(to)) {
                    Some(entry) => {
                        let remote = owned(from);
                        entry.links.push(RemoteLink { local: to, remote });
                        true
                    }
                    None => false,
                }
            };
            if linked {
                // Should `to` exit before it takes the signal, its exit ends the link here.
                scheduler::deliver_remote(to, RemoteSignal::Link { from: owned(from) });
            } else if to.is_local_pid() || pid_node(to).is_some_and(is_own_name) {
                send_control(node, |h| Control::Exit {
                    from: to_nif(to, h),
                    to: from,
                    reason: atom("noproc").0,
                });
            } else {
                return Err(invalid());
            }
        }
        Control::UnlinkId { id, from, to } => {
            if !of_node(from) {
                return Err(invalid());
            }
            let to = Eterm(to);
            if to.is_local_pid() {
                forget_link(node, to, Eterm(from));
                scheduler::deliver_remote(to, RemoteSignal::Unlink { from: owned(from) });
                send_control(node, |h| Control::UnlinkIdAck {
                    id: to_nif(Eterm(id), h),
                    from: to.0,
                    to: to_nif(Eterm(from), h),
                });
            } else if !pid_node(to).is_some_and(is_own_name) {
                return Err(invalid());
            }
        }
        Control::UnlinkIdAck { from, .. } => {
            if !of_node(from) {
                return Err(invalid());
            }
        }
        Control::Exit { from, to, reason } | Control::Exit2 { from, to, reason } => {
            let link = matches!(packet.control, Control::Exit { .. });
            remote_exit(node, from, to, owned(reason), link)?;
        }
        Control::PayloadExit { from, to } | Control::PayloadExit2 { from, to } => {
            let link = matches!(packet.control, Control::PayloadExit { .. });
            let reason = packet.payload.ok_or_else(invalid)?;
            remote_exit(node, from, to, owned(reason), link)?;
        }
        Control::MonitorP {
            from,
            to_proc,
            reference,
        } => {
            if !of_node(from) || !Eterm(reference).is_ref() {
                return Err(invalid());
            }
            let watched = Eterm(to_proc);
            let target = if watched.is_local_pid() {
                Some(watched)
            } else if watched.is_atom() {
                scheduler::whereis(watched).filter(|pid| pid.is_local_pid())
            } else if pid_node(watched).is_some_and(is_own_name) {
                None
            } else {
                return Err(invalid());
            };
            let monitored = target.is_some_and(|target| {
                let mut table = table();
                match table.peers.get_mut(&node).filter(|_| scheduler::is_alive(target)) {
                    Some(entry) => {
                        entry.monitored.push(Monitored {
                            target,
                            watched: owned(to_proc),
                            watcher: owned(from),
                            reference: owned(reference),
                        });
                        true
                    }
                    None => false,
                }
            });
            if !monitored {
                send_control(node, |_| Control::MonitorPExit {
                    from_proc: to_proc,
                    to: from,
                    reference,
                    reason: atom("noproc").0,
                });
            }
        }
        Control::DemonitorP {
            from, reference, ..
        } => {
            if !of_node(from) || !Eterm(reference).is_ref() {
                return Err(invalid());
            }
            if let Some(entry) = table().peers.get_mut(&node) {
                entry.monitored.forget(monitor_hash(Eterm(from), Eterm(reference)), |m| {
                    crate::term::eq_exact(m.reference.term, Eterm(reference))
                        && crate::term::eq_exact(m.watcher.term, Eterm(from))
                });
            }
        }
        Control::MonitorPExit {
            from_proc,
            to,
            reference,
            reason,
        } => remote_down(node, from_proc, to, reference, owned(reason))?,
        Control::PayloadMonitorPExit {
            from_proc,
            to,
            reference,
        } => {
            let reason = packet.payload.ok_or_else(invalid)?;
            remote_down(node, from_proc, to, reference, owned(reason))?;
        }
        Control::GroupLeader { from, to } => {
            let (leader, to) = (Eterm(from), Eterm(to));
            if !leader.is_pid() || !to.is_pid() {
                return Err(invalid());
            }
            if to.is_local_pid() {
                crate::process_request::send_group_leader(leader, to);
            }
        }
        Control::SpawnRequest {
            req_id,
            from,
            group_leader,
            mfa: (m, f, arity),
            opts,
        } => {
            if !of_node(from) || !Eterm(req_id).is_ref() || !Eterm(group_leader).is_pid() {
                return Err(invalid());
            }
            let args = packet.payload.map(Eterm).filter(|a| a.is_list() || a.is_nil());
            let request = RemoteSpawn {
                node,
                req_id,
                from,
                leader: group_leader,
                mfa: (Eterm(m), Eterm(f), arity),
                args: args.ok_or_else(invalid)?,
            };
            request.spawn(Eterm(opts)).ok_or_else(invalid)?;
        }
        Control::SpawnReply {
            req_id,
            to,
            flags,
            result,
        } => spawn_reply(node, Eterm(req_id), Eterm(to), flags, owned(result))?,
        _ => return Err(Exc::error(atom("notsup"))),
    }
    Ok(Eterm::OK)
}

/// A link exit (`DOP_EXIT`) or `exit/2` signal (`DOP_EXIT2`) from process `from` of `node`
/// to `to`.
fn remote_exit(node: Eterm, from: u64, to: u64, reason: OwnedTerm, link: bool) -> Result<(), Exc> {
    let (from, to) = (Eterm(from), Eterm(to));
    if pid_node(from) != Some(node) {
        return Err(Exc::error(atom("notsup")));
    }
    if !to.is_local_pid() {
        // An `exit/2` to an earlier incarnation of this node finds no process.
        return if !link && pid_node(to).is_some_and(is_own_name) {
            Ok(())
        } else {
            Err(Exc::error(atom("notsup")))
        };
    }
    if link {
        forget_link(node, to, from);
    }
    let from = OwnedTerm::copy_of(from);
    scheduler::deliver_remote(to, RemoteSignal::Exit { from, reason, link });
    Ok(())
}

/// `DOP_MONITOR_P_EXIT`: the process (or name) `watched` of `node` that local `watcher`
/// monitors with `reference` is gone.
fn remote_down(
    node: Eterm,
    watched: u64,
    watcher: u64,
    reference: u64,
    reason: OwnedTerm,
) -> Result<(), Exc> {
    let (watched, watcher, reference) = (Eterm(watched), Eterm(watcher), Eterm(reference));
    if !reference.is_ref() || (pid_node(watched).is_none() && !watched.is_atom()) {
        return Err(Exc::error(atom("notsup")));
    }
    if !watcher.is_local_pid() {
        return if pid_node(watcher).is_some_and(is_own_name) {
            Ok(())
        } else {
            Err(Exc::error(atom("notsup")))
        };
    }
    if reference.is_local_ref() {
        let ref_id = reference.word(0);
        if let Some(entry) = table().peers.get_mut(&node) {
            entry.monitors.remove(&(watcher.0, ref_id));
        }
        scheduler::remote_monitor_down(watcher, ref_id, reason);
    }
    Ok(())
}

/// `DOP_SPAWN_REQUEST` `req_id` from process `from` of `node`: spawn `M:F(Args)` here.
struct RemoteSpawn {
    node: Eterm,
    req_id: u64,
    from: u64,
    leader: u64,
    mfa: (Eterm, Eterm, u8),
    args: Eterm,
}

impl RemoteSpawn {
    /// Spawns the process and sends the reply: the new process and the
    /// `ERTS_DIST_SPAWN_FLAG_*` of the link and monitor it holds with `from`, or the error
    /// reason. `None` for options that are not a list, which make the frame invalid
    /// (`dist.c`: `erts_parse_spawn_opts` > 1).
    ///
    /// As in `erl_create_process`, the link and the monitor are with the requester `from`,
    /// set up before the process first runs and kept on the connection, so that its going
    /// down ends them (`noconnection`); the reply goes out before the process first runs, so
    /// that nothing the process sends overtakes it. Nothing is built on the heap of the
    /// process that reads the connection: the arguments are copied once, into the new process.
    fn spawn(self, options: Eterm) -> Option<()> {
        options.proper_list_len()?;
        let mut opts = scheduler::SpawnOpts::default();
        let mut badopt = false;
        for option in options.list_iter() {
            badopt |= !matches!(crate::exports::spawn_option(&mut opts, option), Ok(true));
        }
        if let Some(max_heap_raw) = opts.max_heap_raw {
            let max_heap = crate::max_heap::MaxHeap::from_raw(max_heap_raw);
            badopt |= max_heap.size() != 0 && max_heap.size() < opts.min_heap;
        }
        // Monitor options are the requester's: OTP sends plain `monitor`, and a peer that sends
        // `{monitor, Opts}` gets it accepted as `monitor` (`erts_parse_spawn_opts` takes it;
        // the tag and the alias would act on the requester's node only). What `spawn_option`
        // parsed from them points into the frame's heap: none of it stays in `opts`.
        let (link, monitor) = (opts.link, opts.monitor);
        (opts.link, opts.monitor) = (false, false);
        (opts.monitor_tag, opts.monitor_alias, opts.monitor_priority) = (None, None, false);
        let reply = |result: Eterm, flags: i64| {
            let to = self.from;
            let req_id = self.req_id;
            transmit(self.node, &Control::SpawnReply { req_id, to, flags, result: result.0 }, None)
        };
        if badopt {
            reply(atom("badopt"), 0);
            return Some(());
        }
        let (m, f, arity) = self.mfa;
        if self.args.proper_list_len() != Some(usize::from(arity)) {
            reply(atom("badarg"), 0);
            return Some(());
        }
        let link_flag = if link { SPAWN_FLAG_LINK } else { 0 };
        let monitor_flag = if monitor { SPAWN_FLAG_MONITOR } else { 0 };
        let mfa = OwnedTerm::build(|h| {
            let args = heap::copy_term(self.args, h);
            heap::make_tuple(h, &[m, f, args])
        });
        let from = Eterm(self.from);
        let mut connected = false;
        let spawned = crate::exports::spawn_remote(mfa.term, opts, Eterm(self.leader), |child| {
            let me = child.pid();
            if link {
                let OwnedTerm { term, frag } = OwnedTerm::copy_of(from);
                child.attach_frag(frag);
                child.add_link(term, None);
            }
            let mut table = table();
            let Some(entry) = table.peers.get_mut(&self.node).filter(|e| e.usable()) else {
                return;
            };
            connected = true;
            if link {
                let remote = OwnedTerm::copy_of(from);
                entry.links.push(RemoteLink { local: me, remote });
            }
            if monitor {
                entry.monitored.push(Monitored {
                    target: me,
                    watched: OwnedTerm::immediate(me),
                    watcher: OwnedTerm::copy_of(from),
                    reference: OwnedTerm::copy_of(Eterm(self.req_id)),
                });
            }
            drop(table);
            reply(me, link_flag | monitor_flag);
        });
        // At the process limit OTP replies `system_limit` to the requester (`erl_create_process`).
        let Some(child) = spawned else {
            reply(atom("system_limit"), 0);
            return Some(());
        };
        if link && !connected {
            // The connection went down as the process was made: the link it took ends.
            let signal = RemoteSignal::Exit {
                from: OwnedTerm::copy_of(from),
                reason: OwnedTerm::immediate(atom("noconnection")),
                link: true,
            };
            scheduler::deliver_remote(child, signal);
        }
        Some(())
    }
}

/// `ERTS_DIST_SPAWN_FLAG_LINK` and `ERTS_DIST_SPAWN_FLAG_MONITOR` (`dist.h`): the link and
/// the monitor the new process of a spawn reply holds with the requester.
const SPAWN_FLAG_LINK: i64 = 1;
const SPAWN_FLAG_MONITOR: i64 = 2;

/// `DOP_SPAWN_REPLY`: the answer of `node` to spawn request `reference` of local `to`.
fn spawn_reply(
    node: Eterm,
    reference: Eterm,
    to: Eterm,
    flags: i64,
    result: OwnedTerm,
) -> Result<(), Exc> {
    let invalid = || Exc::error(atom("notsup"));
    let spawned = pid_node(result.term) == Some(node);
    // `dist.c` takes flags below 2^27, and acts on the two it knows.
    if !reference.is_ref() || !(spawned || result.term.is_atom()) || !(0..1 << 27).contains(&flags) {
        return Err(invalid());
    }
    if !to.is_local_pid() {
        return if pid_node(to).is_some_and(is_own_name) {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    if !reference.is_local_ref() {
        return Err(invalid());
    }
    let ref_id = reference.word(0);
    let mut table = table();
    // With no such request (the connection that carried it is gone, and its going down
    // answered it) the reply is stale, as in `handle_dist_spawn_reply`.
    let Some(entry) = table.peers.get_mut(&node) else {
        return Ok(());
    };
    let Some(mut spawn) = entry.spawns.remove(&(to.0, ref_id)) else {
        return Ok(());
    };
    let (link, monitor) = (
        spawned && spawn.link && flags & SPAWN_FLAG_LINK != 0,
        spawned && spawn.monitor && flags & SPAWN_FLAG_MONITOR != 0,
    );
    if let Some(reason) = spawn.ended.take() {
        // The requester is gone, or abandoned the request: what the new process holds with
        // it ends (OTP `handle_dist_spawn_reply_exiting`, and the `abandoned` exit).
        drop(table);
        if link {
            send_control(node, |h| Control::Exit {
                from: to.0,
                to: to_nif(result.term, h),
                reason: to_nif(reason.term, h),
            });
        }
        if monitor {
            send_control(node, |h| Control::DemonitorP {
                from: to.0,
                to_proc: to_nif(result.term, h),
                reference: to_nif(reference, h),
            });
        }
        return Ok(());
    }
    if link {
        let remote = OwnedTerm::copy_of(result.term);
        entry.links.push(RemoteLink { local: to, remote });
    }
    if monitor {
        entry.monitors.insert((to.0, ref_id), 0);
    }
    drop(table);
    (spawn.link, spawn.monitor) = (link, monitor);
    // Should `to` exit before it takes the signal, its exit ends the link and the monitor.
    scheduler::deliver_remote(to, spawn.reply(result));
    Ok(())
}

/// `spawn_request_abandon/1` of spawn request `ref_id` of `requester` to another node: `true`
/// when it is still pending. Its reply then ends the link the new process holds with
/// `abandoned`, and brings no message.
pub(crate) fn abandon_spawn(requester: Eterm, ref_id: u64) -> bool {
    let Some(table) = TABLE.get() else {
        return false;
    };
    let mut table = table.lock().unwrap_or_else(|e| e.into_inner());
    table
        .peers
        .values_mut()
        .filter_map(|entry| entry.spawns.get_mut(&(requester.0, ref_id)))
        .find(|s| s.ended.is_none())
        .map(|s| s.ended = Some(OwnedTerm::immediate(atom("abandoned"))))
        .is_some()
}

/// `erts_internal:dist_spawn_request/4`: spawn request of `p` to another node. The reply
/// (or the connection going down) brings the link and the monitor asked for and the reply
/// message, as OTP's spawn reply signal does (`dist.c` `erts_internal_dist_spawn_request_4`).
pub(crate) fn spawn_request(p: &mut Process, a: &[Eterm]) -> BifResult {
    let badarg = atom("badarg");
    let spawn_opt = a[3] == atom("spawn_opt");
    if !a[0].is_atom()
        || a[0] == Eterm(local_node_identity().0)
        || !a[1].is_tuple()
        || (!spawn_opt && a[3] != atom("spawn_request"))
    {
        return Ok(badarg);
    }
    let [module, function, args] = a[1].tuple_elems() else {
        return Ok(badarg);
    };
    let Some(arity) = args.proper_list_len().and_then(|n| u8::try_from(n).ok()) else {
        return Ok(badarg);
    };
    if !module.is_atom() || !function.is_atom() {
        return Ok(badarg);
    }
    let Some(options) = SpawnRequestOptions::parse(a[2], !spawn_opt) else {
        return Ok(badarg);
    };
    let id = scheduler::new_ref_id();
    let from = p.pid();
    let owner = if options.monitor { p.id } else { 0 };
    let reference = heap::make_ref(p, id, owner);
    if options.monitor {
        if let Some(mode) = options.monitor_alias {
            scheduler::install_monitor_alias(p, id, mode, options.monitor_priority);
        }
    }
    let tag = OwnedTerm::copy_of(options.tag);
    let pending = PendingSpawn {
        requester: from,
        ref_id: id,
        link: options.link,
        monitor: options.monitor,
        monitor_requested: options.monitor,
        monitor_tag: options.monitor_tag.map(OwnedTerm::copy_of),
        priority: options.monitor_priority,
        on_success: options.on_success.then(|| OwnedTerm::copy_of(tag.term)),
        on_error: options.on_error.then(|| OwnedTerm::copy_of(tag.term)),
        ended: None,
    };
    let refused = match ensure_peer(a[0]) {
        None => Some("noconnection"),
        Some(flags) if flags != 0 && flags & DFLAG_SPAWN == 0 => Some("notsup"),
        _ => None,
    };
    let failure = match refused {
        Some(reason) => Some((pending, reason)),
        None => send_spawn_request(p, a[0], pending, reference, &options, (module, function, arity), *args),
    };
    if let Some((pending, reason)) = failure {
        // The process's own signal queue keeps the reply after the request returns.
        scheduler::deliver_remote(from, pending.reply(OwnedTerm::immediate(atom(reason))));
    }
    Ok(if spawn_opt {
        heap::make_tuple(p, &[reference, Eterm::from_bool(options.monitor)])
    } else {
        reference
    })
}

/// Records `pending` on the connection to `node` and sends the request; on failure, the
/// request to answer at once and its reason.
fn send_spawn_request(
    p: &mut Process,
    node: Eterm,
    pending: PendingSpawn,
    reference: Eterm,
    options: &SpawnRequestOptions,
    (module, function, arity): (&Eterm, &Eterm, u8),
    args: Eterm,
) -> Option<(PendingSpawn, &'static str)> {
    let (from, id) = (pending.requester, pending.ref_id);
    let mut pending = Some(pending);
    on_connection(node, |entry| {
        entry.spawns.insert((from.0, id), pending.take().unwrap());
    });
    if let Some(pending) = pending {
        return Some((pending, "noconnection"));
    }
    let mut h = nh::Heap::new();
    let ctrl = Control::SpawnRequest {
        req_id: to_nif(reference, &mut h),
        from: from.0,
        group_leader: to_nif(crate::stdio::group_leader_of(p), &mut h),
        mfa: (module.0, function.0, arity),
        opts: options.wire(&mut h),
    };
    let payload = to_nif(args, &mut h);
    if transmit(node, &ctrl, Some(payload)) {
        return None;
    }
    // Not sent: take the request back, unless the connection going down answered it.
    let mut table = table();
    let spawns = &mut table.peers.get_mut(&node)?.spawns;
    Some((spawns.remove(&(from.0, id))?, "noconnection"))
}

/// The options of a spawn request this node sends (`erts_internal_dist_spawn_request_4`):
/// `reply_tag`, `reply` and the options of the monitor and the link are the requester's;
/// the rest go to the other node with a plain `link` and `monitor`.
struct SpawnRequestOptions {
    link: bool,
    monitor: bool,
    monitor_tag: Option<Eterm>,
    monitor_alias: Option<crate::process::AliasMode>,
    monitor_priority: bool,
    tag: Eterm,
    on_success: bool,
    on_error: bool,
    rest: Vec<Eterm>,
}

impl SpawnRequestOptions {
    /// `None` for a bad option list. `reply` options belong to `spawn_request` only.
    fn parse(options: Eterm, request: bool) -> Option<Self> {
        options.proper_list_len()?;
        let mut parsed = Self {
            link: false,
            monitor: false,
            monitor_tag: None,
            monitor_alias: None,
            monitor_priority: false,
            tag: atom("spawn_reply"),
            on_success: true,
            on_error: true,
            rest: Vec::new(),
        };
        for option in options.list_iter() {
            let (key, value) = match option.is_tuple().then(|| option.tuple_elems()) {
                Some(&[key, value]) => (key, value),
                _ => (Eterm::NIL, Eterm::NIL),
            };
            if option == atom("link") {
                parsed.link = true;
            } else if option == atom("monitor") {
                parsed.monitor = true;
            } else if key == atom("reply_tag") {
                parsed.tag = value;
            } else if key == atom("reply") {
                if !request {
                    return None;
                }
                (parsed.on_success, parsed.on_error) = match value {
                    v if v == atom("yes") => (true, true),
                    v if v == atom("no") => (false, false),
                    v if v == atom("error_only") => (false, true),
                    v if v == atom("success_only") => (true, false),
                    _ => return None,
                };
            } else if key == atom("monitor") {
                let (alias, tag, priority) = crate::bif_apps::parse_monitor_options(value).ok()?;
                parsed.monitor = true;
                (parsed.monitor_alias, parsed.monitor_tag) = (alias, tag);
                parsed.monitor_priority = priority;
            } else if key == atom("link") && value.is_nil() {
                parsed.link = true;
            } else if key == atom("link") {
                // Link options (`priority`) are not supported on links across nodes.
                return None;
            } else {
                parsed.rest.push(option);
            }
        }
        Some(parsed)
    }

    /// The option list the other node gets.
    fn wire(&self, h: &mut nh::Heap) -> nh::Term {
        let mut options: Vec<_> = self.rest.iter().map(|&o| to_nif(o, h)).collect();
        if self.link {
            options.push(atom("link").0);
        }
        if self.monitor {
            options.push(atom("monitor").0);
        }
        h.list(&options)
    }
}

/// `erlang:system_info(dist_ctrl)`: `{Node, Controller}` (a port or a pid) for every connected
/// node, as OTP (`erl_bif_info.c`, `system_info/1` `dist_ctrl`); `[]` when none is.
pub(crate) fn dist_ctrl(p: &mut Process) -> Eterm {
    let mut pairs = Vec::new();
    if let Some(table) = TABLE.get() {
        let table = table.lock().unwrap_or_else(|e| e.into_inner());
        for (&node, entry) in &table.peers {
            if let Some(controller) = entry.controller.filter(|_| !entry.pending) {
                pairs.push((node, controller));
            }
        }
    }
    pairs.sort_unstable_by_key(|(node, _)| node.atom_id());
    let terms: Vec<_> = pairs
        .into_iter()
        .map(|(node, controller)| heap::make_tuple(p, &[node, controller]))
        .collect();
    heap::make_list(p, &terms)
}

pub(crate) fn nodes(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut known = false;
    let mut visible = a.is_empty();
    let mut hidden = false;
    let mut own = false;
    let types = match a.first() {
        None => Vec::new(),
        Some(&kind) if kind.is_atom() => vec![kind],
        Some(&types) if types.proper_list_len().is_some() => types.list_iter().collect(),
        _ => return Err(Exc::badarg()),
    };
    for kind in types {
        match crate::atom::name(kind.atom_id()).filter(|_| kind.is_atom()) {
            Some("known") => {
                known = true;
                own = true;
                visible = true;
                hidden = true;
            }
            Some("connected") => {
                visible = true;
                hidden = true;
            }
            Some("visible") => visible = true,
            Some("hidden") => hidden = true,
            Some("this") => own = true,
            _ => return Err(Exc::badarg()),
        }
    }
    let (mut types, mut ids) = (false, false);
    if let Some(&opts) = a.get(1) {
        if !opts.is_map() {
            return Err(Exc::badarg());
        }
        let mut valid = true;
        crate::map::for_each(opts, &mut |key, value| {
            if !matches!(value, Eterm::TRUE | Eterm::FALSE) {
                valid = false;
            } else if key == atom("connection_id") {
                ids = value == Eterm::TRUE;
            } else if key == atom("node_type") {
                types = value == Eterm::TRUE;
            } else {
                valid = false;
            }
        });
        if !valid {
            return Err(Exc::badarg());
        }
    }
    let mut entries = Vec::new();
    if own {
        entries.push((Eterm(local_node_identity().0), "this", Eterm::UNDEFINED));
    }
    if let Some(table) = TABLE.get() {
        let table = table.lock().unwrap_or_else(|e| e.into_inner());
        for (&node, entry) in &table.peers {
            let (kind, id) = if entry.controller.is_some() && !entry.pending {
                let public = entry.flags & DFLAG_PUBLISHED != 0;
                if (public && !visible) || (!public && !hidden) {
                    continue;
                }
                (
                    if public { "visible" } else { "hidden" },
                    Eterm::small(i64::from(entry.generation)),
                )
            } else if known {
                ("known", Eterm::UNDEFINED)
            } else {
                continue;
            };
            entries.push((node, kind, id));
        }
    }
    entries.sort_unstable_by_key(|(node, _, _)| node.atom_id());
    let terms: Vec<_> = entries
        .into_iter()
        .map(|(node, kind, id)| {
            if a.len() != 2 {
                return node;
            }
            let mut info = Vec::new();
            if types {
                info.push((atom("node_type"), atom(kind)));
            }
            if ids {
                info.push((atom("connection_id"), id));
            }
            let info = crate::map::from_pairs(p, &info);
            heap::make_tuple(p, &[node, info])
        })
        .collect();
    Ok(heap::make_list(p, &terms))
}

pub(crate) fn owner_exited(who: Eterm, reason: Eterm) {
    let Some(table) = TABLE.get() else { return };
    let mut table = table.lock().unwrap_or_else(|e| e.into_inner());
    let stop_kernel = table.kernel == Some(who);
    let mut ports = Vec::new();
    let mut disconnected = Vec::new();
    let mut broken = Vec::new();
    let mut links = Vec::new();
    let mut monitored = Vec::new();
    table.node_monitors.remove(&who);
    for (&node, entry) in &mut table.peers {
        // What is left of `who`'s links and monitors with this node: a link the process could
        // not end itself (one that reached it as it was exiting), and the monitors processes
        // of that node hold on it, which live only here.
        links.extend(entry.links.end(who).map(|link| (node, link.remote)));
        loop {
            let next = entry.monitors.group(who.0).next().map(|(&key, _)| key);
            let Some(key) = next else { break };
            entry.monitors.remove(&key);
        }
        // A reply still to come ends the link and the monitor it brings (OTP
        // `handle_dist_spawn_reply_exiting`).
        let keys: Vec<_> = entry.spawns.index.group(who.0).map(|(&key, _)| key).collect();
        for key in keys {
            let spawn = entry.spawns.get_mut(&key).unwrap();
            spawn.ended.get_or_insert_with(|| OwnedTerm::copy_of(reason));
        }
        monitored.extend(entry.monitored.end(who).map(|monitor| (node, monitor)));
        if stop_kernel || entry.controller == Some(who) || entry.port_receiver == Some(who) {
            if let Some(port) = entry.controller.filter(|p| p.is_local_port() && *p != who) {
                ports.push(port);
            }
            if entry.controller.is_some() && !entry.pending {
                disconnected.push((node, entry.generation, entry.flags));
            }
            broken.push(entry.finish());
        } else if entry.input == Some(who) {
            entry.input = entry.port_receiver.or(entry.controller);
        }
    }
    // A connection ended `normal` (its socket closed) is reported `connection_closed`, as
    // OTP rewrites it (`dist.c` `erts_do_net_exits`).
    let nodedown_reason = if reason == Eterm::NORMAL { atom("connection_closed") } else { reason };
    for (node, generation, flags) in disconnected {
        table.node_event(
            node,
            Eterm::small(i64::from(generation)),
            NodeType::of(flags),
            Some(nodedown_reason),
        );
    }
    if stop_kernel {
        let node = Eterm(local_node_identity().0);
        table.kernel = None;
        set_local_node("nonode@nohost", 0);
        table.node_event(node, Eterm::UNDEFINED, NodeType::Visible, Some(reason));
    }
    drop(table);
    for port in ports {
        crate::port::close_distribution(port);
    }
    for broken in broken {
        broken.deliver();
    }
    for (node, remote) in links {
        send_control(node, |h| Control::Exit {
            from: who.0,
            to: to_nif(remote.term, h),
            reason: to_nif(reason, h),
        });
    }
    for (node, monitor) in monitored {
        send_control(node, |h| Control::MonitorPExit {
            from_proc: to_nif(monitor.watched.term, h),
            to: to_nif(monitor.watcher.term, h),
            reference: to_nif(monitor.reference.term, h),
            reason: to_nif(reason, h),
        });
    }
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let mut t = table();
    if change {
        t.peers.insert(atom("ok"), Entry::default());
    }
    let mut peers: Vec<String> =
        t.peers.iter().map(|(node, e)| format!("{node:?} {} {:?} {}", e.generation, e.controller, e.outgoing.len())).collect();
    peers.sort();
    format!("{:?} {peers:?}", t.kernel)
}

#[cfg(test)]
mod tests {
    #[test]
    fn peer_indexes_skip_unrelated_records_and_preserve_duplicates() {
        let local = Eterm::from_pid(1);
        let remote = Eterm::from_pid(2);
        for n in [128, 2048] {
            let mut links = Records::default();
            for i in 3..n + 3 {
                links.push(RemoteLink { local: Eterm::from_pid(i), remote: OwnedTerm::immediate(remote) });
            }
            for _ in 0..2 {
                links.push(RemoteLink { local, remote: OwnedTerm::immediate(remote) });
            }
            let mut probes = 0;
            links.forget(crate::term::hash_term(remote, local.0), |link| {
                probes += 1;
                link.local == local && link.remote.term == remote
            });
            assert_eq!(probes, 2);
            assert_eq!(links.local.len(), n as usize);
            assert_eq!(links.end(local).count(), 0);
            for i in 3..n + 3 {
                assert_eq!(links.end(Eterm::from_pid(i)).count(), 1);
            }
            assert!(links.remote.is_empty());
        }
    }

    use super::*;
    use crate::process::Proc;
    use crate::scheduler::SpawnOpts;
    use std::time::Duration;

    #[test]
    fn noconnect_uses_pending_and_up_connections_but_not_one_being_taken_down() {
        let mut entry = Entry::default();
        assert!(!entry.usable(), "no connection");
        assert!(entry.start());
        assert!(entry.usable(), "pending: queued until up");
        entry.controller = Some(Eterm::small(1));
        entry.pending = false;
        assert!(entry.usable(), "up");
        // `kill_connection` marks it; OTP's ERTS_DE_STATE_EXITING gives NOT_CONNECTED.
        entry.exiting = true;
        assert!(!entry.usable(), "being taken down");
        let _ = entry.finish();
        assert!(!entry.exiting, "a later connection starts clean");
        assert!(!entry.usable());
    }

    #[test]
    fn node_monitor_notifications_preserve_connection_ids_and_filter_visibility() {
        let result = scheduler::spawn_and_wait(
            |proc: &mut Proc| {
                let monitor = NodeMonitor {
                    map: true,
                    node_type: Some(NodeType::Hidden),
                    reason: true,
                    connection_id: true,
                };
                let mut table = Table::default();
                table
                    .node_monitors
                    .insert(proc.pid(), HashMap::from([(monitor, 2)]));
                let node = atom("remote@host");
                let first = Eterm::small(1);
                let next = Eterm::small(2);
                table.node_event(node, first, NodeType::Visible, None);
                table.node_event(node, first, NodeType::Hidden, None);
                table.node_event(node, first, NodeType::Hidden, Some(atom("closed")));
                table.node_event(node, next, NodeType::Hidden, None);
                for (event, id, reason) in [
                    ("nodeup", first, None),
                    ("nodedown", first, Some(atom("closed"))),
                    ("nodeup", next, None),
                ] {
                    let message = proc.receive_any(Some(Duration::ZERO)).unwrap();
                    let &[kind, peer, info] = message.tuple_elems() else {
                        panic!("{message}")
                    };
                    assert_eq!(kind, atom(event));
                    assert_eq!(peer, node);
                    assert_eq!(crate::map::get(info, atom("connection_id")), Some(id));
                    assert_eq!(crate::map::get(info, atom("nodedown_reason")), reason);
                    assert_eq!(
                        crate::map::get(info, atom("node_type")),
                        Some(atom("hidden"))
                    );
                }
                assert_eq!(proc.receive_any(Some(Duration::ZERO)), None);
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }
}
