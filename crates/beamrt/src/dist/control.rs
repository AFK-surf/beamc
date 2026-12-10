//! Distribution entries managed by an Erlang transport process.

use super::{
    decode_payload, encode_payload, local_node_identity, set_local_node, Control, BEAMRT_DFLAGS,
    DFLAGS_MANDATORY, DFLAG_ALIAS, DFLAG_PUBLISHED, DFLAG_SEND_SENDER, DFLAG_SPAWN,
};
use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::net::prim_inet::Driver;
use crate::nif::heap as nh;
use crate::nif_bridge::{from_nif, to_nif};
use crate::process::Process;
use crate::{atom::atom, scheduler, Eterm};
use std::collections::{HashMap, VecDeque};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};

#[derive(Default)]
struct Table {
    kernel: Option<Eterm>,
    peers: HashMap<Eterm, Entry>,
    node_monitors: HashMap<Eterm, HashMap<NodeMonitor, u64>>,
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
    outgoing: VecDeque<Vec<u8>>,
    bytes: u64,
    received: u64,
    sent: u64,
}

static TABLE: OnceLock<Mutex<Table>> = OnceLock::new();

fn table() -> MutexGuard<'static, Table> {
    TABLE
        .get_or_init(Mutex::default)
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash)]
struct NodeMonitor {
    map: bool,
    node_type: Option<NodeType>,
    reason: bool,
    connection_id: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum NodeType {
    Visible,
    Hidden,
    All,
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
    fn parse(options: Eterm) -> Result<Self, Exc> {
        let mut monitor = Self::default();
        if options.is_nil() {
            return Ok(monitor);
        }
        if !options.is_map() {
            return Err(Exc::badarg());
        }
        monitor.map = true;
        for (key, value) in crate::map::sorted_entries(options) {
            match crate::atom::name(key.atom_id()).filter(|_| key.is_atom()) {
                Some("list") if value == Eterm::TRUE => monitor.map = false,
                Some("connection_id") if value.is_boolean() => {
                    monitor.connection_id = value == Eterm::TRUE;
                }
                Some("nodedown_reason") if value.is_boolean() => {
                    monitor.reason = value == Eterm::TRUE;
                }
                Some("node_type") => {
                    monitor.node_type = Some(
                        match crate::atom::name(value.atom_id()).filter(|_| value.is_atom()) {
                            Some("visible") => NodeType::Visible,
                            Some("hidden") => NodeType::Hidden,
                            Some("all") => NodeType::All,
                            _ => return Err(Exc::badarg()),
                        },
                    );
                }
                _ => return Err(Exc::badarg()),
            }
        }
        Ok(monitor)
    }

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
    if !flag.is_boolean() {
        return Err(Exc::badarg());
    }
    let options = NodeMonitor::parse(options)?;
    let mut table = table();
    let pid = p.pid();
    let previous = if flag == Eterm::TRUE {
        let count = table
            .node_monitors
            .entry(pid)
            .or_default()
            .entry(options)
            .or_default();
        let previous = *count;
        *count = count.saturating_add(1);
        previous
    } else if let Some(monitors) = table.node_monitors.get_mut(&pid) {
        let previous = monitors.remove(&options).unwrap_or(0);
        if monitors.is_empty() {
            table.node_monitors.remove(&pid);
        }
        previous
    } else {
        0
    };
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

    fn handle<A: heap::TermAlloc + ?Sized>(&self, a: &mut A) -> Eterm {
        make_handle(a, self.id, self.generation)
    }

    fn finish(&mut self) {
        *self = Self {
            generation: self.generation,
            id: self.id,
            ..Default::default()
        };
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
        entry.finish();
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
        let output = Arc::clone(&driver);
        let receiver = scheduler::spawn_rust(
            move |proc| run_port(proc, output, node, key),
            scheduler::SpawnOpts::default(),
            Some(p),
        );
        if !driver.attach_distribution(receiver) {
            if let Some(entry) = table()
                .peers
                .get_mut(&node)
                .filter(|e| (e.id, e.generation) == key)
            {
                entry.finish();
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

fn run_port(proc: &mut crate::Proc, driver: Arc<Driver>, node: Eterm, key: (u64, u32)) {
    // Returning (not `die_now`) when the receiver is killed: `driver` and the frame buffers are
    // dropped here, and the process exits with its pending reason.
    while let Some(message) = proc.receive_any_or_exit() {
        if message == atom("dist_input") {
            let mut drained = 0;
            for _ in 0..32 {
                let Some(bytes) = driver.receive_distribution() else {
                    if !driver.distribution_attached() {
                        return;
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
                if receive_frame(proc.process(), node, &bytes).is_err() {
                    return;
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
                    return;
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

pub(crate) fn send_remote(sender: Eterm, dest: Eterm, msg: Eterm) -> bool {
    let (node, name) = if dest.is_tuple() {
        match dest.tuple_elems() {
            [name, node] if name.is_atom() && node.is_atom() => (*node, Some(*name)),
            _ => return false,
        }
    } else if dest.is_boxed() {
        use crate::term::BoxedView;
        match crate::term::boxed_view(dest) {
            BoxedView::ExtPid { node, .. } | BoxedView::ExtRef { node, .. } => (node, None),
            _ => return false,
        }
    } else {
        return false;
    };
    if named(node).is_none() {
        return false;
    }
    let Some(flags) = ensure_peer(node) else {
        return true;
    };
    if !sender.is_local_pid() {
        return false;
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
        _ => return false,
    };
    transmit(node, &control, Some(to_nif(msg, &mut h)))
}

pub(crate) fn put_data(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut bytes = Vec::new();
    crate::binary::flatten_iolist(a[1], &mut bytes).map_err(|_| Exc::badarg())?;
    let node = {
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
        *node
    };
    receive_frame(p, node, &bytes)
}

fn receive_frame(p: &mut Process, node: Eterm, bytes: &[u8]) -> BifResult {
    if bytes.is_empty() {
        return Ok(Eterm::OK);
    }
    let packet = decode_payload(bytes).map_err(|_| Exc::badarg())?;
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
        Control::Exit { from, to, reason } | Control::Exit2 { from, to, reason } => {
            let link = matches!(packet.control, Control::Exit { .. });
            let from = from_nif(from, p);
            let reason = from_nif(reason, p);
            scheduler::send_exit(from, Eterm(to), reason, link);
        }
        Control::SpawnRequest {
            req_id,
            from,
            mfa: (m, f, arity),
            opts,
            ..
        } => {
            let result = packet
                .payload
                .and_then(nh::list_to_vec)
                .filter(|a| a.len() == usize::from(arity))
                .map_or(atom("badarg"), |args| {
                    let terms: Vec<_> = args.into_iter().map(|a| from_nif(a, p)).collect();
                    let terms = heap::make_list(p, &terms);
                    let opts = from_nif(opts, p);
                    match crate::exports::b_spawn_opt(p, &[Eterm(m), Eterm(f), terms, opts]) {
                        Ok(pid) if pid.is_local_pid() => pid,
                        Ok(t) if t.is_tuple() => t.tuple_elems()[0],
                        _ => atom("badarg"),
                    }
                });
            transmit(
                node,
                &Control::SpawnReply {
                    req_id,
                    to: from,
                    flags: 0,
                    result: result.0,
                },
                None,
            );
        }
        Control::SpawnReply {
            req_id, to, result, ..
        } if Eterm(to).is_local_pid() => {
            scheduler::send_external(Eterm(to), |f| {
                let reference = from_nif(req_id, f);
                let result = from_nif(result, f);
                let outcome = atom(if result.is_pid() { "ok" } else { "error" });
                heap::make_tuple(f, &[atom("spawn_reply"), reference, outcome, result])
            });
        }
        _ => return Err(Exc::error(atom("notsup"))),
    }
    Ok(Eterm::OK)
}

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
    if !module.is_atom() || !function.is_atom() || a[2].proper_list_len().is_none() {
        return Ok(badarg);
    }
    let id = scheduler::new_ref_id();
    let Some((flag, tag)) = spawn_options(a[2]) else {
        return Ok(badarg);
    };
    let from = p.pid();
    let error = match ensure_peer(a[0]) {
        None => Some("noconnection"),
        Some(flags) if flags != 0 && flags & DFLAG_SPAWN == 0 => Some("notsup"),
        _ => None,
    };
    let local_failure = if let Some(error) = error {
        Some(error)
    } else {
        let mut h = nh::Heap::new();
        let req_id = h.local_ref(&[id as u32, (id >> 32) as u32]);
        let ctrl = Control::SpawnRequest {
            req_id,
            from: from.0,
            group_leader: to_nif(crate::stdio::group_leader_of(p), &mut h),
            mfa: (module.0, function.0, arity),
            opts: to_nif(a[2], &mut h),
        };
        let payload = to_nif(*args, &mut h);
        (!transmit(a[0], &ctrl, Some(payload))).then_some("noconnection")
    };
    if let Some(reason) = local_failure {
        scheduler::send_external(from, |f| {
            let reference = heap::make_ref(f, id, 0);
            let tag = heap::copy_term(tag, f);
            heap::make_tuple(f, &[tag, reference, Eterm::ERROR, atom(reason)])
        });
    }
    let reference = heap::make_ref(p, id, 0);
    Ok(if spawn_opt {
        heap::make_tuple(p, &[reference, Eterm::from_bool(flag)])
    } else {
        reference
    })
}

fn spawn_options(options: Eterm) -> Option<(bool, Eterm)> {
    let mut monitored = false;
    let mut tag = atom("spawn_reply");
    for option in options.list_iter() {
        if option == atom("monitor") {
            monitored = true;
        } else if option == atom("link") {
            continue;
        } else if option.is_tuple() && option.tuple_elems().len() == 2 {
            let fields = option.tuple_elems();
            if fields[0] == atom("reply_tag") {
                tag = fields[1];
            } else if fields[0] == atom("monitor") && fields[1].proper_list_len().is_some() {
                monitored = true;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    Some((monitored, tag))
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
    table.node_monitors.remove(&who);
    for (&node, entry) in &mut table.peers {
        if stop_kernel || entry.controller == Some(who) || entry.port_receiver == Some(who) {
            if let Some(port) = entry.controller.filter(|p| p.is_local_port() && *p != who) {
                ports.push(port);
            }
            if entry.controller.is_some() && !entry.pending {
                disconnected.push((node, entry.generation, entry.flags));
            }
            entry.finish();
        } else if entry.input == Some(who) {
            entry.input = entry.port_receiver.or(entry.controller);
        }
    }
    for (node, generation, flags) in disconnected {
        table.node_event(
            node,
            Eterm::small(i64::from(generation)),
            NodeType::of(flags),
            Some(reason),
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::process::Proc;
    use crate::scheduler::SpawnOpts;
    use std::time::Duration;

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
