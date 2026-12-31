//! Native entries called by OTP 29's prim_socket module. The BEAM code
//! supplies the deadlines and continuation protocol. Each fd has one
//! ordered queue per direction, driven by the shared readiness poller.

use super::{
    atom, atom_or_int, builtin_nif, family_name, int, kind_name, map, nh, ok, would_block,
};
use super::{IPV6_JOIN_GROUP, IPV6_LEAVE_GROUP};
use super::{Address, Failure, NifResult, RecvMsg, SocketFd, Term, TermAlloc, TermHeap};
use crate::io_poller::Interest;
use crate::nif::env::ErlNifEnv;
use crate::nif::ffi::{ErlNifResourceTypeInit, ErlNifTerm, ERL_NIF_RT_CREATE};
use crate::nif::{self, resource, DirtyKind};
use crate::{scheduler, Eterm};
use std::collections::{HashMap, VecDeque};
use std::ffi::c_void;
use std::io;
use std::mem::size_of;
use std::os::fd::AsRawFd;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, Weak};

builtin_nif!("prim_socket", Some(load), {
    "nif_info"/0 => info;
    "nif_info"/1 => info;
    "nif_command"/1 => command;
    "nif_supports"/0 => supports;
    "nif_supports"/1 => supports;
    "nif_open"/2 => open_existing;
    "nif_open"/4 => open;
    "nif_bind"/2 => bind;
    "nif_listen"/2 => listen;
    "nif_accept"/2 => accept;
    "nif_connect"/1 => connect;
    "nif_connect"/3 => connect;
    "nif_send"/4 => send;
    "nif_sendto"/5 => sendto;
    "nif_sendv"/3 => sendv;
    "nif_sendmsg"/5 => sendmsg;
    "nif_sendmmsg"/4 => sendmmsg;
    "nif_recv"/4 => recv;
    "nif_recvfrom"/4 => recvfrom;
    "nif_recvmsg"/5 => recvmsg;
    "nif_recvmmsg"/6 => recvmmsg;
    "nif_shutdown"/2 => shutdown;
    "nif_close"/1 => close;
    "nif_finalize_close"/1 => finalize_close, io;
    "nif_getopt"/3 => getopt;
    "nif_getopt"/5 => getopt;
    "nif_setopt"/5 => setopt;
    "nif_sockname"/1 => sockname;
    "nif_peername"/1 => peername;
    "nif_cancel"/3 => cancel;
});

const READ: usize = 0;
const WRITE: usize = 1;
const DEFAULT_BUFFER: usize = 65536;
/// `ESOCK_RECV_CTRL_BUFFER_SIZE_DEFAULT` / `ESOCK_SEND_CTRL_BUFFER_SIZE_DEFAULT`.
const DEFAULT_CTRL_BUFFER: usize = 1024;

fn interest(direction: usize) -> Interest {
    if direction == READ {
        Interest::Read
    } else {
        Interest::Write
    }
}

struct Request {
    id: u64,
    who: Term,
    op: &'static str,
    handle: nh::OwnedTerm,
    message: nh::OwnedTerm,
    notified: bool,
}

#[derive(Clone, Copy, Default)]
struct TransferCounters {
    bytes: u64,
    fails: u64,
    packets: u64,
    max_packet: u64,
    tries: u64,
}

impl TransferCounters {
    fn attempt<T>(&mut self, result: io::Result<T>) -> Result<Progress<T>, Failure> {
        counted_attempt(result, &mut self.tries, &mut self.fails)
    }

    fn record(&mut self, bytes: usize, complete: bool) {
        self.bytes = self.bytes.wrapping_add(bytes as u64);
        self.packets = self.packets.wrapping_add(u64::from(complete));
        self.max_packet = self.max_packet.max(bytes as u64);
    }

    fn eof<T>(&mut self) -> Result<T, Failure> {
        self.fails = self.fails.wrapping_add(1);
        Err(Failure::Error("closed"))
    }
}

#[derive(Clone, Copy, Default)]
struct SocketCounters {
    read: TransferCounters,
    write: TransferCounters,
    write_partial: u64,
    write_waits: u64,
    acc_success: u64,
    acc_fails: u64,
    acc_tries: u64,
    acc_waits: u64,
}

impl SocketCounters {
    fn accept(&mut self, result: io::Result<SocketFd>) -> Result<Progress<SocketFd>, Failure> {
        let result = counted_attempt(result, &mut self.acc_tries, &mut self.acc_fails)?;
        if matches!(result, Progress::Done(_)) {
            self.acc_success = self.acc_success.wrapping_add(1);
        }
        Ok(result)
    }

    fn send(
        &mut self,
        result: io::Result<usize>,
        requested: usize,
        stream: bool,
    ) -> Result<Progress<usize>, Failure> {
        let Progress::Done(written) = self.write.attempt(result)? else {
            return Ok(Progress::Wait(None));
        };
        let complete = written == requested;
        // OTP 29's Unix socket driver keeps the bytes from a short stream write
        // in the packet maximum accumulator. Only the completing write contributes
        // to the exported byte and packet counters.
        self.write_partial = self.write_partial.wrapping_add(written as u64);
        if complete || !stream {
            self.write.record(written, true);
            self.write.max_packet = self.write.max_packet.max(self.write_partial);
            self.write_partial = 0;
        }
        if complete {
            Ok(Progress::Done(written))
        } else {
            Ok(Progress::Wait(Some(written)))
        }
    }

    fn term(self, h: &mut TermHeap<impl TermAlloc>) -> Term {
        let values = [
            ("read_byte", self.read.bytes),
            ("read_fails", self.read.fails),
            ("read_pkg", self.read.packets),
            ("read_pkg_max", self.read.max_packet),
            ("read_tries", self.read.tries),
            // OTP 29's Unix read select path does not increment read_waits.
            ("read_waits", 0),
            ("write_byte", self.write.bytes),
            ("write_fails", self.write.fails),
            ("write_pkg", self.write.packets),
            ("write_pkg_max", self.write.max_packet),
            ("write_tries", self.write.tries),
            ("write_waits", self.write_waits),
            ("acc_success", self.acc_success),
            ("acc_fails", self.acc_fails),
            ("acc_tries", self.acc_tries),
            ("acc_waits", self.acc_waits),
        ];
        let terms = values.map(|(key, value)| (key, h.uint(value)));
        map(h, &terms)
    }
}

struct State {
    fd: Option<SocketFd>,
    closing: bool,
    owner: Term,
    buffer: usize,
    /// `{otp, debug}`, `{otp, iow}`, `{otp, rcvctrlbuf}` and `{otp, sndctrlbuf}`: kept and
    /// reported as ERTS's `prim_socket_nif` keeps them (`dbg`, `iow`, `rCtrlSz`, `wCtrlSz`).
    debug: bool,
    iow: bool,
    rcv_ctrl_buf: usize,
    snd_ctrl_buf: usize,
    use_registry: bool,
    reg_ref_id: Option<u64>,
    meta: nh::OwnedTerm,
    pending: [VecDeque<Request>; 2],
    counters: SocketCounters,
}

struct Socket {
    id: u64,
    domain: i32,
    kind: i32,
    protocol: i32,
    state: Mutex<State>,
}

type Owners = HashMap<Term, HashMap<u64, Weak<Socket>>>;

static REGISTRY: OnceLock<Mutex<Owners>> = OnceLock::new();
pub(crate) static USE_REGISTRY: AtomicBool = AtomicBool::new(true);

fn register_in_socket_registry(st: &mut State, sock_term: Term) {
    if st.reg_ref_id.is_some() {
        return;
    }
    let nh::View::Resource(hdr) = nh::view(sock_term) else {
        return;
    };
    let Some(pid) = nif::hooks().whereis(atom("socket_registry")) else {
        return;
    };
    let mut h = nh::Heap::with_capacity(8);
    let sock_ref = nh::copy_term(sock_term, &mut h);
    let socket = h.tuple(&[atom("$socket"), sock_ref]);
    let msg = h.tuple(&[atom("$socket"), atom("add"), socket]);
    if nif::hooks().send(pid, nh::OwnedTerm::from_heap(h, msg)) {
        // SAFETY: sock_term is a live resource held by the current NIF call.
        st.reg_ref_id = Some(unsafe { resource::serial_id(hdr) });
    }
}

fn unregister_from_socket_registry(st: &mut State) {
    let Some(ref_id) = st.reg_ref_id.take() else {
        return;
    };
    let Some(pid) = nif::hooks().whereis(atom("socket_registry")) else {
        return;
    };
    let Some(hdr) = resource::acquire_ref(ref_id) else {
        return;
    };
    let mut h = nh::Heap::with_capacity(8);
    // SAFETY: acquire_ref returned a live resource with +1 refcount.
    let sock_ref = unsafe { h.resource(hdr) };
    // Release the temporary ref from acquire_ref; the heap's MSO list now owns its ref.
    unsafe { resource::release(hdr) };
    let socket = h.tuple(&[atom("$socket"), sock_ref]);
    let msg = h.tuple(&[atom("$socket"), atom("del"), socket]);
    let _ = nif::hooks().send(pid, nh::OwnedTerm::from_heap(h, msg));
}

fn owners() -> &'static Mutex<Owners> {
    REGISTRY.get_or_init(Mutex::default)
}

fn remove_owner(owners: &mut Owners, owner: Term, id: u64) {
    if let Some(sockets) = owners.get_mut(&owner) {
        sockets.remove(&id);
        if sockets.is_empty() {
            owners.remove(&owner);
        }
    }
}

impl Drop for Socket {
    fn drop(&mut self) {
        let state = self.state.get_mut().unwrap_or_else(|e| e.into_inner());
        if let Some(fd) = state.fd.take() {
            release(fd);
        }
        remove_owner(
            &mut owners().lock().unwrap_or_else(|e| e.into_inner()),
            state.owner,
            self.id,
        );
    }
}

fn release(mut fd: SocketFd) {
    fd.detach();
    // SO_LINGER can block close even when all normal socket calls are
    // nonblocking. Keep both resource destruction and owner exit off that path.
    if fd
        .get_linger()
        .is_ok_and(|l| l.l_onoff != 0 && l.l_linger > 0)
    {
        nif::submit_dirty(DirtyKind::Io, move || drop(fd));
    }
}

pub(crate) fn owner_exited(pid: Eterm) {
    let Some(registry) = REGISTRY.get() else {
        return;
    };
    let removed = registry
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&pid.0);
    for sock in removed
        .into_iter()
        .flat_map(HashMap::into_values)
        .filter_map(|s| s.upgrade())
    {
        let mut st = sock.lock();
        if st.owner == pid.0 {
            st.stop();
            if let Some(fd) = st.fd.take() {
                release(fd);
            }
        }
    }
}

impl Socket {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn change_owner(self: &Arc<Self>, st: &mut State, pid: Term) -> Result<(), Failure> {
        let mut registry = owners().lock().unwrap_or_else(|e| e.into_inner());
        if !Eterm(pid).is_local_pid() || !nif::hooks().is_process_alive(pid) {
            return Err(Failure::Error("noproc"));
        }
        remove_owner(&mut registry, st.owner, self.id);
        registry
            .entry(pid)
            .or_default()
            .insert(self.id, Arc::downgrade(self));
        st.owner = pid;
        Ok(())
    }

    fn arm(self: &Arc<Self>, st: &mut State, direction: usize) -> io::Result<()> {
        let Some(req) = st.pending[direction].front() else {
            return Ok(());
        };
        let Some(fd) = st.fd.as_mut() else {
            return Ok(());
        };
        let id = req.id;
        let sock = Arc::downgrade(self);
        fd.watch(
            interest(direction),
            Box::new(move || {
                if let Some(sock) = sock.upgrade() {
                    sock.ready(direction, id);
                }
            }),
        )
    }

    fn ready(self: &Arc<Self>, direction: usize, id: u64) {
        let mut st = self.lock();
        let q = &mut st.pending[direction];
        if q.front().is_none_or(|r| r.id != id) {
            return;
        }
        let hooks = nif::hooks();
        while let Some(req) = q.front_mut() {
            req.notified = true;
            if hooks.send(req.who, req.message.clone()) {
                break;
            }
            q.pop_front();
        }
    }

    fn advance(self: &Arc<Self>, st: &mut State, dir: usize) {
        if let Err(error) = self.arm(st, dir) {
            for req in st.pending[dir].drain(..) {
                req.abort(super::errno(&error));
            }
        }
    }
}

impl State {
    fn new(fd: SocketFd, use_registry: bool) -> Self {
        Self {
            fd: Some(fd),
            closing: false,
            owner: nh::NON_VALUE,
            buffer: DEFAULT_BUFFER,
            debug: false,
            iow: false,
            rcv_ctrl_buf: DEFAULT_CTRL_BUFFER,
            snd_ctrl_buf: DEFAULT_CTRL_BUFFER,
            use_registry,
            reg_ref_id: None,
            meta: nh::OwnedTerm::new(atom("undefined")),
            pending: Default::default(),
            counters: SocketCounters::default(),
        }
    }

    fn fd(&self) -> Result<&SocketFd, Failure> {
        self.fd
            .as_ref()
            .filter(|_| !self.closing)
            .ok_or(Failure::Error("closed"))
    }

    fn stop(&mut self) {
        self.closing = true;
        unregister_from_socket_registry(self);
        if let Some(fd) = self.fd.as_mut() {
            fd.detach();
        }
        for req in self.pending.iter_mut().flat_map(|q| q.drain(..)) {
            req.abort("closed");
        }
    }
}

impl Request {
    fn new(env: &ErlNifEnv, sock: Term, op: &'static str, handle: Term) -> Self {
        let mut h = nh::Heap::new();
        let socket = nh::copy_term(sock, &mut h);
        let socket = h.tuple(&[atom("$socket"), socket]);
        let reference = nh::copy_term(handle, &mut h);
        let msg = h.tuple(&[atom("$socket"), socket, atom("select"), reference]);
        Self {
            id: scheduler::new_ref_id(),
            who: env.self_pid,
            op,
            handle: nh::OwnedTerm::new(handle),
            message: nh::OwnedTerm::from_heap(h, msg),
            notified: false,
        }
    }

    fn abort(self, reason: &str) {
        let mut heap = nh::Heap::new();
        let Some(sock) = self.message.tuple_elem(1) else {
            return;
        };
        let socket = nh::copy_term(sock, &mut heap);
        let handle = nh::copy_term(self.handle.term(), &mut heap);
        let data = heap.tuple(&[handle, atom(reason)]);
        let msg = heap.tuple(&[atom("$socket"), socket, atom("abort"), data]);
        nif::hooks().send(self.who, nh::OwnedTerm::from_heap(heap, msg));
    }
}

unsafe extern "C" fn load(env: *mut ErlNifEnv, private: *mut *mut c_void, _: ErlNifTerm) -> i32 {
    let Some(env) = env.as_ref() else { return 1 };
    let Some(private) = private.as_mut() else {
        return 1;
    };
    let ty = resource::open_type(
        env,
        None,
        "socket",
        ErlNifResourceTypeInit {
            dtor: Some(destroy),
            stop: None,
            down: None,
            members: 1,
            dyncall: None,
        },
        ERL_NIF_RT_CREATE,
        None,
    );
    *private = ty.cast_mut().cast();
    i32::from(ty.is_null())
}

unsafe extern "C" fn destroy(_: *mut ErlNifEnv, obj: *mut c_void) {
    // The resource user area was initialized with one Arc in make_socket.
    unsafe { obj.cast::<Arc<Socket>>().drop_in_place() };
}

fn socket_type(env: &ErlNifEnv) -> Result<*const resource::ResourceType, Failure> {
    env.module()
        .map(|m| m.priv_data().cast_const().cast())
        .filter(|p: &*const resource::ResourceType| !p.is_null())
        .ok_or(Failure::Badarg)
}

fn socket<'a>(env: &'a ErlNifEnv<'_>, t: Term) -> Result<&'a Arc<Socket>, Failure> {
    let nh::View::Resource(hdr) = nh::view(t) else {
        return Err(Failure::Badarg);
    };
    // The call args keep this resource alive. Check its type before reading it.
    unsafe {
        if (*hdr).rtype != socket_type(env)? {
            return Err(Failure::Badarg);
        }
        Ok(&*resource::obj_of(hdr).cast())
    }
}

fn parse_use_registry_opt(extra: Term) -> Result<bool, Failure> {
    match nh::map_get(extra, atom("use_registry")) {
        None => Ok(USE_REGISTRY.load(Ordering::Relaxed)),
        Some(t) if t == atom("true") => Ok(true),
        Some(t) if t == atom("false") => Ok(false),
        Some(_) => Err(Failure::Badarg),
    }
}

fn make_socket(
    env: &mut ErlNifEnv,
    fd: SocketFd,
    domain: i32,
    kind: i32,
    protocol: i32,
    use_registry: bool,
) -> NifResult {
    let ty = socket_type(env)?;
    let sock = Arc::new(Socket {
        id: scheduler::new_ref_id(),
        domain,
        kind,
        protocol,
        state: Mutex::new(State::new(fd, use_registry)),
    });
    sock.change_owner(&mut sock.lock(), env.self_pid)?;
    let sock_for_reg = Arc::clone(&sock);
    let term = unsafe {
        let obj = resource::alloc(ty, size_of::<Arc<Socket>>()).cast::<Arc<Socket>>();
        if obj.is_null() {
            return Err(Failure::Error("enomem"));
        }
        obj.write(sock);
        let hdr = resource::hdr_of(obj.cast());
        let term = env.heap.resource(hdr);
        resource::release(hdr);
        term
    };
    if use_registry {
        register_in_socket_registry(&mut sock_for_reg.lock(), term);
    }
    Ok(ok(&mut env.heap, term))
}

fn open(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let domain = match nh::atom_text(a[0]) {
        Some("inet") => libc::AF_INET,
        Some("inet6") => libc::AF_INET6,
        Some("local") => libc::AF_UNIX,
        Some("unspec") => libc::AF_UNSPEC,
        _ => int(a[0]).map_err(|_| Failure::Invalid("domain"))?,
    };
    let kind = match nh::atom_text(a[1]) {
        Some("stream") => libc::SOCK_STREAM,
        Some("dgram") => libc::SOCK_DGRAM,
        Some("raw") => libc::SOCK_RAW,
        Some("seqpacket") => libc::SOCK_SEQPACKET,
        _ => int(a[1]).map_err(|_| Failure::Invalid("type"))?,
    };
    if nh::map_get(a[3], atom("netns")).is_some() {
        return Err(Failure::Error("enotsup"));
    }
    let use_registry = parse_use_registry_opt(a[3])?;
    let requested = int(a[2])?;
    let fd = SocketFd::open(domain, kind, requested)?;
    let protocol = if requested == 0 {
        default_protocol(domain, kind)
    } else {
        requested
    };
    make_socket(env, fd, domain, kind, protocol, use_registry)
}

fn open_existing(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let duplicate = nh::map_get(a[1], atom("dup")) != Some(atom("false"));
    let use_registry = parse_use_registry_opt(a[1])?;
    let fd = SocketFd::from_existing(int(a[0])?, duplicate)?;
    let kind = fd.get_int(libc::SOL_SOCKET, libc::SO_TYPE)?;
    let domain = match fd.name(false)? {
        Address::Ip(std::net::SocketAddr::V4(_)) => libc::AF_INET,
        Address::Ip(std::net::SocketAddr::V6(_)) => libc::AF_INET6,
        Address::Local(_) => libc::AF_UNIX,
    };
    #[cfg(target_os = "linux")]
    let reported = fd.get_int(libc::SOL_SOCKET, libc::SO_PROTOCOL).ok();
    #[cfg(any(target_os = "macos", target_os = "openbsd"))]
    let reported = None;
    let protocol = reported
        .or(nh::map_get(a[1], atom("protocol")).map(int).transpose()?)
        .unwrap_or_else(|| default_protocol(domain, kind));
    make_socket(env, fd, domain, kind, protocol, use_registry)
}

fn default_protocol(domain: i32, kind: i32) -> i32 {
    match (domain, kind) {
        (libc::AF_INET | libc::AF_INET6, libc::SOCK_STREAM) => libc::IPPROTO_TCP,
        (libc::AF_INET | libc::AF_INET6, libc::SOCK_DGRAM) => libc::IPPROTO_UDP,
        _ => 0,
    }
}

fn bind(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let addr = Address::from_term(a[1])?;
    socket(env, a[0])?.lock().fd()?.bind(&addr)?;
    Ok(atom("ok"))
}

fn listen(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    socket(env, a[0])?.lock().fd()?.listen(int(a[1])?)?;
    Ok(atom("ok"))
}

enum Progress<T> {
    Done(T),
    Wait(Option<T>),
}

fn retry<T>(res: io::Result<T>) -> Result<Progress<T>, Failure> {
    match res {
        Ok(value) => Ok(Progress::Done(value)),
        Err(err) if would_block(&err) => Ok(Progress::Wait(None)),
        Err(err) => Err(err.into()),
    }
}

fn counted_attempt<T>(
    res: io::Result<T>,
    tries: &mut u64,
    fails: &mut u64,
) -> Result<Progress<T>, Failure> {
    *tries = tries.wrapping_add(1);
    let result = retry(res);
    if result.is_err() {
        *fails = fails.wrapping_add(1);
    }
    result
}

fn operate<T>(
    env: &ErlNifEnv,
    term: Term,
    handle: Term,
    op: &'static str,
    direction: usize,
    run: impl FnOnce(&SocketFd, i32, usize, &mut SocketCounters) -> Result<Progress<T>, Failure>,
) -> Result<Progress<T>, Failure> {
    let poll = handle == atom("zero");
    if !poll && !nh::is_ref(handle) {
        return Err(Failure::Badarg);
    }
    let sock = socket(env, term)?;
    let mut st = sock.lock();
    st.fd()?;
    let req = st.pending[direction].front();
    if req.is_some_and(|r| r.who != env.self_pid || r.op != op) {
        if !poll {
            st.pending[direction].push_back(Request::new(env, term, op, handle));
        }
        return Ok(Progress::Wait(None));
    }
    let retrying = st.pending[direction].pop_front().is_some();
    if retrying {
        st.fd()?.cancel(interest(direction));
    }
    let State {
        fd,
        buffer,
        counters,
        ..
    } = &mut *st;
    let fd = fd.as_ref().ok_or(Failure::Error("closed"))?;
    let result = run(fd, sock.kind, *buffer, counters);
    if matches!(result, Ok(Progress::Wait(_))) && !poll {
        // A first accept can enter select without updating acc_waits. OTP counts
        // a would-block result when the current acceptor tries again.
        if op == "accept" && retrying {
            st.counters.acc_waits = st.counters.acc_waits.wrapping_add(1);
        }
        st.pending[direction].push_front(Request::new(env, term, op, handle));
        if let Err(err) = sock.arm(&mut st, direction) {
            st.pending[direction].pop_front();
            sock.advance(&mut st, direction);
            return Err(err.into());
        }
        if direction == WRITE && op != "connect" {
            st.counters.write_waits = st.counters.write_waits.wrapping_add(1);
        }
    } else {
        sock.advance(&mut st, direction);
    }
    result
}

fn accept(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let sock = socket(env, a[0])?;
    let (domain, kind, protocol) = (sock.domain, sock.kind, sock.protocol);
    let use_registry = sock.lock().use_registry;
    match operate(env, a[0], a[1], "accept", READ, |fd, _, _, counters| {
        counters.accept(fd.accept())
    })? {
        Progress::Done(fd) => make_socket(env, fd, domain, kind, protocol, use_registry),
        Progress::Wait(_) => Ok(atom("select")),
    }
}

fn connect(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    if a.len() == 1 {
        let sock = socket(env, a[0])?;
        let mut st = sock.lock();
        if st.pending[WRITE]
            .front()
            .is_some_and(|r| r.who == env.self_pid && r.op == "connect")
        {
            st.pending[WRITE].pop_front();
            st.fd()?.cancel(Interest::Write);
        }
        let result = st.fd()?.connect_result();
        sock.advance(&mut st, WRITE);
        result?;
        return Ok(atom("ok"));
    }
    let addr = Address::from_term(a[2])?;
    match operate(env, a[0], a[1], "connect", WRITE, |fd, _, _, _| {
        retry(fd.connect(&addr))
    })? {
        Progress::Done(()) => Ok(atom("ok")),
        Progress::Wait(_) => Ok(atom("select")),
    }
}

fn send(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    send_common(env, a[0], a[1], a[2], a[3], None)
}

fn sendto(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    send_common(env, a[0], a[1], a[3], a[4], Some(Address::from_term(a[2])?))
}

fn collect_iov<'a>(iov_term: Term) -> Result<(Vec<io::IoSlice<'a>>, usize), Failure> {
    let items = nh::list_to_vec(iov_term).ok_or(Failure::Badarg)?;
    let mut slices = Vec::with_capacity(items.len());
    let mut total = 0usize;
    for item in items {
        let bytes = nh::binary_bytes(item).ok_or(Failure::Badarg)?;
        total = total.checked_add(bytes.len()).ok_or(Failure::Error("emsgsize"))?;
        slices.push(io::IoSlice::new(bytes));
    }
    Ok((slices, total))
}

fn is_map(term: Term) -> bool {
    matches!(nh::view(term), nh::View::Map)
}

fn check_no_ctrl(msg: Term) -> Result<(), Failure> {
    if let Some(ctrl) = nh::map_get(msg, atom("ctrl")) {
        if ctrl != nh::NIL {
            return Err(Failure::Error("enotsup"));
        }
    }
    Ok(())
}

fn sendv(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let (slices, total) = collect_iov(a[1])?;
    let result = operate(env, a[0], a[2], "sendv", WRITE, |fd, kind, _, counters| {
        counters.send(
            fd.sendmsg(&slices, 0, None),
            total,
            kind == libc::SOCK_STREAM,
        )
    })?;
    let wait = if a[2] == atom("zero") {
        "timeout"
    } else {
        "select"
    };
    match result {
        Progress::Done(_) => Ok(atom("ok")),
        Progress::Wait(None) => Ok(atom(wait)),
        Progress::Wait(Some(n)) => {
            let n = env.heap.uint(n as u64);
            Ok(env.heap.tuple(&[atom(wait), n]))
        }
    }
}

fn sendmsg(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    if !is_map(a[1]) {
        return Err(Failure::Badarg);
    }
    check_no_ctrl(a[1])?;
    let to = match nh::map_get(a[1], atom("addr")) {
        Some(addr) => Some(Address::from_term(addr)?),
        None => None,
    };
    let flags = int(a[2])?;
    let (slices, total) = collect_iov(a[4])?;
    let result = operate(
        env,
        a[0],
        a[3],
        "sendmsg",
        WRITE,
        |fd, kind, _, counters| {
            counters.send(
                fd.sendmsg(&slices, flags, to.as_ref()),
                total,
                kind == libc::SOCK_STREAM,
            )
        },
    )?;
    let wait = if a[3] == atom("zero") {
        "timeout"
    } else {
        "select"
    };
    match result {
        Progress::Done(_) => Ok(atom("ok")),
        Progress::Wait(None) => Ok(atom(wait)),
        Progress::Wait(Some(n)) => {
            let n = env.heap.uint(n as u64);
            Ok(env.heap.tuple(&[atom(wait), n]))
        }
    }
}

fn sendmmsg(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let msg_terms = nh::list_to_vec(a[1]).ok_or(Failure::Badarg)?;
    let flags = int(a[2])?;
    if msg_terms.is_empty() {
        return Ok(atom("ok"));
    }
    let mut prepared: Vec<(Vec<io::IoSlice<'_>>, Option<Address>)> =
        Vec::with_capacity(msg_terms.len());
    let mut totals: Vec<usize> = Vec::with_capacity(msg_terms.len());
    for msg in &msg_terms {
        if !is_map(*msg) {
            return Err(Failure::Invalid("msg"));
        }
        check_no_ctrl(*msg)?;
        let iov = nh::map_get(*msg, atom("iov")).ok_or(Failure::Invalid("msg"))?;
        let (slices, total) = collect_iov(iov)?;
        let to = match nh::map_get(*msg, atom("addr")) {
            Some(addr) => Some(Address::from_term(addr)?),
            None => None,
        };
        prepared.push((slices, to));
        totals.push(total);
    }
    let result = operate(env, a[0], a[3], "sendmmsg", WRITE, |fd, _, _, counters| {
        // OTP 29 accounts successful sendmmsg batches only in write_tries.
        counters.write.attempt(fd.sendmmsg(&prepared, flags))
    })?;
    match result {
        Progress::Done(sent) => {
            let mut rest = Vec::new();
            for (idx, &total) in totals.iter().enumerate() {
                let written = sent.get(idx).copied().unwrap_or(0);
                if idx >= sent.len() || written < total {
                    let i = env.heap.uint(idx as u64);
                    let w = env.heap.uint(written as u64);
                    rest.push(env.heap.tuple(&[i, w]));
                }
            }
            if rest.is_empty() {
                Ok(atom("ok"))
            } else {
                let list = env.heap.list(&rest);
                Ok(ok(&mut env.heap, list))
            }
        }
        Progress::Wait(_) => Ok(atom(if a[3] == atom("zero") {
            "timeout"
        } else {
            "select"
        })),
    }
}

fn decode_msg_flags(env: &mut ErlNifEnv, flags: i32) -> Term {
    let items: Vec<_> = MSG_FLAGS
        .iter()
        .filter(|(bit, _)| flags & *bit != 0)
        .map(|(_, name)| atom(name))
        .collect();
    env.heap.list(&items)
}

fn build_recv_msg(env: &mut ErlNifEnv, msg: RecvMsg) -> Term {
    let bin = env.heap.binary(&msg.data);
    let iov = env.heap.list(&[bin]);
    let flags = decode_msg_flags(env, msg.flags);
    let mut fields = vec![("iov", iov), ("ctrl", nh::NIL), ("flags", flags)];
    if let Some(addr) = msg.addr {
        fields.push(("addr", addr.term(&mut env.heap)));
    }
    map(&mut env.heap, &fields)
}

fn recvmsg(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let buf_sz: usize = int(a[1])?;
    let _ctrl_sz: usize = int(a[2])?;
    let flags = int(a[3])?;
    let result = operate(
        env,
        a[0],
        a[4],
        "recvmsg",
        READ,
        |fd, kind, default_buffer, counters| {
            let cap = if buf_sz == 0 { default_buffer } else { buf_sz };
            let mut data = buffer(cap)?;
            match counters.read.attempt(fd.recvmsg(&mut data, flags))? {
                Progress::Done((0, _, _)) if kind == libc::SOCK_STREAM => counters.read.eof(),
                Progress::Done((n, addr, rflags)) => {
                    data.truncate(n);
                    counters.read.record(data.len(), true);
                    Ok(Progress::Done(RecvMsg {
                        data,
                        addr,
                        flags: rflags,
                    }))
                }
                Progress::Wait(_) => Ok(Progress::Wait(None)),
            }
        },
    )?;
    match result {
        Progress::Done(msg) => {
            let term = build_recv_msg(env, msg);
            Ok(ok(&mut env.heap, term))
        }
        Progress::Wait(_) => Ok(atom(if a[4] == atom("zero") {
            "timeout"
        } else {
            "select"
        })),
    }
}

fn recvmmsg(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let vlen: usize = int(a[1])?;
    let buf_sz: usize = int(a[2])?;
    let _ctrl_sz: usize = int(a[3])?;
    let flags = int(a[4])?;
    if vlen == 0 {
        return Ok(ok(&mut env.heap, nh::NIL));
    }
    let vlen = vlen.min(SocketFd::MAX_RECVMMSG_VLEN);
    let result = operate(
        env,
        a[0],
        a[5],
        "recvmmsg",
        READ,
        |fd, kind, default_buffer, counters| {
            let cap = if buf_sz == 0 { default_buffer } else { buf_sz };
            let Progress::Done(mut msgs) = counters.read.attempt(fd.recvmmsg(vlen, cap, flags))?
            else {
                return Ok(Progress::Wait(None));
            };
            if kind == libc::SOCK_STREAM && cap > 0 {
                if let Some(eof_idx) = msgs.iter().position(|m| m.data.is_empty()) {
                    msgs.truncate(eof_idx);
                }
                if msgs.is_empty() {
                    return counters.read.eof();
                }
            }
            for msg in &msgs {
                counters.read.record(msg.data.len(), true);
            }
            Ok(Progress::Done(msgs))
        },
    )?;
    match result {
        Progress::Done(msgs) => {
            let items: Vec<_> = msgs.into_iter().map(|m| build_recv_msg(env, m)).collect();
            let list = env.heap.list(&items);
            Ok(ok(&mut env.heap, list))
        }
        Progress::Wait(_) => Ok(atom(if a[5] == atom("zero") {
            "timeout"
        } else {
            "select"
        })),
    }
}

fn send_common(
    env: &mut ErlNifEnv,
    sock: Term,
    data: Term,
    flags: Term,
    handle: Term,
    to: Option<Address>,
) -> NifResult {
    let bytes = nh::binary_bytes(data).ok_or(Failure::Badarg)?;
    let flags = int(flags)?;
    let op = if to.is_some() { "sendto" } else { "send" };
    let result = operate(env, sock, handle, op, WRITE, |fd, kind, _, counters| {
        counters.send(
            fd.send(bytes, flags, to.as_ref()),
            bytes.len(),
            kind == libc::SOCK_STREAM,
        )
    })?;
    let wait = if handle == atom("zero") {
        "timeout"
    } else {
        "select"
    };
    match result {
        Progress::Done(_) => Ok(atom("ok")),
        Progress::Wait(None) => Ok(atom(wait)),
        Progress::Wait(Some(n)) => {
            let n = env.heap.uint(n as u64);
            Ok(env.heap.tuple(&[atom(wait), n]))
        }
    }
}

fn recv(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let len: usize = int(a[1])?;
    let flags = int(a[2])?;
    let poll = a[3] == atom("zero");
    let result = operate(
        env,
        a[0],
        a[3],
        "recv",
        READ,
        |fd, kind, default_buffer, counters| {
            let cap = if len == 0 {
                default_buffer
            } else {
                len.min(default_buffer)
            };
            let mut data = buffer(cap)?;
            match counters.read.attempt(fd.recv(&mut data, flags))? {
                Progress::Done(0) if kind == libc::SOCK_STREAM => counters.read.eof(),
                Progress::Done(n) => {
                    data.truncate(n);
                    let partial = len > n && kind == libc::SOCK_STREAM;
                    counters.read.record(n, !partial || poll);
                    if partial {
                        Ok(Progress::Wait(Some(data)))
                    } else {
                        Ok(Progress::Done(data))
                    }
                }
                Progress::Wait(_) => Ok(Progress::Wait(None)),
            }
        },
    )?;
    let wait = if a[3] == atom("zero") {
        "timeout"
    } else {
        "select"
    };
    match result {
        Progress::Done(data) => {
            let data = env.heap.binary(&data);
            Ok(ok(&mut env.heap, data))
        }
        Progress::Wait(Some(data)) => {
            let data = env.heap.binary(&data);
            Ok(env.heap.tuple(&[atom(wait), data]))
        }
        Progress::Wait(None) => Ok(atom(wait)),
    }
}

fn buffer(len: usize) -> Result<Vec<u8>, Failure> {
    let mut data = Vec::new();
    data.try_reserve_exact(len)
        .map_err(|_| Failure::Error("enomem"))?;
    data.resize(len, 0);
    Ok(data)
}

fn recvfrom(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let len: usize = int(a[1])?;
    let flags = int(a[2])?;
    let result = operate(
        env,
        a[0],
        a[3],
        "recvfrom",
        READ,
        |fd, _, default_buffer, counters| {
            let mut data = buffer(if len == 0 { default_buffer } else { len })?;
            match counters.read.attempt(fd.recvfrom(&mut data, flags))? {
                Progress::Done((n, addr)) => {
                    data.truncate(n);
                    counters.read.record(data.len(), true);
                    Ok(Progress::Done((data, addr)))
                }
                Progress::Wait(_) => Ok(Progress::Wait(None)),
            }
        },
    )?;
    match result {
        Progress::Done((data, addr)) => {
            let data = env.heap.binary(&data);
            let addr = addr.term(&mut env.heap);
            let tuple = env.heap.tuple(&[addr, data]);
            Ok(ok(&mut env.heap, tuple))
        }
        Progress::Wait(_) => Ok(atom(if a[3] == atom("zero") {
            "timeout"
        } else {
            "select"
        })),
    }
}

fn shutdown(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let how = match nh::atom_text(a[1]) {
        Some("read") => libc::SHUT_RD,
        Some("write") => libc::SHUT_WR,
        Some("read_write") => libc::SHUT_RDWR,
        _ => return Err(Failure::Badarg),
    };
    socket(env, a[0])?.lock().fd()?.shutdown(how)?;
    Ok(atom("ok"))
}

fn close(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let mut st = socket(env, a[0])?.lock();
    st.fd()?;
    st.stop();
    Ok(atom("ok"))
}

fn finalize_close(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let fd = {
        let mut st = socket(env, a[0])?.lock();
        if !st.closing {
            return Err(Failure::Error("einval"));
        }
        st.fd.take().ok_or(Failure::Error("closed"))?
    };
    drop(fd);
    Ok(atom("ok"))
}

fn name(env: &mut ErlNifEnv, t: Term, peer: bool) -> NifResult {
    let name = socket(env, t)?.lock().fd()?.name(peer)?;
    let name = name.term(&mut env.heap);
    Ok(ok(&mut env.heap, name))
}

fn sockname(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    name(env, a[0], false)
}

fn peername(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    name(env, a[0], true)
}

fn cancel(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let sock = socket(env, a[0])?;
    let op = nh::atom_text(a[1]).ok_or(Failure::Badarg)?;
    let dir = match op {
        "accept" | "recv" | "recvfrom" | "recvmsg" | "recvmmsg" => READ,
        "connect" | "send" | "sendto" | "sendv" | "sendmsg" | "sendmmsg" => WRITE,
        _ => return Err(Failure::Badarg),
    };
    let mut st = sock.lock();
    let q = &mut st.pending[dir];
    let Some(index) = q
        .iter()
        .position(|r| r.op == op && r.who == env.self_pid && nh::eq_exact(r.handle.term(), a[2]))
    else {
        return Ok(atom("not_found"));
    };
    let Some(req) = q.remove(index) else {
        return Ok(atom("not_found"));
    };
    if index == 0 {
        st.fd()?.cancel(interest(dir));
        sock.advance(&mut st, dir);
    }
    Ok(atom(if req.notified { "select_sent" } else { "ok" }))
}

type SockOpt = (i32, &'static str, bool);
type SockOptLevel = (i32, &'static str, &'static [SockOpt]);

const LEVELS: &[SockOptLevel] = &[
    (
        libc::SOL_SOCKET,
        "socket",
        &[
            (libc::SO_REUSEADDR, "reuseaddr", true),
            (libc::SO_REUSEPORT, "reuseport", true),
            (libc::SO_KEEPALIVE, "keepalive", true),
            (libc::SO_LINGER, "linger", false),
            (libc::SO_ERROR, "error", false),
            (libc::SO_TYPE, "type", false),
            (libc::SO_ACCEPTCONN, "acceptconn", true),
            #[cfg(target_os = "linux")]
            (libc::SO_PROTOCOL, "protocol", false),
            (libc::SO_BROADCAST, "broadcast", true),
            (libc::SO_DONTROUTE, "dontroute", true),
            (libc::SO_OOBINLINE, "oobinline", true),
            (libc::SO_RCVBUF, "rcvbuf", false),
            (libc::SO_SNDBUF, "sndbuf", false),
            (libc::SO_RCVLOWAT, "rcvlowat", false),
        ],
    ),
    (
        libc::IPPROTO_TCP,
        "tcp",
        &[
            (libc::TCP_NODELAY, "nodelay", true),
            #[cfg(target_os = "linux")]
            (libc::TCP_KEEPIDLE, "keepidle", false),
            #[cfg(target_os = "macos")]
            (libc::TCP_KEEPALIVE, "keepidle", false),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            (libc::TCP_KEEPINTVL, "keepintvl", false),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            (libc::TCP_KEEPCNT, "keepcnt", false),
        ],
    ),
    (
        libc::IPPROTO_IP,
        "ip",
        &[
            (libc::IP_TOS, "tos", false),
            (libc::IP_TTL, "ttl", false),
            (libc::IP_ADD_MEMBERSHIP, "add_membership", false),
            (libc::IP_DROP_MEMBERSHIP, "drop_membership", false),
            (libc::IP_MULTICAST_IF, "multicast_if", false),
            (libc::IP_MULTICAST_TTL, "multicast_ttl", false),
            (libc::IP_MULTICAST_LOOP, "multicast_loop", true),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            (libc::IP_PKTINFO, "pktinfo", true),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            (libc::IP_RECVTTL, "recvttl", true),
            #[cfg(target_os = "openbsd")]
            (super::OPENBSD_IP_RECVTTL, "recvttl", true),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            (libc::IP_RECVTOS, "recvtos", true),
        ],
    ),
    (
        libc::IPPROTO_IPV6,
        "ipv6",
        &[
            (libc::IPV6_V6ONLY, "v6only", true),
            (libc::IPV6_UNICAST_HOPS, "unicast_hops", false),
            (IPV6_JOIN_GROUP, "add_membership", false),
            (IPV6_LEAVE_GROUP, "drop_membership", false),
            (libc::IPV6_MULTICAST_HOPS, "multicast_hops", false),
            (libc::IPV6_MULTICAST_LOOP, "multicast_loop", true),
            (libc::IPV6_MULTICAST_IF, "multicast_if", false),
            (libc::IPV6_TCLASS, "tclass", false),
        ],
    ),
];

const PROTOCOLS: &[(i32, &str)] = &[
    (libc::IPPROTO_IP, "ip"),
    (libc::IPPROTO_TCP, "tcp"),
    (libc::IPPROTO_UDP, "udp"),
    (libc::IPPROTO_IPV6, "ipv6"),
    (libc::IPPROTO_ICMP, "icmp"),
    (libc::IPPROTO_ICMPV6, "icmpv6"),
    #[cfg(not(target_os = "openbsd"))]
    (libc::IPPROTO_SCTP, "sctp"),
];

const MSG_FLAGS: &[(i32, &str)] = &[
    (libc::MSG_OOB, "oob"),
    (libc::MSG_PEEK, "peek"),
    (libc::MSG_DONTROUTE, "dontroute"),
    (libc::MSG_TRUNC, "trunc"),
    (libc::MSG_CTRUNC, "ctrunc"),
    (libc::MSG_EOR, "eor"),
    #[cfg(any(target_os = "linux", target_os = "openbsd"))]
    (libc::MSG_NOSIGNAL, "nosignal"),
    #[cfg(target_os = "linux")]
    (libc::MSG_MORE, "more"),
];

fn info(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    if a.is_empty() {
        let use_reg = if USE_REGISTRY.load(Ordering::Relaxed) {
            atom("true")
        } else {
            atom("false")
        };
        let counters = map(&mut env.heap, &[("num_cnt_bits", nh::small(64))]);
        return Ok(map(
            &mut env.heap,
            &[
                ("iov_max", nh::small(1024)),
                ("use_registry", use_reg),
                ("counters", counters),
            ],
        ));
    }
    let (domain, kind, protocol, owner, nr, nw, closed, counters) = {
        let sock = socket(env, a[0])?;
        let st = sock.lock();
        (
            sock.domain,
            sock.kind,
            sock.protocol,
            st.owner,
            st.pending[READ].len(),
            st.pending[WRITE].len(),
            st.closing,
            st.counters,
        )
    };
    let domain = atom_or_int(&mut env.heap, family_name(domain), domain);
    let kind = atom_or_int(&mut env.heap, kind_name(kind), kind);
    let protocol = env.heap.int(i64::from(protocol));
    let nr = env.heap.uint(nr as u64);
    let nw = env.heap.uint(nw as u64);
    let states = if closed {
        env.heap.list(&[atom("closed")])
    } else {
        nh::NIL
    };
    let counters = counters.term(&mut env.heap);
    Ok(map(
        &mut env.heap,
        &[
            ("domain", domain),
            ("type", kind),
            ("protocol", protocol),
            ("owner", owner),
            ("ctype", atom("normal")),
            ("num_acceptors", nh::small(0)),
            ("num_readers", nr),
            ("num_writers", nw),
            ("rstates", states),
            ("wstates", states),
            ("counters", counters),
        ],
    ))
}

fn command(_: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    if !is_map(a[0]) {
        return Err(Failure::Badarg);
    }
    if let Some(cmd) = nh::map_get(a[0], atom("command")).and_then(nh::atom_text) {
        if cmd == "use_registry" {
            let val = match nh::map_get(a[0], atom("data")).and_then(nh::atom_text) {
                Some("true") => true,
                Some("false") => false,
                _ => return Err(Failure::Badarg),
            };
            USE_REGISTRY.store(val, Ordering::Relaxed);
        }
    }
    Ok(atom("ok"))
}

fn supports(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let h = &mut env.heap;
    if a.is_empty() {
        let entries = [
            h.tuple(&[atom("ipv6"), atom("true")]),
            h.tuple(&[atom("local"), atom("true")]),
            h.tuple(&[atom("sctp"), atom("false")]),
            h.tuple(&[atom("netns"), atom("false")]),
            h.tuple(&[atom("sendfile"), atom("false")]),
        ];
        return Ok(h.list(&entries));
    }
    let entries = match a.first().and_then(|t| nh::atom_text(*t)) {
        Some("protocols") => PROTOCOLS
            .iter()
            .map(|(n, p)| {
                let names = h.list(&[atom(p)]);
                let n = h.int(i64::from(*n));
                h.tuple(&[names, n])
            })
            .collect::<Vec<_>>(),
        Some("msg_flags") => MSG_FLAGS
            .iter()
            .map(|(n, flag)| {
                let n = h.int(i64::from(*n));
                h.tuple(&[atom(flag), n])
            })
            .collect(),
        Some("options") => {
            // ERTS 16 changed the socket option level to a name/number pair.
            let legacy = crate::code_reg::erts_major().is_some_and(|major| major < 16);
            LEVELS
                .iter()
                .map(|(level, name, specs)| {
                    let opts: Vec<_> = specs
                        .iter()
                        .map(|(n, name, _)| {
                            let n = h.int(i64::from(*n));
                            h.tuple(&[atom(name), n])
                        })
                        .collect();
                    let opts = h.list(&opts);
                    let level = h.int(i64::from(*level));
                    if legacy {
                        let key = if *name == "socket" { atom(name) } else { level };
                        h.tuple(&[key, opts])
                    } else {
                        h.tuple(&[atom(name), level, opts])
                    }
                })
                .collect()
        }
        _ => Vec::new(),
    };
    Ok(h.list(&entries))
}

fn level(t: Term) -> Result<i32, Failure> {
    if t == atom("socket") {
        Ok(libc::SOL_SOCKET)
    } else {
        int(t)
    }
}

fn getopt(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let sock = Arc::clone(socket(env, a[0])?);
    let st = sock.lock();
    let fd = st.fd()?;
    let option = int(a[2])?;
    let h = &mut env.heap;
    let value = if a[1] == atom("otp") {
        match option {
            1001 => atom(if st.debug { "true" } else { "false" }),
            1002 => atom(if st.iow { "true" } else { "false" }),
            1003 => st.owner,
            1004 => h.uint(st.buffer as u64),
            1006 => h.uint(st.rcv_ctrl_buf as u64),
            1007 => h.uint(st.snd_ctrl_buf as u64),
            1008 => h.int(i64::from(fd.as_raw_fd())),
            1009 => nh::copy_term(st.meta.term(), h),
            1010 => atom(if st.use_registry { "true" } else { "false" }),
            1011 => atom("false"),
            1999 => atom_or_int(h, family_name(sock.domain), sock.domain),
            _ => return Err(Failure::Invalid("socket_option")),
        }
    } else {
        get_socket_option(fd, h, level(a[1])?, option, a.get(4).copied())?
    };
    Ok(ok(h, value))
}

fn get_socket_option(
    fd: &SocketFd,
    h: &mut TermHeap<impl TermAlloc>,
    level: i32,
    option: i32,
    native: Option<Term>,
) -> NifResult {
    let value = if level == libc::IPPROTO_IP && option == libc::IP_MULTICAST_IF && native.is_none() {
        let ip = std::net::Ipv4Addr::from(fd.get_int(level, option)?.to_ne_bytes());
        super::ip_term(h, ip.into())
    } else if level == libc::SOL_SOCKET && option == libc::SO_LINGER && native.is_none() {
        let linger = fd.get_linger()?;
        let onoff = atom(if linger.l_onoff == 0 { "false" } else { "true" });
        let linger = h.int(i64::from(linger.l_linger));
        map(h, &[("onoff", onoff), ("linger", linger)])
    } else {
        let n = fd.get_int(level, option)?;
        let boolean = if native.is_none() {
            LEVELS.iter().any(|(l, _, values)| {
                *l == level && values.iter().any(|(v, _, b)| *v == option && *b)
            })
        } else {
            native == Some(atom("boolean"))
        };
        if native.is_none() && level == libc::SOL_SOCKET && option == libc::SO_TYPE {
            atom_or_int(h, kind_name(n), n)
        } else if boolean {
            atom(if n == 0 { "false" } else { "true" })
        } else {
            h.int(i64::from(n))
        }
    };
    Ok(value)
}

fn setopt(env: &mut ErlNifEnv, a: &[Term]) -> NifResult {
    let sock = Arc::clone(socket(env, a[0])?);
    let mut st = sock.lock();
    st.fd()?;
    let option = int(a[2])?;
    if a[1] == atom("otp") {
        let boolean = |t: Term| match nh::atom_text(t) {
            Some("true") => Ok(true),
            Some("false") => Ok(false),
            _ => Err(Failure::Invalid("value")),
        };
        // `esock_decode_bufsz`: a positive integer, or `default`.
        let bufsz = |t: Term| {
            if nh::atom_text(t) == Some("default") {
                return Ok(DEFAULT_CTRL_BUFFER);
            }
            match int::<usize>(t) {
                Ok(n) if n > 0 => Ok(n),
                _ => Err(Failure::Invalid("value")),
            }
        };
        match option {
            1001 => st.debug = boolean(a[3])?,
            1002 => st.iow = boolean(a[3])?,
            1006 => st.rcv_ctrl_buf = bufsz(a[3])?,
            1007 => st.snd_ctrl_buf = bufsz(a[3])?,
            1003 if env.self_pid == st.owner => sock.change_owner(&mut st, a[3])?,
            1003 => return Err(Failure::Error("not_owner")),
            1004 => {
                let value: usize = int(a[3])?;
                if value == 0 {
                    return Err(Failure::Invalid("value"));
                }
                st.buffer = value;
            }
            1009 => st.meta = nh::OwnedTerm::new(a[3]),
            1010 => {
                let enable = match nh::atom_text(a[3]) {
                    Some("true") => true,
                    Some("false") => false,
                    _ => return Err(Failure::Invalid("value")),
                };
                st.use_registry = enable;
                if enable {
                    register_in_socket_registry(&mut st, a[0]);
                } else {
                    unregister_from_socket_registry(&mut st);
                }
            }
            _ => return Err(Failure::Invalid("socket_option")),
        }
    } else {
        set_socket_option(st.fd()?, level(a[1])?, option, a[3], a[4] != nh::small(0))?;
    }
    Ok(atom("ok"))
}

fn set_socket_option(fd: &SocketFd, level: i32, option: i32, value: Term, native: bool) -> Result<(), Failure> {
    let invalid = || Failure::Invalid("value");
    let membership = || -> Result<(Term, Term), Failure> {
        if let Some(&[group, interface]) = nh::tuple_elems(value) {
            return Ok((group, interface));
        }
        Ok((
            nh::map_get(value, atom("multiaddr")).ok_or_else(invalid)?,
            nh::map_get(value, atom("interface")).ok_or_else(invalid)?,
        ))
    };
    let interface_v4 = |t| {
        if t == atom("any") {
            Ok(std::net::Ipv4Addr::UNSPECIFIED)
        } else {
            super::ipv4_tuple(t).map_err(|_| invalid())
        }
    };
    match (level, option) {
        (libc::IPPROTO_IP, libc::IP_ADD_MEMBERSHIP | libc::IP_DROP_MEMBERSHIP) if !native => {
            let (group, interface) = membership()?;
            let group = super::ipv4_tuple(group).map_err(|_| invalid())?;
            fd.membership_v4(option, group, interface_v4(interface)?, 0)?;
        }
        (libc::IPPROTO_IPV6, IPV6_JOIN_GROUP | IPV6_LEAVE_GROUP) if !native => {
            let (group, interface) = membership()?;
            let group = super::ipv6_tuple(group).map_err(|_| invalid())?;
            fd.membership_v6(option, group, int(interface).map_err(|_| invalid())?)?;
        }
        (libc::IPPROTO_IP, libc::IP_MULTICAST_IF) if !native => {
            fd.set_int(level, option, i32::from_ne_bytes(interface_v4(value)?.octets()))?;
        }
        (libc::IPPROTO_IPV6, libc::IPV6_MULTICAST_IF) if !native => {
            let index = int::<u32>(value).map_err(|_| invalid())?;
            fd.set_int(level, option, index as i32)?;
        }
        (libc::SOL_SOCKET, libc::SO_LINGER) if !native => {
            let enabled = match nh::map_get(value, atom("onoff")).and_then(nh::atom_text) {
                Some("true") => true,
                Some("false") => false,
                _ => return Err(invalid()),
            };
            let seconds = int::<i32>(nh::map_get(value, atom("linger")).ok_or_else(invalid)?)
                .map_err(|_| invalid())?;
            if seconds < 0 {
                return Err(invalid());
            }
            fd.set_linger(enabled, seconds)?;
        }
        _ => {
            let value = match nh::atom_text(value) {
                Some("true") => 1,
                Some("false") => 0,
                _ => int(value).map_err(|_| invalid())?,
            };
            fd.set_int(level, option, value)?;
        }
    }
    Ok(())
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let mut owners = REGISTRY.get_or_init(Mutex::default).lock().unwrap_or_else(|e| e.into_inner());
    if change {
        owners.entry(Eterm::NIL.0).or_default();
    }
    let mut all: Vec<String> = owners.iter().map(|(owner, sockets)| format!("{owner} {}", sockets.len())).collect();
    all.sort();
    format!("{all:?}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nif::env::ErlNifEnv;

    #[test]
    fn udp_multicast_ipv4() {
        multicast_options(false);
    }

    #[test]
    fn udp_multicast_ipv6() {
        multicast_options(true);
    }

    fn multicast_options(v6: bool) {
        use crate::net::tests::{multicast_datagram, multicast_target};
        use std::net::{Ipv4Addr, SocketAddr};

        let domain = if v6 { libc::AF_INET6 } else { libc::AF_INET };
        let fd = match SocketFd::open(domain, libc::SOCK_DGRAM, libc::IPPROTO_UDP) {
            Err(e) if v6 && e.raw_os_error() == Some(libc::EAFNOSUPPORT) => return,
            result => result.unwrap(),
        };
        let target = multicast_target(&fd, v6);
        let level = if v6 { libc::IPPROTO_IPV6 } else { libc::IPPROTO_IP };
        let opt = |name: &str| {
            let (_, _, opts) = LEVELS.iter().find(|(l, _, _)| *l == level).unwrap();
            opts.iter().find(|(_, n, _)| *n == name).unwrap().0
        };
        let set = |name: &str, value| set_socket_option(&fd, level, opt(name), value, false);
        let mut h = nh::Heap::new();
        let group = super::super::ip_term(&mut h, target.ip());
        let interface = match target {
            SocketAddr::V4(_) => super::super::ip_term(&mut h, Ipv4Addr::LOCALHOST.into()),
            SocketAddr::V6(addr) => nh::small(i64::from(addr.scope_id())),
        };
        let hop = if v6 { "multicast_hops" } else { "multicast_ttl" };
        let join = map(&mut h, &[("multiaddr", group), ("interface", interface)]);
        let leave = h.tuple(&[group, interface]);
        let invalid = h.tuple(&[group, nh::small(-1)]);
        assert!(matches!(set("add_membership", invalid), Err(Failure::Invalid("value"))));
        assert!(matches!(set("add_membership", group), Err(Failure::Invalid("value"))));
        assert!(matches!(set("multicast_if", nh::small(-1)), Err(Failure::Invalid("value"))));
        let unicast = super::super::ip_term(&mut h, if v6 {
            std::net::Ipv6Addr::LOCALHOST.into()
        } else {
            Ipv4Addr::LOCALHOST.into()
        });
        let invalid = h.tuple(&[unicast, interface]);
        assert!(matches!(set("add_membership", invalid), Err(Failure::Error(_))));

        assert!(set("multicast_if", interface).is_ok());
        assert!(set("multicast_loop", atom("true")).is_ok());
        assert!(set(hop, nh::small(7)).is_ok());
        assert!(set("add_membership", join).is_ok());
        let mut get = |name: &str| get_socket_option(&fd, &mut h, level, opt(name), None).ok().unwrap();
        assert!(nh::eq_exact(get("multicast_if"), interface));
        assert_eq!(get("multicast_loop"), atom("true"));
        assert_eq!(get(hop), nh::small(7));
        multicast_datagram(&fd, target);
        assert!(set("drop_membership", leave).is_ok());
        assert!(matches!(set("drop_membership", leave), Err(Failure::Error(_))));
        assert!(nh::eq_exact(get("multicast_if"), interface));
    }

    #[test]
    fn socket_counter_snapshot_survives_stop() {
        let fd = SocketFd::open(libc::AF_INET, libc::SOCK_STREAM, libc::IPPROTO_TCP).unwrap();
        let mut state = State::new(fd, false);
        let mut heap = nh::Heap::new();
        let initial = state.counters.term(&mut heap);
        for key in [
            "read_byte",
            "read_fails",
            "read_pkg",
            "read_pkg_max",
            "read_tries",
            "read_waits",
            "write_byte",
            "write_fails",
            "write_pkg",
            "write_pkg_max",
            "write_tries",
            "write_waits",
            "acc_success",
            "acc_fails",
            "acc_tries",
            "acc_waits",
        ] {
            assert_eq!(nh::map_get(initial, atom(key)), Some(nh::small(0)), "{key}");
        }

        let counters = &mut state.counters;
        let blocked = Err(io::Error::from_raw_os_error(libc::EAGAIN));
        assert!(matches!(
            counters.read.attempt::<usize>(blocked),
            Ok(Progress::Wait(None))
        ));
        assert!(matches!(
            counters.read.attempt(Ok(3_usize)),
            Ok(Progress::Done(3))
        ));
        counters.read.record(3, false);
        assert!(matches!(
            counters.read.attempt(Ok(4_usize)),
            Ok(Progress::Done(4))
        ));
        counters.read.record(4, true);
        assert!(matches!(
            counters.read.eof::<()>(),
            Err(Failure::Error("closed"))
        ));

        assert!(matches!(
            counters.send(Ok(3), 8, true),
            Ok(Progress::Wait(Some(3)))
        ));
        let partial = counters.term(&mut heap);
        assert_eq!(nh::map_get(partial, atom("write_byte")), Some(nh::small(0)));
        assert_eq!(nh::map_get(partial, atom("write_pkg")), Some(nh::small(0)));
        assert!(matches!(
            counters.send(Ok(5), 5, true),
            Ok(Progress::Done(5))
        ));

        let complete = state.counters.term(&mut heap);
        for (key, expected) in [
            ("read_tries", 3),
            ("read_byte", 7),
            ("read_pkg", 1),
            ("read_pkg_max", 4),
            ("read_fails", 1),
            ("write_tries", 2),
            ("write_byte", 5),
            ("write_pkg", 1),
            ("write_pkg_max", 8),
            ("write_fails", 0),
        ] {
            assert_eq!(
                nh::map_get(complete, atom(key)),
                Some(nh::small(expected)),
                "{key}"
            );
        }

        state.stop();
        assert!(matches!(state.fd(), Err(Failure::Error("closed"))));
        assert!(nh::eq_exact(complete, state.counters.term(&mut heap)));
    }

    #[test]
    fn socket_registry_ref_id_breaks_cycle_and_reclaims_resource() {
        let env = ErlNifEnv::new(crate::nif::env::EnvKind::Load);
        let ty = resource::open_type(
            &env,
            Some("prim_socket_test"),
            "socket_cycle_test",
            ErlNifResourceTypeInit {
                dtor: Some(destroy),
                stop: None,
                down: None,
                members: 1,
                dyncall: None,
            },
            ERL_NIF_RT_CREATE,
            None,
        );
        assert!(!ty.is_null());
        let before = unsafe { (*ty).live_objects() };

        let fd = SocketFd::open(libc::AF_INET, libc::SOCK_DGRAM, libc::IPPROTO_UDP).unwrap();
        let sock = Arc::new(Socket {
            id: scheduler::new_ref_id(),
            domain: libc::AF_INET,
            kind: libc::SOCK_DGRAM,
            protocol: libc::IPPROTO_UDP,
            state: Mutex::new(State::new(fd, true)),
        });
        let weak = Arc::downgrade(&sock);
        let ref_id = unsafe {
            let obj = resource::alloc(ty, size_of::<Arc<Socket>>()).cast::<Arc<Socket>>();
            assert!(!obj.is_null());
            obj.write(sock);
            let hdr = resource::hdr_of(obj.cast());
            let id = resource::serial_id(hdr);
            // Store only the weak serial_id in State (no strong ResourceHdr reference).
            (*obj).lock().reg_ref_id = Some(id);
            let acquired = resource::acquire_ref(id).expect("live resource must acquire");
            assert_eq!(acquired, hdr);
            resource::release(acquired);
            // Drop the sole owner reference without explicit close(): must reclaim cleanly.
            resource::release(hdr);
            id
        };
        assert_eq!(unsafe { (*ty).live_objects() }, before);
        assert!(weak.upgrade().is_none());
        assert!(resource::acquire_ref(ref_id).is_none());
    }

    #[test]
    fn recvmmsg_clamps_vlen_and_stream_truncates_eof() {
        use std::io::Write;
        use std::net::{Ipv4Addr, Shutdown, TcpListener, TcpStream};

        let listen = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let mut client = TcpStream::connect(listen.local_addr().unwrap()).unwrap();
        let (peer, _) = listen.accept().unwrap();
        client.write_all(b"hi").unwrap();
        client.shutdown(Shutdown::Write).unwrap();

        let fd = SocketFd::from_existing(peer.as_raw_fd(), true).unwrap();
        let mut readable = libc::pollfd {
            fd: fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        assert_eq!(unsafe { libc::poll(&mut readable, 1, 5000) }, 1);

        // [P2-1] Huge vlen is clamped cleanly without OOM/panic.
        let mut msgs = fd.recvmmsg(usize::MAX, 64, 0).unwrap();
        // [P2-3] Stream EOF truncation drops any trailing empty frame.
        if let Some(eof_idx) = msgs.iter().position(|m| m.data.is_empty()) {
            msgs.truncate(eof_idx);
        }
        assert_eq!(msgs.len(), 1);
        assert_eq!(msgs[0].data, b"hi");
    }

    #[test]
    fn sendmsg_and_command_validate_maps_and_ctrl() {
        let mut env = ErlNifEnv::new(crate::nif::env::EnvKind::Load);
        assert!(matches!(
            command(&mut env, &[atom("not_a_map")]),
            Err(Failure::Badarg)
        ));
        assert!(matches!(
            sendmsg(
                &mut env,
                &[
                    atom("sock"),
                    atom("not_a_map"),
                    nh::small(0),
                    atom("zero"),
                    nh::NIL,
                ]
            ),
            Err(Failure::Badarg)
        ));
        let ctrl_item = env.heap.tuple(&[atom("cmsg")]);
        let ctrl_list = env.heap.list(&[ctrl_item]);
        let msg_with_ctrl = map(&mut env.heap, &[("ctrl", ctrl_list)]);
        assert!(matches!(
            sendmsg(
                &mut env,
                &[
                    atom("sock"),
                    msg_with_ctrl,
                    nh::small(0),
                    atom("zero"),
                    nh::NIL,
                ]
            ),
            Err(Failure::Error("enotsup"))
        ));
    }
}
