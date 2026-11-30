//! OS ports: `open_port({spawn_executable, Path} | {spawn, Cmd}, Opts)` with `binary`,
//! `{packet, 1|2|4}`, `{line, L}`, `stream`, `exit_status`, `use_stdio`, `eof`,
//! `stderr_to_stdout`, `{args, _}`, `{arg0, _}`, `{cd, _}`, `{env, _}`, `in`, `out`, `hide`.
//!
//! All port I/O runs on one poll(2)-driven I/O thread (non-blocking pipes, a self-pipe for
//! wake-ups), so no scheduler ever blocks on a port. Incoming data is framed and delivered
//! to the connected process as `{Port, {data, Data}}`; on EOF the port reports
//! `{Port, {exit_status, Status}}` (if requested) and closes, sending exit signals to its
//! links (reason `normal`). Port commands are queued and written as the pipe drains.

use crate::bif::Exc;
use crate::heap::{self, HeapFrag, OwnedTerm};
use crate::process::Process;
use crate::scheduler;
use crate::term::Eterm;
use std::collections::{HashMap, VecDeque};
use std::io::{PipeReader, PipeWriter};
use std::os::fd::AsRawFd;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

mod sys {
    #[repr(C)]
    pub struct PollFd {
        pub fd: i32,
        pub events: i16,
        pub revents: i16,
    }
    #[cfg(target_os = "linux")]
    pub type Nfds = u64;
    #[cfg(target_os = "macos")]
    pub type Nfds = u32;
    pub const SIGPIPE: i32 = 13;
    pub const SIG_IGN: usize = 1;
    extern "C" {
        pub fn signal(sig: i32, handler: usize) -> usize;
        pub fn poll(fds: *mut PollFd, n: Nfds, timeout: i32) -> i32;
        pub fn read(fd: i32, buf: *mut core::ffi::c_void, n: usize) -> isize;
        pub fn write(fd: i32, buf: *const core::ffi::c_void, n: usize) -> isize;
        pub fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    }
    #[cfg(target_os = "linux")]
    pub const EINTR: i32 = 4;
    #[cfg(target_os = "macos")]
    pub const EINTR: i32 = 4;
    #[cfg(target_os = "linux")]
    pub const EAGAIN: i32 = 11;
    #[cfg(target_os = "macos")]
    pub const EAGAIN: i32 = 35;
    pub const POLLOUT_ONLY: i16 = POLLOUT;

    /// Writes all of `data` to `fd` (blocking; retries `EINTR`, waits out `EAGAIN` with
    /// poll(2) in case the descriptor was left non-blocking by someone else).
    pub fn write_all(fd: i32, mut data: &[u8]) -> Result<(), i32> {
        while !data.is_empty() {
            let w = unsafe { write(fd, data.as_ptr().cast(), data.len()) };
            if w > 0 {
                data = &data[w as usize..];
                continue;
            }
            let e = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
            if w < 0 && e == EINTR {
                continue;
            }
            if w < 0 && e == EAGAIN {
                let mut p = PollFd {
                    fd,
                    events: POLLOUT_ONLY,
                    revents: 0,
                };
                unsafe { poll(&mut p, 1, 100) };
                continue;
            }
            return Err(e);
        }
        Ok(())
    }
    pub const POLLIN: i16 = 0x1;
    pub const POLLOUT: i16 = 0x4;
    pub const F_GETFL: i32 = 3;
    pub const F_SETFL: i32 = 4;
    #[cfg(target_os = "linux")]
    pub const O_NONBLOCK: i32 = 0o4000;
    #[cfg(target_os = "macos")]
    pub const O_NONBLOCK: i32 = 0x4;

    pub fn set_nonblocking(fd: i32) {
        unsafe {
            let fl = fcntl(fd, F_GETFL);
            fcntl(fd, F_SETFL, fl | O_NONBLOCK);
        }
    }
}

#[derive(Debug, Clone, Default)]
struct PortOpts {
    packet: u8,
    binary: bool,
    exit_status: bool,
    line: Option<usize>,
    eof: bool,
}

struct PortState {
    owner: Eterm,
    links: Vec<Eterm>,
    stdin: Option<PipeWriter>,
    stdout: Option<PipeReader>,
    child: Option<Child>,
    out: VecDeque<u8>,
    inbuf: Vec<u8>,
    got_eof: bool,
    closed: bool,
    close_after_flush: bool,
    /// `{fd, In, Out}` port: OS file descriptor written by `port_command` (blocking
    /// `write_all` on the caller's scheduler, like `erlang:display_string/2`), if `out`.
    fd_out: Option<i32>,
}

pub struct Port {
    pub id: u64,
    opts: PortOpts,
    st: Mutex<PortState>,
    /// Serialises whole `port_command` writes of an `{fd, In, Out}` port.
    fd_write: Mutex<()>,
}

struct PortTable {
    ports: RwLock<HashMap<u64, Arc<Port>>>,
    next: AtomicU64,
    wake_w: Mutex<PipeWriter>,
    /// Children of closed ports still to be reaped.
    zombies: Mutex<Vec<Child>>,
}

/// Ignores `SIGPIPE` process-wide (once). A `beamc` binary has no Rust `lang_start` doing
/// it, and a write to a port whose program exited must fail with `EPIPE`, not kill the node.
pub fn ignore_sigpipe() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| unsafe {
        sys::signal(sys::SIGPIPE, sys::SIG_IGN);
    });
}

fn table() -> &'static PortTable {
    static T: OnceLock<PortTable> = OnceLock::new();
    ignore_sigpipe();
    T.get_or_init(|| {
        let (r, w) = std::io::pipe().expect("port wake pipe");
        sys::set_nonblocking(r.as_raw_fd());
        sys::set_nonblocking(w.as_raw_fd());
        std::thread::Builder::new()
            .name("beamrt-port-io".into())
            .spawn(move || io_loop(r))
            .expect("port I/O thread");
        PortTable {
            ports: RwLock::new(HashMap::new()),
            next: AtomicU64::new(1),
            wake_w: Mutex::new(w),
            zombies: Mutex::new(Vec::new()),
        }
    })
}

fn wake_io() {
    let w = table().wake_w.lock().unwrap_or_else(|e| e.into_inner());
    unsafe { sys::write(w.as_raw_fd(), [1u8].as_ptr().cast(), 1) };
}

fn get(port: Eterm) -> Option<Arc<Port>> {
    if !port.is_local_port() {
        return None;
    }
    table()
        .ports
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .get(&port.port_id())
        .cloned()
}

pub fn open_count() -> usize {
    table()
        .ports
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .len()
}

// ------------------------------------------------------------------------------------------
// open_port
// ------------------------------------------------------------------------------------------

fn text(t: Eterm) -> Result<String, Exc> {
    crate::bif::text_of(t).ok_or_else(Exc::badarg)
}

/// `erlang:open_port/2`.
pub fn open_port(p: &mut Process, name: Eterm, opts: Eterm) -> Result<Eterm, Exc> {
    if !name.is_tuple()
        || !matches!(name.tuple_elems().len(), 2 | 3)
        || opts.proper_list_len().is_none()
    {
        return Err(Exc::badarg());
    }
    let kind = name.tuple_elems()[0];
    let mut o = PortOpts::default();
    let (mut want_in, mut want_out) = (false, false);
    let mut args: Vec<String> = Vec::new();
    let mut arg0 = None;
    let mut cd = None;
    let mut env: Vec<(String, Option<String>)> = Vec::new();
    let mut stderr_to_stdout = false;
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
                "stderr_to_stdout" => stderr_to_stdout = true,
                _ => return Err(Exc::badarg()),
            }
            continue;
        }
        if !opt.is_tuple() || opt.tuple_elems().len() != 2 {
            return Err(Exc::badarg());
        }
        let (k, v) = (opt.tuple_elems()[0], opt.tuple_elems()[1]);
        if k == a("packet") {
            o.packet = match v.as_small() {
                Some(n @ (1 | 2 | 4)) => n as u8,
                _ => return Err(Exc::badarg()),
            };
        } else if k == a("line") {
            o.line = Some(v.as_small().filter(|n| *n > 0).ok_or_else(Exc::badarg)? as usize);
        } else if k == a("args") {
            for x in v.list_iter() {
                args.push(text(x)?);
            }
        } else if k == a("arg0") {
            arg0 = Some(text(v)?);
        } else if k == a("cd") {
            cd = Some(text(v)?);
        } else if k == a("env") {
            for e in v.list_iter() {
                if !e.is_tuple() || e.tuple_elems().len() != 2 {
                    return Err(Exc::badarg());
                }
                let key = text(e.tuple_elems()[0])?;
                let val = e.tuple_elems()[1];
                env.push((
                    key,
                    if val == Eterm::FALSE {
                        None
                    } else {
                        Some(text(val)?)
                    },
                ));
            }
        } else if k == a("parallelism") || k == a("busy_limits_port") || k == a("busy_limits_msgq")
        {
        } else {
            return Err(Exc::badarg());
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
        return Ok(open_fd_port(
            p,
            o,
            want_in.then_some(fd_in),
            want_out.then_some(fd_out),
        ));
    }
    if name.tuple_elems().len() != 2 {
        return Err(Exc::badarg());
    }
    let target = text(name.tuple_elems()[1])?;
    let mut cmd = if kind == a("spawn_executable") {
        // Like OTP, report a missing / non-executable program from `open_port` itself.
        match std::fs::metadata(&target) {
            Err(_) => return Err(Exc::error(a("enoent"))),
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
    let (in_r, in_w) = std::io::pipe().map_err(|_| Exc::badarg())?;
    let (out_r, out_w) = std::io::pipe().map_err(|_| Exc::badarg())?;
    cmd.stdin(Stdio::from(in_r));
    if stderr_to_stdout {
        cmd.stderr(Stdio::from(out_w.try_clone().map_err(|_| Exc::badarg())?));
    }
    cmd.stdout(Stdio::from(out_w));
    let child = cmd.spawn().map_err(|e| {
        let reason = match e.kind() {
            std::io::ErrorKind::NotFound => a("enoent"),
            std::io::ErrorKind::PermissionDenied => a("eacces"),
            _ => a("eio"),
        };
        Exc::error(reason)
    })?;
    drop(cmd); // closes the parent's copies of the child's pipe ends
    sys::set_nonblocking(in_w.as_raw_fd());
    sys::set_nonblocking(out_r.as_raw_fd());
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let port = Arc::new(Port {
        id,
        opts: o,
        st: Mutex::new(PortState {
            owner: p.pid(),
            links: vec![p.pid()],
            stdin: Some(in_w),
            stdout: Some(out_r),
            child: Some(child),
            out: VecDeque::new(),
            inbuf: Vec::new(),
            got_eof: false,
            closed: false,
            close_after_flush: false,
            fd_out: None,
        }),
        fd_write: Mutex::new(()),
    });
    t.ports
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, port);
    let pt = Eterm::from_port(id);
    p.links.push(pt);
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
fn open_fd_port(p: &mut Process, o: PortOpts, fd_in: Option<i32>, fd_out: Option<i32>) -> Eterm {
    let t = table();
    let id = t.next.fetch_add(1, Ordering::Relaxed);
    let port = Arc::new(Port {
        id,
        opts: o,
        st: Mutex::new(PortState {
            owner: p.pid(),
            links: vec![p.pid()],
            stdin: None,
            stdout: None,
            child: None,
            out: VecDeque::new(),
            inbuf: Vec::new(),
            got_eof: false,
            closed: false,
            close_after_flush: false,
            fd_out,
        }),
        fd_write: Mutex::new(()),
    });
    t.ports
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .insert(id, Arc::clone(&port));
    if let Some(fd) = fd_in {
        FD_READERS.fetch_add(1, Ordering::SeqCst);
        let spawned = std::thread::Builder::new()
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
    p.links.push(pt);
    p.ports.push(id);
    pt
}

/// Blocking `write_all` on an OS file descriptor (`Err(errno)` on failure, e.g. `EPIPE`).
pub fn write_fd_all(fd: i32, data: &[u8]) -> Result<(), i32> {
    ignore_sigpipe();
    sys::write_all(fd, data)
}

/// `{fd, In, _}` reader threads still able to deliver input.
static FD_READERS: AtomicU64 = AtomicU64::new(0);

fn fd_reader(pt: &Arc<Port>, fd: i32) {
    let mut buf = vec![0u8; 64 * 1024];
    loop {
        let r = unsafe { sys::read(fd, buf.as_mut_ptr().cast(), buf.len()) };
        if r < 0 {
            match std::io::Error::last_os_error().raw_os_error() {
                Some(sys::EINTR) => continue,
                Some(sys::EAGAIN) => {
                    let mut pf = sys::PollFd {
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
            scheduler::send_external(owner, |f| {
                heap::make_tuple(f, &[port, crate::atom!("eof")])
            });
        } else {
            close(pt, Eterm::NORMAL);
        }
        return;
    }
}

/// At end of input: an unterminated last line goes out as `{noeol, Line}` (line mode).
fn flush_partial_input(pt: &Port, st: &mut PortState) {
    if pt.opts.packet == 0 && pt.opts.line.is_some() && !st.inbuf.is_empty() {
        let rest = std::mem::take(&mut st.inbuf);
        deliver_line(pt, st.owner, &rest, false);
    }
}

/// True while some port can still deliver a message to a process on its own (a spawned
/// program's output and exit, an `{fd, In, _}` reader): with none, processes
/// blocked in `receive` without a timer can never be woken by I/O.
pub fn may_deliver() -> bool {
    if FD_READERS.load(Ordering::SeqCst) != 0 {
        return true;
    }
    table()
        .ports
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .values()
        .any(|pt| {
            let st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
            !st.closed && st.stdout.is_some()
        })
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
        4 if data.len() <= u32::MAX as usize => {
            v.extend_from_slice(&(data.len() as u32).to_be_bytes())
        }
        _ => return Err(Exc::badarg()),
    }
    v.extend_from_slice(data);
    Ok(v)
}

fn enqueue_command(port: &Port, data: Eterm) -> Result<(), Exc> {
    let mut bytes = Vec::new();
    crate::binary::flatten_iolist(data, &mut bytes).map_err(|_| Exc::badarg())?;
    let framed = frame_out(&port.opts, &bytes)?;
    let mut st = port.st.lock().unwrap_or_else(|e| e.into_inner());
    if let (false, Some(fd)) = (st.closed, st.fd_out) {
        drop(st);
        let w = port.fd_write.lock().unwrap_or_else(|e| e.into_inner());
        let r = sys::write_all(fd, &framed);
        drop(w);
        if let Err(errno) = r {
            // Like the fd driver: a failed write (e.g. EPIPE) closes the port.
            let reason = if errno == 32 {
                crate::atom!("epipe")
            } else {
                crate::atom!("eio")
            };
            if let Some(pt) = get(Eterm::from_port(port.id)) {
                close(&pt, reason);
            }
        }
        return Ok(());
    }
    if st.closed || st.stdin.is_none() {
        return Err(Exc::badarg());
    }
    st.out.extend(framed);
    drop(st);
    wake_io();
    Ok(())
}

/// `port_command(Port, Data)`.
pub fn port_command(_p: &mut Process, port: Eterm, data: Eterm) -> Result<(), Exc> {
    let pt = get(port).ok_or_else(Exc::badarg)?;
    enqueue_command(&pt, data)
}

/// `port_close(Port)`.
pub fn port_close(p: &mut Process, port: Eterm) -> Result<(), Exc> {
    let pt = get(port).ok_or_else(Exc::badarg)?;
    {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        st.links.retain(|l| *l != p.pid());
    }
    p.links.retain(|l| *l != port);
    p.ports.retain(|x| *x != pt.id);
    close(&pt, Eterm::NORMAL);
    Ok(())
}

/// `port_connect(Port, Pid)`.
pub fn port_connect(_p: &mut Process, port: Eterm, pid: Eterm) -> Result<(), Exc> {
    let pt = get(port).ok_or_else(Exc::badarg)?;
    if !pid.is_local_pid() {
        return Err(Exc::badarg());
    }
    let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
    st.owner = pid;
    if !st.links.contains(&pid) {
        st.links.push(pid);
    }
    drop(st);
    if let Some(c) = scheduler::lookup(pid.pid_id()) {
        scheduler::push_signal(&c, crate::mailbox::Signal::Link { from: port }, false);
    }
    Ok(())
}

/// `Port ! {Pid, {command, Data}} | {Pid, close} | {Pid, {connect, NewPid}}`.
pub fn port_message(port: Eterm, _sender: Eterm, msg: Eterm) -> Result<(), crate::binary::BadArg> {
    let Some(pt) = get(port) else { return Ok(()) };
    if !msg.is_tuple() || msg.tuple_elems().len() != 2 {
        return Err(crate::binary::BadArg);
    }
    let (from, cmd) = (msg.tuple_elems()[0], msg.tuple_elems()[1]);
    let owner = pt.st.lock().unwrap_or_else(|e| e.into_inner()).owner;
    if from != owner {
        return Ok(()); // not the connected process: ignored like OTP's badsig
    }
    let a = crate::atom::atom;
    if cmd == a("close") {
        close(&pt, Eterm::NORMAL);
        scheduler::send_external(owner, |f| heap::make_tuple(f, &[port, a("closed")]));
        return Ok(());
    }
    if cmd.is_tuple() && cmd.tuple_elems().len() == 2 {
        let (k, v) = (cmd.tuple_elems()[0], cmd.tuple_elems()[1]);
        if k == a("command") {
            return enqueue_command(&pt, v).map_err(|_| crate::binary::BadArg);
        }
        if k == a("connect") && v.is_local_pid() {
            pt.st.lock().unwrap_or_else(|e| e.into_inner()).owner = v;
            scheduler::send_external(owner, |f| heap::make_tuple(f, &[port, a("connected")]));
            return Ok(());
        }
    }
    Err(crate::binary::BadArg)
}

pub fn link(port: Eterm, pid: Eterm) {
    match get(port) {
        Some(pt) => {
            let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
            if !st.links.contains(&pid) {
                st.links.push(pid);
            }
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
            .retain(|l| *l != pid);
    }
}

/// A linked process exited.
pub fn owner_exited(port: Eterm, pid: Eterm, reason: Eterm) {
    let Some(pt) = get(port) else { return };
    let is_owner = {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        st.links.retain(|l| *l != pid);
        st.owner == pid
    };
    if is_owner || reason != Eterm::NORMAL {
        close(&pt, reason);
    }
}

/// `exit(Port, Reason)`.
pub fn exit_signal(port: Eterm, from: Eterm, reason: Eterm) {
    let Some(pt) = get(port) else { return };
    if reason != Eterm::NORMAL {
        let _ = from;
        close(&pt, reason);
    }
}

/// Closes a port: pipes closed, child left to finish and be reaped, links notified.
fn close(pt: &Arc<Port>, reason: Eterm) {
    let links = {
        let mut st = pt.st.lock().unwrap_or_else(|e| e.into_inner());
        if st.closed {
            return;
        }
        st.closed = true;
        st.stdin = None;
        st.stdout = None;
        if let Some(c) = st.child.take() {
            table()
                .zombies
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push(c);
        }
        std::mem::take(&mut st.links)
    };
    table()
        .ports
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&pt.id);
    let me = Eterm::from_port(pt.id);
    for l in links {
        scheduler::send_exit(me, l, reason, true);
    }
    wake_io();
}

// ------------------------------------------------------------------------------------------
// I/O thread
// ------------------------------------------------------------------------------------------

fn deliver_data(pt: &Port, owner: Eterm, payload: &[u8]) {
    let port = Eterm::from_port(pt.id);
    let binary = pt.opts.binary;
    scheduler::send_external(owner, |f: &mut HeapFrag| {
        let d = if binary {
            heap::make_binary(f, payload)
        } else {
            heap::make_bytelist(f, payload)
        };
        let data = heap::make_tuple(f, &[crate::atom!("data"), d]);
        heap::make_tuple(f, &[port, data])
    });
}

fn deliver_line(pt: &Port, owner: Eterm, line: &[u8], eol: bool) {
    let port = Eterm::from_port(pt.id);
    let binary = pt.opts.binary;
    scheduler::send_external(owner, |f: &mut HeapFrag| {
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

fn io_loop(wake_r: PipeReader) {
    let mut buf = vec![0u8; 64 * 1024];
    loop {
        let ports: Vec<Arc<Port>> = table()
            .ports
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .cloned()
            .collect();
        let mut fds = vec![sys::PollFd {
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
                    fds.push(sys::PollFd {
                        fd: r.as_raw_fd(),
                        events: sys::POLLIN,
                        revents: 0,
                    });
                    map.push((i, true));
                }
            }
            if let Some(w) = &st.stdin {
                if !st.out.is_empty() {
                    fds.push(sys::PollFd {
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
        let n = unsafe { sys::poll(fds.as_mut_ptr(), fds.len() as sys::Nfds, timeout) };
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
            if pt.opts.eof {
                let owner = st.owner;
                st.got_eof = false;
                st.stdout = None;
                drop(st);
                let port = Eterm::from_port(pt.id);
                scheduler::send_external(owner, |f| {
                    heap::make_tuple(f, &[port, crate::atom!("eof")])
                });
                continue;
            }
            let status = match st.child.as_mut().map(|c| c.try_wait()) {
                Some(Ok(Some(s))) => Some(exit_code(s)),
                Some(Ok(None)) => continue, // still running: poll again shortly
                _ => None,
            };
            let owner = st.owner;
            drop(st);
            let port = Eterm::from_port(pt.id);
            if let (true, Some(code)) = (pt.opts.exit_status, status) {
                scheduler::send_external(owner, |f| {
                    let s = heap::make_tuple(f, &[crate::atom!("exit_status"), Eterm::small(code)]);
                    heap::make_tuple(f, &[port, s])
                });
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
