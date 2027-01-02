//! Group leaders and the native `user` (`standard_io`) and `standard_error` I/O servers.
//!
//! Every process has a group leader (`erlang:group_leader/0,2`), inherited on spawn. The
//! default one is `user`, a lazily started runtime *system* process (it keeps a standalone
//! executable alive only while it has work, see `scheduler::wait_user_processes`) that answers OTP's
//! I/O protocol, so OTP's unmodified `io` module works: `io:format/fwrite/put_chars/nl`,
//! `io:get_line/get_chars/setopts/getopts`, `file:read(standard_io, N)`.
//!
//! `{io_request, From, ReplyAs, Request}` is answered with `{io_reply, ReplyAs, Reply}`:
//!
//! * `{put_chars, Enc, Chars}`, `{put_chars, Chars}`, `{put_chars, Enc, M, F, A}` (the
//!   `io_lib:format/2` call runs in the server, as in OTP) -> stdout;
//! * `{get_line, Enc, Prompt}`, `{get_chars, Enc, Prompt, N}` (and the encoding-less forms)
//!   -> stdin, read by an `{fd, 0, 1}` port (its reader thread blocks, no scheduler does);
//!   `eof` at end of input; list mode by default, binaries after `setopts([binary])`;
//! * `{setopts, Opts}`, `getopts`, `{requests, Rs}`; anything else `{error, request}`.
//!
//! `standard_error` is a second instance of the same server, so `io:format(standard_error,
//! ...)` works without kernel's `standard_error` module, as `user` works without `user_drv`.
//! Like OTP's, it writes `put_chars` to fd 2, keeps `getopts`/`setopts`, and answers any other
//! request, input included, with `{error, {request, Request}}`.
//!
//! Who owns the name is decided when the program is linked. A program that contains a module
//! named `standard_error` (kernel's, once linked and kept by the tree shaker) gets no runtime
//! server: as in OTP, the name is there once kernel starts that module's server, and
//! `io:format(standard_error, ...)` is `badarg` before. Any other program gets the runtime's
//! server, started and registered when the program is initialized, before any of its code
//! runs (it is found by name, and a name lookup that started a server would race with every
//! other first lookup). `register/2` has no special case for the name: while it is taken,
//! registering it is `badarg`, as for any name. It is a system process, as `user` is.
//!
//! The servers trap exits, as OTP's `group` (`group.erl:133`): only `kill` ends them by signal.
//! When the `user` server ends with any reason other than `shutdown` (killed, or ended by
//! `system_limit` past its stack reservation), the runtime starts a new one and registers it as
//! `user` unless the name is taken, as OTP's `user_drv` does (29.1.2 `user_drv.erl:582-587`).
//! Processes keep the group leader they had: one whose leader was the old server gets
//! `terminated` from `io` calls, as in OTP; `io:format(user, ...)` and kernel's `logger_std_h`
//! (which writes with `io:put_chars(user, ...)`) reach the new server. The new server answers
//! input requests `{error, enotsup}`, as OTP's does: `user_drv` keeps the old server as its
//! current group and refuses reads from any other (29.1.2 `user_drv.erl:496-504`). After a
//! `shutdown` exit nothing is restarted and the name stays free.

use crate::bif::{self, BifResult};
use crate::heap;
use crate::process::{self, Entry, Process};
#[cfg(not(target_arch = "wasm32"))]
use crate::process::ProcessCtx;
use crate::scheduler;
use crate::term::Eterm;
use beamc_core::abi;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Once, OnceLock};

static USER: OnceLock<Eterm> = OnceLock::new();
/// The `user` server the runtime restarts when it ends (OTP `user_drv`'s `#state.user`): the
/// first one, then each restarted one; 0 once none is (after a `shutdown` exit, or when the name
/// was taken by another process at restart).
pub(crate) static CURRENT_USER: AtomicU64 = AtomicU64::new(0);
/// Whether the runtime's `standard_error` server was started.
static STANDARD_ERROR: Once = Once::new();

/// The first `user` I/O server (started on first use). It stays every process's default group
/// leader after it ends, as in OTP, where processes inherit the leader they were spawned with:
/// a restarted server gets the `user` name, not the processes of the old one.
pub fn user_pid() -> Eterm {
    *USER.get_or_init(|| {
        let pid = scheduler::spawn_user_io(UserIo::new());
        CURRENT_USER.store(pid.0, Ordering::SeqCst);
        scheduler::register_name(crate::atom!("user"), pid);
        pid
    })
}

/// A portable service process `pid` ended with `reason`, after its name was released. If it is
/// the current `user` server and the reason is not `shutdown`, starts a new one and registers it
/// as `user` unless that name is taken (OTP 29.1.2 kernel `user_drv.erl:582-587` with
/// `start_user/0` at :376-385). No retry limit or delay: OTP has none.
pub(crate) fn service_exited(pid: Eterm, reason: Eterm) {
    if CURRENT_USER
        .compare_exchange(pid.0, 0, Ordering::SeqCst, Ordering::SeqCst)
        .is_err()
        || reason == crate::atom!("shutdown")
    {
        return;
    }
    let name = crate::atom!("user");
    if scheduler::whereis(name).is_some() {
        return;
    }
    let new = scheduler::spawn_user_io(UserIo::restarted());
    let _ = CURRENT_USER.compare_exchange(0, new.0, Ordering::SeqCst, Ordering::SeqCst);
    if !scheduler::register_name(name, new) {
        // Another process took the name since the look-up: as in OTP, that process is `user`
        // and this server is not needed. Its exit finds it is no longer current.
        let _ = CURRENT_USER.compare_exchange(new.0, 0, Ordering::SeqCst, Ordering::SeqCst);
        scheduler::send_exit(new, new, crate::atom!("kill"), false);
    }
}

/// Starts and registers the runtime's `standard_error` server, unless the program contains a
/// module named `standard_error` (kernel's), whose server owns the name. Called once, while the program is
/// initialized and before any of its code runs.
pub(crate) fn start_standard_error() {
    let name = crate::atom!("standard_error");
    if crate::program::has_module(name.atom_id()) {
        return;
    }
    STANDARD_ERROR.call_once(|| {
        let pid = scheduler::spawn_user_io(UserIo::standard_error());
        scheduler::register_name(name, pid);
    });
}

/// The group leader of `p` (`user` unless set).
pub fn group_leader_of(p: &mut Process) -> Eterm {
    let sh = p.shared();
    group_leader_into(sh, p)
}

/// The group leader of the process `sh` belongs to, copied into `out` (which need not be
/// that process's heap: process_info builds its reply in a fragment).
pub(crate) fn group_leader_into<A: heap::TermAlloc + ?Sized>(
    sh: &crate::process::Shared,
    out: &mut A,
) -> Eterm {
    let leader = sh.group_leader.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(leader) = leader.as_ref() {
        return heap::copy_term(leader.term, out);
    }
    drop(leader);
    let user = user_pid();
    let mut leader = sh.group_leader.lock().unwrap_or_else(|e| e.into_inner());
    let leader = leader.get_or_insert_with(|| heap::OwnedTerm::immediate(user));
    heap::copy_term(leader.term, out)
}

/// `erlang:group_leader/0`.
pub fn group_leader0(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(group_leader_of(p))
}

pub(crate) fn install_group_leader(shared: &crate::process::Shared, leader: heap::OwnedTerm) {
    *shared
        .group_leader
        .lock()
        .unwrap_or_else(|e| e.into_inner()) = Some(leader);
}

/// `net_kernel:dflag_unicode_io/1` (a BIF in OTP): every local I/O server speaks the
/// unicode-aware protocol.
pub fn dflag_unicode_io(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::TRUE)
}

/// `io:printable_range/0` (a BIF in OTP): `latin1`, the default of `erl` without `+pc`.
pub fn printable_range(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(crate::atom!("latin1"))
}

// ------------------------------------------------------------------------------------------
// The server
// ------------------------------------------------------------------------------------------

/// State owned by the `user` process. All movable terms that span actions
/// are in `Process::roots` or the published x registers.
#[doc(hidden)]
pub struct UserIo {
    /// `standard_error`: output on fd 2, no input.
    stderr: bool,
    binary: bool,
    unicode: bool,
    /// Unconsumed input is `inbuf[inpos..]`. Drop the consumed prefix once per read.
    inbuf: Vec<u8>,
    inpos: usize,
    eof: bool,
    stdin: Option<Eterm>,
    /// False for a restarted `user`, which answers input requests `{error, enotsup}`: in OTP
    /// 29.1.2 `user_drv` keeps the old server as its current group, so it refuses the new
    /// one's reads (`user_drv.erl:496-504`).
    reads: bool,
    reply_base: usize,
    continuation: Continuation,
}

enum Continuation {
    Idle,
    Input(Input),
    Bif {
        encoding: Eterm,
        index: usize,
        args_start: usize,
    },
    Compiled {
        encoding: Eterm,
    },
}

#[derive(Clone, Copy)]
enum Input {
    Line { unicode: bool },
    Chars { unicode: bool, count: usize },
}

enum Event {
    Ready,
    Message(Eterm),
    Bif(BifResult),
    Compiled(u64),
}

enum Action {
    Receive(Option<Eterm>),
    CallBif { index: usize, args_start: usize },
    CallCompiled(usize),
    Yield,
    Exit,
}

impl UserIo {
    pub(crate) fn new() -> Self {
        Self {
            stderr: false,
            binary: false,
            unicode: true,
            inbuf: Vec::new(),
            inpos: 0,
            eof: false,
            stdin: None,
            reads: true,
            reply_base: 0,
            continuation: Continuation::Idle,
        }
    }

    /// A restarted `user` server: it writes, and refuses input (see `reads`).
    pub(crate) fn restarted() -> Self {
        Self {
            reads: false,
            ..Self::new()
        }
    }

    pub(crate) fn standard_error() -> Self {
        Self {
            stderr: true,
            eof: true,
            ..Self::new()
        }
    }

    fn step(&mut self, p: &mut Process, event: Event) -> Action {
        if p.yield_reason == process::Y_EXIT {
            return Action::Exit;
        }
        let result = match (&self.continuation, event) {
            (Continuation::Idle, Event::Ready) => return Action::Receive(None),
            (Continuation::Idle, Event::Message(msg)) => return self.handle_message(p, msg),
            (Continuation::Input(_), Event::Ready) => return Action::Receive(self.stdin),
            (Continuation::Input(input), Event::Message(msg)) => {
                let input = *input;
                if let [_, _, _] = msg.tuple_elems() {
                    // `{'EXIT', Stdin, _}`: the port was closed by an exit signal; the
                    // server traps exits (as OTP's `group`), so this is end of input.
                    self.eof = true;
                    self.stdin = None;
                } else {
                    self.stdin_msg(msg.tuple_elems()[1]);
                }
                match self.read(p, input) {
                    Ok(reply) => reply,
                    Err(action) => return action,
                }
            }
            (
                Continuation::Bif {
                    index, args_start, ..
                },
                Event::Ready,
            ) => {
                return Action::CallBif {
                    index: *index,
                    args_start: *args_start,
                };
            }
            (Continuation::Bif { .. }, Event::Bif(Err(e))) if e.is_trap() => {
                return Action::Yield;
            }
            (
                Continuation::Bif {
                    encoding,
                    args_start,
                    ..
                },
                Event::Bif(result),
            ) => {
                p.roots.truncate(*args_start);
                self.format_result(p, *encoding, result.ok())
            }
            (Continuation::Compiled { encoding }, Event::Compiled(result)) => {
                p.ctx.set_saved_pc(beamc_wasm_abi::SITE_NONE as usize);
                p.ctx.x_regs = [Eterm::NIL.0; abi::CTX_X_REG_COUNT];
                p.live_x = 0;
                let result = if result == abi::TERM_THE_NON_VALUE {
                    p.ctx.exc_class = abi::EXC_NONE;
                    p.ctx.exc_reason = Eterm::NIL.0;
                    p.ctx.exc_trace = Eterm::NIL.0;
                    p.raw_trace.clear();
                    None
                } else {
                    Some(Eterm(result))
                };
                self.format_result(p, *encoding, result)
            }
            _ => unreachable!("user I/O event does not match its continuation"),
        };
        self.dispatch(p, None, result)
    }

    fn handle_message(&mut self, p: &mut Process, msg: Eterm) -> Action {
        if msg.is_tuple() {
            match msg.tuple_elems() {
                [tag, from, reply_as, request]
                    if *tag == crate::atom!("io_request") && from.is_pid() =>
                {
                    self.reply_base = p.roots.len();
                    p.roots.extend([*from, *reply_as]);
                    return self.dispatch(p, Some(*request), Eterm::OK);
                }
                [port, what] if Some(*port) == self.stdin => self.stdin_msg(*what),
                [tag, port, _] if *tag == crate::atom!("EXIT") && Some(*port) == self.stdin => {
                    // The stdin port was closed by an exit signal while no read waited: end
                    // of input, as when it happens during a read.
                    self.eof = true;
                    self.stdin = None;
                }
                _ => {}
            }
        }
        Action::Receive(None)
    }

    /// Each active batch has one rooted cursor. Pop finished batches in place,
    /// preserving the last reply and the early exit on `{error, _}`.
    fn dispatch(
        &mut self,
        p: &mut Process,
        mut request: Option<Eterm>,
        mut reply: Eterm,
    ) -> Action {
        loop {
            let req = match request.take() {
                Some(req) => req,
                None => {
                    if reply.is_tuple()
                        && matches!(reply.tuple_elems(), [tag, _] if *tag == crate::atom!("error"))
                    {
                        break;
                    }
                    let mut next = None;
                    while p.roots.len() > self.reply_base + 2 {
                        let cursor = p.roots.last_mut().unwrap();
                        if cursor.is_cons() {
                            next = Some(cursor.head());
                            *cursor = cursor.tail();
                            break;
                        }
                        p.roots.pop();
                    }
                    let Some(req) = next else { break };
                    req
                }
            };

            reply = match self.request(p, req) {
                Ok(reply) => reply,
                Err(action) => return action,
            };
        }
        let from = p.roots[self.reply_base];
        let reply_as = p.roots[self.reply_base + 1];
        let msg = heap::make_tuple(p, &[crate::atom!("io_reply"), reply_as, reply]);
        let _ = scheduler::send(Some(p), from, msg, false);
        p.roots.truncate(self.reply_base);
        self.continuation = Continuation::Idle;
        Action::Receive(None)
    }

    fn request(&mut self, p: &mut Process, req: Eterm) -> Result<Eterm, Action> {
        if self.stderr {
            if let Some(reply) = standard_error_reply(p, req) {
                return Ok(reply);
            }
        }
        if !req.is_tuple() {
            return Ok(if req == crate::atom!("getopts") {
                self.getopts(p)
            } else {
                error(p, "request")
            });
        }
        Ok(match req.tuple_elems() {
            [tag, enc, chars] if *tag == crate::atom!("put_chars") => {
                put_chars(p, *enc, *chars, self.stderr)
            }
            [tag, chars] if *tag == crate::atom!("put_chars") => {
                put_chars(p, crate::atom!("latin1"), *chars, self.stderr)
            }
            [tag, enc, m, f, args] if *tag == crate::atom!("put_chars") => {
                if let Some(action) = self.format(p, *enc, *m, *f, *args) {
                    return Err(action);
                }
                error(p, "put_chars")
            }
            [tag, enc, _] if *tag == crate::atom!("get_line") => self.read(
                p,
                Input::Line {
                    unicode: *enc == crate::atom!("unicode"),
                },
            )?,
            [tag, _] if *tag == crate::atom!("get_line") => {
                self.read(p, Input::Line { unicode: false })?
            }
            [tag, enc, _, count] if *tag == crate::atom!("get_chars") => {
                self.get_chars(p, *enc == crate::atom!("unicode"), *count)?
            }
            [tag, _, count] if *tag == crate::atom!("get_chars") => {
                self.get_chars(p, false, *count)?
            }
            [tag, opts] if *tag == crate::atom!("setopts") => self.setopts(p, *opts),
            [tag] if *tag == crate::atom!("getopts") => self.getopts(p),
            [tag, reqs] if *tag == crate::atom!("requests") => {
                p.roots.push(*reqs);
                Eterm::OK
            }
            _ => error(p, "request"),
        })
    }

    fn format(
        &mut self,
        p: &mut Process,
        encoding: Eterm,
        m: Eterm,
        f: Eterm,
        args: Eterm,
    ) -> Option<Action> {
        let n = args.proper_list_len()?;
        if n >= abi::CTX_X_MAX_ARGS || !m.is_atom() || !f.is_atom() {
            return None;
        }
        // Store only immediates in the continuation. Every non-Unicode encoding
        // takes the same byte-oriented path, even for a malformed encoding term.
        let encoding = if encoding == crate::atom!("unicode") || encoding == crate::atom!("utf8") {
            crate::atom!("unicode")
        } else {
            crate::atom!("latin1")
        };
        if let Some(index) = bif::lookup(m, f, n) {
            let args_start = p.roots.len();
            p.roots.extend(args.list_iter());
            self.continuation = Continuation::Bif {
                encoding,
                index,
                args_start,
            };
            return Some(Action::CallBif { index, args_start });
        }
        let code = crate::exports::lookup_export(m, f, n as u32)?;
        for (i, x) in args.list_iter().enumerate() {
            p.set_x(i, x);
        }
        p.live_x = n;
        p.ctx.set_saved_pc(beamc_wasm_abi::SITE_NONE as usize);
        self.continuation = Continuation::Compiled { encoding };
        Some(Action::CallCompiled(code))
    }

    fn format_result(&self, p: &mut Process, encoding: Eterm, result: Option<Eterm>) -> Eterm {
        match result {
            Some(chars) => put_chars(p, encoding, chars, self.stderr),
            None => error(p, "put_chars"),
        }
    }

    fn stdin_msg(&mut self, what: Eterm) {
        if what == crate::atom!("eof") {
            self.eof = true;
        } else if what.is_tuple() {
            if let [tag, bytes] = what.tuple_elems() {
                if *tag == crate::atom!("data") {
                    if let Some(bytes) = crate::binary::as_bytes(*bytes) {
                        self.inbuf.drain(..self.inpos);
                        self.inpos = 0;
                        self.inbuf.extend_from_slice(bytes);
                    }
                }
            }
        }
    }

    /// Opens the stdin port on the first incomplete read.
    #[cfg(target_arch = "wasm32")]
    fn stdin_port(&mut self, _: &mut Process) -> Option<Eterm> {
        self.eof = true;
        None
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn stdin_port(&mut self, p: &mut Process) -> Option<Eterm> {
        if self.eof {
            return None;
        }
        if self.stdin.is_none() {
            let name = heap::make_tuple(p, &[crate::atom!("fd"), Eterm::small(0), Eterm::small(1)]);
            let opts = heap::make_list(
                p,
                &[
                    crate::atom!("in"),
                    crate::atom!("binary"),
                    crate::atom!("eof"),
                    crate::atom!("stream"),
                ],
            );
            self.stdin = crate::port::open_port(p, name, opts).ok();
            self.eof = self.stdin.is_none();
        }
        self.stdin
    }

    fn read(&mut self, p: &mut Process, input: Input) -> Result<Eterm, Action> {
        if !self.reads {
            return Ok(error(p, "enotsup"));
        }
        let start = self.inpos;
        let buf = &self.inbuf[start..];
        let (unicode, bytes) = match input {
            Input::Line { unicode } => {
                (unicode, buf.iter().position(|&c| c == b'\n').map(|i| i + 1))
            }
            Input::Chars { unicode, count } => (unicode, take_chars(buf, count, unicode)),
        };
        let reply = if let Some(bytes) = bytes {
            self.inpos += bytes;
            self.data(p, &self.inbuf[start..self.inpos], unicode)
        } else if let Some(port) = self.stdin_port(p) {
            self.continuation = Continuation::Input(input);
            return Err(Action::Receive(Some(port)));
        } else if start == self.inbuf.len() {
            crate::atom!("eof")
        } else {
            self.inpos = self.inbuf.len();
            self.data(p, &self.inbuf[start..], unicode)
        };
        Ok(reply)
    }

    fn get_chars(&mut self, p: &mut Process, unicode: bool, n: Eterm) -> Result<Eterm, Action> {
        match bif::as_usize(n) {
            Ok(count) => self.read(p, Input::Chars { unicode, count }),
            Err(_) => Ok(error(p, "get_chars")),
        }
    }

    fn data(&self, p: &mut Process, bytes: &[u8], unicode: bool) -> Eterm {
        if self.binary {
            return heap::make_binary(p, bytes);
        }
        if unicode {
            if let Ok(s) = std::str::from_utf8(bytes) {
                return heap::make_charlist(p, s);
            }
        }
        heap::make_bytelist(p, bytes)
    }

    fn setopts(&mut self, p: &mut Process, opts: Eterm) -> Eterm {
        if opts.proper_list_len().is_none() {
            return error(p, "enotsup");
        }
        for o in opts.list_iter() {
            if o == crate::atom!("binary") {
                self.binary = true;
            } else if o == crate::atom!("list") {
                self.binary = false;
            } else if o.is_tuple() {
                if let [key, v] = o.tuple_elems() {
                    if *key == crate::atom!("binary") {
                        self.binary = *v == Eterm::TRUE;
                    } else if *key == crate::atom!("encoding") {
                        self.unicode = *v == crate::atom!("unicode") || *v == crate::atom!("utf8");
                    }
                }
            }
        }
        Eterm::OK
    }

    fn getopts(&self, p: &mut Process) -> Eterm {
        let b = heap::make_tuple(p, &[crate::atom!("binary"), Eterm::from_bool(self.binary)]);
        let enc = if self.unicode {
            crate::atom!("unicode")
        } else {
            crate::atom!("latin1")
        };
        let e = heap::make_tuple(p, &[crate::atom!("encoding"), enc]);
        heap::make_list(p, &[b, e])
    }
}

fn user_action(p: &mut Process, event: Event) -> Action {
    if p.pending_exit.is_some() {
        scheduler::mark_exit(p);
    }
    let Entry::UserIo(state) = &mut p.entry else {
        unreachable!()
    };
    let mut io = state.take().expect("running user I/O state");
    let action = io.step(p, event);
    p.entry = Entry::UserIo(Some(io));
    action
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn wasm_user_step(p: &mut Process, result: Option<u64>) -> Option<usize> {
    let mut event = result.map_or(Event::Ready, Event::Compiled);
    loop {
        event = match user_action(p, event) {
            Action::Exit => return None,
            Action::Receive(port) => {
                if p.ctx.reds_left <= 0 {
                    p.yield_reason = process::Y_YIELD;
                    return None;
                }
                if p.gc_wanted() {
                    crate::gc::collect(p, 0, false);
                }
                let msg = poll_message(p, port)?;
                p.ctx.reds_left -= 1;
                Event::Message(msg)
            }
            Action::CallBif { index, args_start } => {
                let args = p.roots[args_start..].to_vec();
                Event::Bif(bif::call(p, index, &args))
            }
            Action::CallCompiled(entry) => return Some(entry),
            Action::Yield => {
                p.yield_reason = process::Y_YIELD;
                return None;
            }
        };
    }
}

/// Runs the portable service on the native process ABI. The Rust adapter holds
/// no request state when it yields or calls a compiled x-entry.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) extern "C" fn user_entry(ctx: *mut ProcessCtx) -> u64 {
    use crate::asm_ctx::drive;
    let step = |result: Option<u64>| {
        if result.is_some() { crate::exports::discard_entry(unsafe { crate::process::from_ctx(ctx) }); }
        let event = result.map_or(Event::Ready, Event::Compiled);
        user_step(ctx, event)
    };
    unsafe { drive(ctx, Some(crate::exports::call_xentry), step) }
}

#[cfg(not(target_arch = "wasm32"))]
fn user_step(ctx: *mut ProcessCtx, mut event: Event) -> crate::asm_ctx::Step<u64> {
    use crate::asm_ctx::Step;
    loop {
        let p = unsafe { process::from_ctx(ctx) };
        event = match user_action(p, event) {
            Action::Exit => return Step::Done(Eterm::NORMAL.0),
            Action::Receive(port) => {
                if port.is_none() && p.gc_wanted() {
                    p.ctx.set_saved_pc(beamc_wasm_abi::SITE_NONE as usize);
                    crate::gc::collect(p, 0, false);
                }
                match poll_message(p, port) {
                    Some(message) => Event::Message(message),
                    None if p.yield_reason == process::Y_EXIT => return Step::Done(Eterm::NORMAL.0),
                    None => return Step::Suspend,
                }
            }
            Action::CallBif { index, args_start } => {
                let args = p.roots[args_start..].to_vec();
                Event::Bif(bif::call(p, index, &args))
            }
            Action::CallCompiled(entry) => return Step::Call(entry),
            Action::Yield => {
                p.yield_reason = process::Y_YIELD;
                return Step::Suspend;
            }
        };
    }
}

/// Scans the available mailbox and reports a wait without suspending a Rust frame.
/// An outstanding input request selects only messages from the stdin port.
fn poll_message(p: &mut Process, port: Option<Eterm>) -> Option<Eterm> {
    loop {
        scheduler::fetch_signals(p);
        if p.pending_exit.is_some() {
            scheduler::mark_exit(p);
            return None;
        }
        while let Some(msg) = p.mbox.peek() {
            if p.shared().prio_hint.load(Ordering::Relaxed) != 0 {
                scheduler::fetch_signals(p);
                p.mbox.reset_to_priority();
                continue;
            }
            if port.is_none_or(|port| {
                msg.is_tuple()
                    && match msg.tuple_elems() {
                        [id, _] => *id == port,
                        [tag, id, _] => *tag == crate::atom!("EXIT") && *id == port,
                        _ => false,
                    }
            }) {
                return Some(scheduler::recv_remove(p));
            }
            p.mbox.advance();
        }
        if scheduler::recv_wait_body(p, -1) == crate::asm_ctx::BLOCK {
            return None;
        }
    }
}

fn error(p: &mut Process, what: &str) -> Eterm {
    let w = crate::atom::atom(what);
    heap::make_tuple(p, &[crate::atom!("error"), w])
}

/// Bytes of `chars` in `enc` as written to stdout (`unicode`: UTF-8; `latin1`: bytes).
fn output_bytes(enc: Eterm, chars: Eterm) -> Option<Vec<u8>> {
    let mut v = Vec::new();
    if enc == crate::atom!("unicode") || enc == crate::atom!("utf8") {
        if crate::binary::flatten_iolist(chars, &mut v).is_ok() && v.is_ascii() {
            return Some(v);
        }
        v.clear();
        crate::re::chardata_utf8(chars, &mut v).ok()?;
        Some(v)
    } else {
        crate::binary::flatten_iolist(chars, &mut v).ok()?;
        Some(v)
    }
}

fn put_chars(p: &mut Process, enc: Eterm, chars: Eterm, stderr: bool) -> Eterm {
    match output_bytes(enc, chars) {
        Some(b) => {
            if stderr {
                let _ = crate::sys::fd::write_fd_all(2, &b);
            } else {
                write_stdout(&b);
            }
            crate::atom!("ok")
        }
        None => error(p, "put_chars"),
    }
}

/// `standard_error` answers what OTP's does not support, input included, with
/// `{error, {request, Request}}`; `None` for the requests it shares with `user`.
fn standard_error_reply(p: &mut Process, req: Eterm) -> Option<Eterm> {
    let shared = if req.is_tuple() {
        match req.tuple_elems() {
            [tag, ..] => [
                crate::atom!("put_chars"),
                crate::atom!("setopts"),
                crate::atom!("getopts"),
                crate::atom!("requests"),
            ]
            .contains(tag),
            [] => false,
        }
    } else {
        req == crate::atom!("getopts")
    };
    if shared {
        return None;
    }
    let reason = heap::make_tuple(p, &[crate::atom!("request"), req]);
    Some(heap::make_tuple(p, &[crate::atom!("error"), reason]))
}

/// Writes to fd 1 (unbuffered, ordered with fd ports and display_string).
pub fn write_stdout(bytes: &[u8]) {
    crate::sys::fd::write_stdout(bytes);
}

/// Length in bytes of the first `n` characters of `buf` (bytes, or UTF-8 sequences with
/// `unicode`); `None` if `buf` does not hold them all yet.
fn take_chars(buf: &[u8], n: usize, unicode: bool) -> Option<usize> {
    if !unicode {
        return (buf.len() >= n).then_some(n);
    }
    let mut i = 0;
    for _ in 0..n {
        if i >= buf.len() {
            return None;
        }
        // A sequence split across two reads: wait for the rest (at end of input the
        // caller hands over whatever is left).
        let len = match buf[i] {
            0xC0..=0xDF => 2,
            0xE0..=0xEF => 3,
            0xF0..=0xF7 => 4,
            _ => 1,
        };
        if i + len > buf.len() {
            return None;
        }
        i += len;
    }
    Some(i)
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::scheduler::{spawn_and_wait, SpawnOpts};

    #[test]
    fn put_chars_dirty_callback_returns_to_the_user_server() {
        bif::link_all_bif_families();
        let result = spawn_and_wait(
            |h| {
                let user = user_pid();
                let atom = crate::atom::atom;
                // The worker asserts it is on another thread, outside the
                // calling BIF. A thousand empty lists are valid chardata.
                let args = h.list(&[atom("dirty_io"), atom("copy"), Eterm::NIL]);
                let request = h.tuple(&[atom("put_chars"), atom("unicode"), atom("erts_debug"), atom("dirty"), args]);
                let tag = Eterm::small(47);
                let msg = h.tuple(&[atom("io_request"), h.pid(), tag, request]);
                h.send(user, msg);
                let reply = h.receive_any(None).unwrap();
                assert_eq!(reply.tuple_elems(), &[atom("io_reply"), tag, Eterm::OK]);
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    #[test]
    fn nested_io_requests_use_rooted_cursors() {
        let result = spawn_and_wait(
            |h| {
                let user = user_pid();
                let mut request = crate::atom!("getopts");
                // Exceeds the Rust process stack if batch requests are dispatched recursively.
                for _ in 0..10_000 {
                    let requests = h.list(&[request]);
                    request = h.tuple(&[crate::atom!("requests"), requests]);
                }
                let tag = h.make_ref();
                let msg = h.tuple(&[crate::atom!("io_request"), h.pid(), tag, request]);
                h.send(user, msg);
                let reply = h
                    .receive_any(Some(std::time::Duration::from_secs(5)))
                    .expect("io_reply");
                let [kind, _, opts] = reply.tuple_elems() else {
                    panic!("invalid I/O reply")
                };
                assert_eq!(*kind, crate::atom!("io_reply"));
                let items: Vec<_> = opts.list_iter().collect();
                assert!(items
                    .iter()
                    .any(|item| item.tuple_elems() == [crate::atom!("binary"), Eterm::FALSE]));
            },
            SpawnOpts::default(),
        );
        assert_eq!(result.term, Eterm::NORMAL);
    }

    #[test]
    fn take_chars_waits_for_a_utf8_sequence_split_across_reads() {
        let s = "aé€😀".as_bytes(); // 1 + 2 + 3 + 4 bytes
        assert_eq!(take_chars(s, 4, true), Some(10));
        assert_eq!(take_chars(s, 2, true), Some(3));
        // Every cut inside a multi-byte character must wait for more input.
        for cut in [2, 4, 5, 7, 8, 9] {
            assert_eq!(take_chars(&s[..cut], 4, true), None, "cut at {cut}");
        }
        assert_eq!(take_chars(&s[..2], 2, true), None);
        assert_eq!(take_chars(&s[..6], 3, true), Some(6));
        assert_eq!(take_chars(&s[..5], 2, true), Some(3));
        assert_eq!(take_chars(&s[..5], 3, true), None);
        assert_eq!(take_chars(&s[..5], 5, false), Some(5));
        assert_eq!(take_chars(&s[..5], 6, false), None);
    }
}
