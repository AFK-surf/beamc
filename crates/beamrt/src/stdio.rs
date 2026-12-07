//! Group leaders and the native `user` I/O server (`standard_io`).
//!
//! Every process has a group leader (`erlang:group_leader/0,2`), inherited on spawn. The
//! default one is `user`, a lazily started runtime *system* process (it never keeps a
//! standalone executable alive, see `scheduler::wait_user_processes`) that answers OTP's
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

use crate::bif::{self, BifResult, Exc};
use crate::heap;
use crate::process::{Proc, Process};
use crate::scheduler;
use crate::term::Eterm;
use beamc_core::abi;
use std::sync::atomic::Ordering;
use std::sync::OnceLock;

static USER: OnceLock<Eterm> = OnceLock::new();

/// The `user` I/O server (started on first use).
pub fn user_pid() -> Eterm {
    *USER.get_or_init(|| {
        let pid = scheduler::spawn_rust(
            user_server,
            scheduler::SpawnOpts {
                stack_reserve: crate::exports::COMPILED_STACK_RESERVE,
                ..Default::default()
            },
            None,
        );
        scheduler::set_system_process(pid);
        scheduler::register_name(crate::atom!("user"), pid);
        pid
    })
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

/// `erlang:group_leader(GroupLeader, Pid)`.
pub fn group_leader2(_: &mut Process, args: &[Eterm]) -> BifResult {
    set_group_leader(args[0], args[1])
}

pub(crate) fn set_group_leader(leader: Eterm, pid: Eterm) -> BifResult {
    if !leader.is_pid() || !pid.is_local_pid() {
        return Err(Exc::badarg());
    }
    let target = scheduler::lookup(pid.pid_id())
        .filter(|p| p.sh.alive.load(Ordering::Acquire))
        .ok_or_else(Exc::badarg)?;
    install_group_leader(&target.sh, heap::OwnedTerm::copy_of(leader));
    Ok(Eterm::TRUE)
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

struct Io {
    binary: bool,
    unicode: bool,
    /// Unconsumed input is `inbuf[inpos..]`: requests advance `inpos` instead of shifting the
    /// buffer (a line at a time from a 64 KiB read was a quadratic memmove); the consumed
    /// prefix is dropped once per read, in [`stdin_msg`].
    inbuf: Vec<u8>,
    inpos: usize,
    eof: bool,
    stdin: Option<Eterm>,
}

fn user_server(h: &mut Proc) {
    let mut io = Io {
        binary: false,
        unicode: true,
        inbuf: Vec::new(),
        inpos: 0,
        eof: false,
        stdin: None,
    };
    loop {
        h.gc_if_needed();
        let Some(m) = h.receive_any(None) else {
            continue;
        };
        if !m.is_tuple() {
            continue;
        }
        let e = m.tuple_elems();
        if e.len() == 4 && e[0] == crate::atom!("io_request") && e[1].is_pid() {
            let base = h.process().roots.len();
            h.push_root(e[1]);
            h.push_root(e[2]);
            let req = e[3];
            let reply = request(h, &mut io, req);
            let (from, reply_as) = (h.root(base), h.root(base + 1));
            let msg = h.tuple(&[crate::atom!("io_reply"), reply_as, reply]);
            h.send(from, msg);
            h.process().roots.truncate(base);
        } else if e.len() == 2 && Some(e[0]) == io.stdin {
            stdin_msg(&mut io, e[1]);
        }
    }
}

fn request(h: &mut Proc, io: &mut Io, req: Eterm) -> Eterm {
    if !req.is_tuple() {
        return if req == crate::atom!("getopts") {
            getopts(h, io)
        } else {
            error(h, "request")
        };
    }
    let e = req.tuple_elems();
    let tag = e[0];
    match (e.len(), crate::atom::name(tag.atom_id()).unwrap_or("")) {
        _ if !tag.is_atom() => error(h, "request"),
        (3, "put_chars") => put_chars(h, e[1], e[2]),
        (2, "put_chars") => put_chars(h, crate::atom!("latin1"), e[1]),
        (5, "put_chars") => {
            let enc = e[1];
            let base = h.process().roots.len();
            h.push_root(enc);
            let r = call_mfa(h, e[2], e[3], e[4]);
            let enc = h.root(base);
            h.process().roots.truncate(base);
            match r {
                Some(chars) => put_chars(h, enc, chars),
                None => error(h, "put_chars"),
            }
        }
        (3, "get_line") => get_line(h, io, e[1] == crate::atom!("unicode")),
        (2, "get_line") => get_line(h, io, false),
        (4, "get_chars") => get_chars(h, io, e[1] == crate::atom!("unicode"), e[3]),
        (3, "get_chars") => get_chars(h, io, false, e[2]),
        (2, "setopts") => setopts(h, io, e[1]),
        (1, "getopts") => getopts(h, io),
        (2, "requests") => {
            let mut last = crate::atom!("ok");
            let reqs: Vec<Eterm> = e[1].list_iter().collect();
            let base = h.process().roots.len();
            for r in &reqs {
                h.push_root(*r);
            }
            for i in 0..reqs.len() {
                let r = h.root(base + i);
                last = request(h, io, r);
                if last.is_tuple()
                    && last.tuple_elems().len() == 2
                    && last.tuple_elems()[0] == crate::atom!("error")
                {
                    break;
                }
            }
            h.process().roots.truncate(base);
            last
        }
        _ => error(h, "request"),
    }
}

fn error(h: &mut Proc, what: &str) -> Eterm {
    let w = crate::atom::atom(what);
    h.tuple(&[crate::atom!("error"), w])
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

fn put_chars(h: &mut Proc, enc: Eterm, chars: Eterm) -> Eterm {
    match output_bytes(enc, chars) {
        Some(b) => {
            write_stdout(&b);
            crate::atom!("ok")
        }
        None => error(h, "put_chars"),
    }
}

/// Writes to fd 1 (unbuffered: ordered with `{fd, _, 1}` ports and `display_string`).
pub fn write_stdout(b: &[u8]) {
    use std::io::Write;
    // Anything Rust's own stdout buffered goes first.
    let _ = std::io::stdout().flush();
    let _ = crate::port::write_fd_all(1, b);
}

/// Applies `M:F(A...)` in the server (a BIF, or compiled code called with the BEAM ABI on
/// this process's stack). `None` if it is undefined or raised.
fn call_mfa(h: &mut Proc, m: Eterm, f: Eterm, args: Eterm) -> Option<Eterm> {
    let n = args.proper_list_len()?;
    if n >= abi::CTX_X_MAX_ARGS || !m.is_atom() || !f.is_atom() {
        return None;
    }
    if let Some(idx) = bif::lookup(m, f, n) {
        // The arguments live on the root stack across a trap (a GC may move them); each
        // retry re-reads them from there.
        let base = h.process().roots.len();
        h.process().roots.extend(args.list_iter());
        let r = loop {
            let argv: Vec<Eterm> = h.process().roots[base..].to_vec();
            match bif::call(h.process(), idx, &argv) {
                Err(e) if e.is_trap() => h.yield_now(),
                Ok(t) => break Some(t),
                Err(_) => break None,
            }
        };
        h.process().roots.truncate(base);
        return r;
    }
    let code = crate::exports::lookup_export(m, f, n as u32)?;
    let p = h.process();
    for (i, x) in args.list_iter().enumerate() {
        p.set_x(i, x);
    }
    // Exactly the n arguments are live on entry (x[16..n] included); the server's own
    // live terms are on the root stack.
    p.live_x = n;
    p.ctx.saved_pc = 0;
    let r = unsafe { crate::asm_ctx::beamrt_call_xentry(p.ctx_ptr(), code) };
    let p = h.process();
    p.ctx.saved_pc = 0;
    // Nothing in the x registers is live any more: don't let a later GC scan (and keep
    // alive) whatever the callee left there.
    p.ctx.x_regs = [Eterm::NIL.0; abi::CTX_X_REG_COUNT];
    p.live_x = 0;
    if r == abi::TERM_THE_NON_VALUE {
        p.ctx.exc_class = abi::EXC_NONE;
        p.ctx.exc_reason = Eterm::NIL.0;
        p.ctx.exc_trace = Eterm::NIL.0;
        p.raw_trace.clear();
        return None;
    }
    Some(Eterm(r))
}

// ---- input ----

fn stdin_msg(io: &mut Io, what: Eterm) {
    if what == crate::atom!("eof") {
        io.eof = true;
    } else if what.is_tuple()
        && what.tuple_elems().len() == 2
        && what.tuple_elems()[0] == crate::atom!("data")
    {
        if let Some(b) = crate::binary::as_bytes(what.tuple_elems()[1]) {
            io.inbuf.drain(..io.inpos);
            io.inpos = 0;
            io.inbuf.extend_from_slice(b);
        }
    }
}

/// Waits for more input (opens the stdin port on first use). False at end of input.
fn fill(h: &mut Proc, io: &mut Io) -> bool {
    if io.eof {
        return false;
    }
    let port = match io.stdin {
        Some(p) => p,
        None => {
            let name = h.tuple(&[crate::atom!("fd"), Eterm::small(0), Eterm::small(1)]);
            let opts = h.list(&[
                crate::atom!("in"),
                crate::atom!("binary"),
                crate::atom!("eof"),
                crate::atom!("stream"),
            ]);
            match crate::port::open_port(h.process(), name, opts) {
                Ok(p) => {
                    io.stdin = Some(p);
                    p
                }
                Err(_) => {
                    io.eof = true;
                    return false;
                }
            }
        }
    };
    let m = h.receive(
        |m| m.is_tuple() && m.tuple_elems().len() == 2 && m.tuple_elems()[0] == port,
        None,
    );
    if let Some(m) = m {
        stdin_msg(io, m.tuple_elems()[1]);
    }
    true
}

/// Input text as returned to the caller: binary, or a list (code points with `unicode`).
fn data(h: &mut Proc, io: &Io, b: &[u8], unicode: bool) -> Eterm {
    if io.binary {
        return h.binary(b);
    }
    let p = h.process();
    if unicode {
        if let Ok(s) = std::str::from_utf8(b) {
            return heap::make_charlist(p, s);
        }
    }
    heap::make_bytelist(p, b)
}

fn get_line(h: &mut Proc, io: &mut Io, unicode: bool) -> Eterm {
    loop {
        let start = io.inpos;
        if let Some(i) = io.inbuf[start..].iter().position(|&c| c == b'\n') {
            io.inpos = start + i + 1;
            return data(h, io, &io.inbuf[start..=start + i], unicode);
        }
        if !fill(h, io) {
            if io.inpos == io.inbuf.len() {
                return crate::atom!("eof");
            }
            io.inpos = io.inbuf.len();
            return data(h, io, &io.inbuf[start..], unicode);
        }
    }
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

fn get_chars(h: &mut Proc, io: &mut Io, unicode: bool, n: Eterm) -> Eterm {
    let Some(n) = n.as_small().filter(|n| *n >= 0).map(|n| n as usize) else {
        return error(h, "get_chars");
    };
    loop {
        let start = io.inpos;
        if let Some(k) = take_chars(&io.inbuf[start..], n, unicode) {
            io.inpos = start + k;
            return data(h, io, &io.inbuf[start..start + k], unicode);
        }
        if !fill(h, io) {
            if io.inpos == io.inbuf.len() {
                return crate::atom!("eof");
            }
            io.inpos = io.inbuf.len();
            return data(h, io, &io.inbuf[start..], unicode);
        }
    }
}

fn setopts(h: &mut Proc, io: &mut Io, opts: Eterm) -> Eterm {
    if opts.proper_list_len().is_none() {
        return error(h, "enotsup");
    }
    for o in opts.list_iter() {
        if o == crate::atom!("binary") {
            io.binary = true;
        } else if o == crate::atom!("list") {
            io.binary = false;
        } else if o.is_tuple() && o.tuple_elems().len() == 2 {
            let (k, v) = (o.tuple_elems()[0], o.tuple_elems()[1]);
            if k == crate::atom!("binary") {
                io.binary = v == Eterm::TRUE;
            } else if k == crate::atom!("encoding") {
                io.unicode = v == crate::atom!("unicode") || v == crate::atom!("utf8");
            }
        }
    }
    crate::atom!("ok")
}

fn getopts(h: &mut Proc, io: &Io) -> Eterm {
    let b = h.tuple(&[crate::atom!("binary"), Eterm::from_bool(io.binary)]);
    let enc = if io.unicode {
        crate::atom!("unicode")
    } else {
        crate::atom!("latin1")
    };
    let e = h.tuple(&[crate::atom!("encoding"), enc]);
    h.list(&[b, e])
}

#[cfg(test)]
mod tests {
    use super::take_chars;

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
