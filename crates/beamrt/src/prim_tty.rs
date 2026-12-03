//! Built-in Unix NIFs for OTP 29's `prim_tty` module so `standard_error` and
//! `prim_tty` boot cleanly without an external `prim_tty.so`.

use crate::nif::builtin::{self, integer, ok};
use crate::nif::env::ErlNifEnv;
use crate::nif::ffi::{ErlNifEntry, ERL_NIF_DIRTY_JOB_IO_BOUND as IO};
use crate::nif::heap::{self, Term};
use std::io;

struct Tty {
    ofd: i32,
}

pub(crate) fn entry() -> &'static ErlNifEntry {
    builtin::entry!(c"prim_tty", Some(builtin::load_resource::<Tty>);
        c"isatty"/1 => isatty, 0;
        c"tty_create"/1 => tty_create, 0;
        c"tty_init"/2 => tty_init, 0;
        c"setlocale"/1 => setlocale, 0;
        c"tty_select"/2 => tty_select, 0;
        c"tty_encoding"/1 => tty_encoding, 0;
        c"tty_is_open"/2 => tty_is_open, 0;
        c"write_nif"/2 => write_nif, IO;
        c"read_nif"/3 => read_nif, IO;
        c"tty_window_size"/1 => tty_window_size, 0;
        c"isprint"/1 => isprint, 0;
        c"wcwidth"/1 => wcwidth, 0;
        c"sizeof_wchar"/0 => sizeof_wchar, 0;
        c"wcswidth"/1 => wcswidth, 0;
        c"setupterm_nif"/0 => setupterm_nif, 0;
        c"tigetnum_nif"/1 => tigetnum_nif, 0;
        c"tigetflag_nif"/1 => tigetflag_nif, 0;
        c"tinfo_nif"/0 => tinfo_nif, 0;
        c"tigetstr_nif"/1 => tigetstr_nif, 0;
        c"tputs_nif"/2 => tputs_nif, 0;
    )
}

type Result = builtin::Result;

fn error(env: &mut ErlNifEnv, reason: &str) -> Term {
    env.heap
        .tuple(&[heap::mk_atom("error"), heap::mk_atom(reason)])
}

fn enotsup(env: &mut ErlNifEnv) -> Result {
    Ok(error(env, "enotsup"))
}

fn parse_fd(term: Term) -> builtin::Result<i32> {
    match heap::atom_text(term) {
        Some("stdin") => Ok(libc::STDIN_FILENO),
        Some("stdout") => Ok(libc::STDOUT_FILENO),
        Some("stderr") => Ok(libc::STDERR_FILENO),
        _ => integer::<i32>(term).map_err(|_| "badarg"),
    }
}

fn isatty(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let Ok(fd) = parse_fd(args[0]) else {
        return enotsup(env);
    };
    let is_tty = unsafe { libc::isatty(fd) } == 1;
    Ok(heap::mk_atom(if is_tty { "true" } else { "false" }))
}

fn tty_create(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let ofd = parse_fd(args[0])?;
    let handle = unsafe { builtin::make_resource(env, Tty { ofd }) }?;
    Ok(ok(env, handle))
}

fn tty_init(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    Ok(heap::mk_atom("ok"))
}

fn setlocale(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    Ok(heap::mk_atom("primitive"))
}

fn tty_select(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    Ok(heap::mk_atom("ok"))
}

fn tty_encoding(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    Ok(heap::mk_atom("utf8"))
}

fn tty_is_open(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    let fd = match heap::atom_text(args[1]) {
        Some("read") => libc::STDIN_FILENO,
        Some("write") => tty.ofd,
        _ => return Err("badarg"),
    };
    let open = unsafe { libc::fcntl(fd, libc::F_GETFD) } != -1;
    Ok(heap::mk_atom(if open { "true" } else { "false" }))
}

fn write_all_fd(fd: i32, mut data: &[u8]) -> io::Result<()> {
    while !data.is_empty() {
        let written = unsafe { libc::write(fd, data.as_ptr().cast(), data.len()) };
        if written < 0 {
            let err = io::Error::last_os_error();
            if err.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            if err.kind() == io::ErrorKind::WouldBlock {
                // `write_nif` runs on a dirty-IO thread; wait for writability if
                // stdout/stderr is `O_NONBLOCK` instead of crashing `standard_error`.
                let mut pfd = libc::pollfd {
                    fd,
                    events: libc::POLLOUT,
                    revents: 0,
                };
                let rc = unsafe { libc::poll(&mut pfd, 1, -1) };
                if rc < 0 {
                    let poll_err = io::Error::last_os_error();
                    if poll_err.kind() == io::ErrorKind::Interrupted {
                        continue;
                    }
                    return Err(poll_err);
                }
                continue;
            }
            return Err(err);
        }
        if written == 0 {
            return Err(io::Error::from_raw_os_error(libc::EIO));
        }
        data = &data[written as usize..];
    }
    Ok(())
}

fn write_nif(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    let data = heap::iodata_bytes(args[1]).ok_or("badarg")?;
    match write_all_fd(tty.ofd, &data) {
        Ok(()) => Ok(heap::mk_atom("ok")),
        Err(e) => Ok(error(env, crate::os_error::atom_name(&e))),
    }
}

fn read_nif(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    Ok(error(env, "closed"))
}

fn tty_window_size(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let tty = unsafe { builtin::get_resource::<Tty>(env, &args[0]) }?;
    let mut ws: libc::winsize = unsafe { core::mem::zeroed() };
    let rc = unsafe { libc::ioctl(tty.ofd, libc::TIOCGWINSZ as _, &mut ws) };
    if rc == 0 && ws.ws_col > 0 && ws.ws_row > 0 {
        let cols = env.heap.int(i64::from(ws.ws_col));
        let rows = env.heap.int(i64::from(ws.ws_row));
        let dims = env.heap.tuple(&[cols, rows]);
        Ok(ok(env, dims))
    } else {
        enotsup(env)
    }
}

fn isprint(_env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let code = integer::<u32>(args[0])?;
    let printable = char::from_u32(code).is_some_and(|c| !c.is_control());
    Ok(heap::mk_atom(if printable { "true" } else { "false" }))
}

fn wcwidth(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    enotsup(env)
}

fn sizeof_wchar(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    Ok(env.heap.int(size_of::<libc::wchar_t>() as i64))
}

fn wcswidth(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    enotsup(env)
}

fn setupterm_nif(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    enotsup(env)
}

fn tigetnum_nif(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    enotsup(env)
}

fn tigetflag_nif(_env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    Ok(heap::mk_atom("false"))
}

fn tinfo_nif(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    enotsup(env)
}

fn tigetstr_nif(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    enotsup(env)
}

fn tputs_nif(env: &mut ErlNifEnv, _args: &[Term]) -> Result {
    enotsup(env)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Read;
    use std::os::fd::AsRawFd;

    #[test]
    fn prim_tty_entry_registers_expected_nifs_and_writes_to_pipe() {
        let entry = entry();
        assert_eq!(entry.num_of_funcs, 20);

        let (mut reader, writer) = std::io::pipe().expect("pipe");
        write_all_fd(writer.as_raw_fd(), b"hello stderr\n").expect("write_all_fd");
        drop(writer);
        let mut received = Vec::new();
        reader.read_to_end(&mut received).expect("read");
        assert_eq!(received, b"hello stderr\n");
    }

    #[test]
    fn write_all_fd_handles_nonblocking_pipe_backpressure() {
        let (mut reader, writer) = std::io::pipe().expect("pipe");
        let wfd = writer.as_raw_fd();
        let flags = unsafe { libc::fcntl(wfd, libc::F_GETFL) };
        assert!(flags >= 0);
        assert_eq!(
            unsafe { libc::fcntl(wfd, libc::F_SETFL, flags | libc::O_NONBLOCK) },
            0
        );
        let payload = vec![b'x'; 512 * 1024];
        let expected = payload.clone();
        let t = std::thread::spawn(move || {
            write_all_fd(wfd, &payload).expect("nonblocking write_all_fd");
            drop(writer);
        });
        let mut got = Vec::new();
        reader.read_to_end(&mut got).expect("read");
        t.join().expect("writer thread");
        assert_eq!(got, expected);
    }

    #[test]
    fn parse_fd_accepts_stdio_atoms_and_integers() {
        assert_eq!(parse_fd(heap::mk_atom("stdin")), Ok(libc::STDIN_FILENO));
        assert_eq!(parse_fd(heap::mk_atom("stdout")), Ok(libc::STDOUT_FILENO));
        assert_eq!(parse_fd(heap::mk_atom("stderr")), Ok(libc::STDERR_FILENO));
        assert_eq!(parse_fd(heap::mk_atom("bogus")), Err("badarg"));
    }
}
