//! Runtime implementation of the OTP 29 prim_file NIFs. The Erlang wrappers own
//! filename conversion, file-descriptor ownership checks and read-ahead logic.
//!
//! Paths under the bundle root (`/__beamrt__`) name the executable's own read-only file
//! tree when it has one (`code_reg::embedded_path`): they are answered from `.rodata`
//! without touching the host's file system, reads share the bytes instead of copying
//! them, and every change is refused with `erofs`.
//!
//! The Wasm reactor has no host file system: its file system is that tree alone. Its
//! current directory is the bundle root, a relative path is under it, and any other path
//! does not exist (`enoent`), as in OTP on a file system that holds only the tree.

use crate::bif::{BifResult, Exc};
use crate::code_reg::{self, Embedded};
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
use beamc_core::abi_names::tables::BUNDLE_ROOT;
use crate::nif::builtin::{self, integer, ok};
use crate::nif::env::ErlNifEnv;
use crate::nif::ffi::{ErlNifEntry, ERL_NIF_DIRTY_JOB_IO_BOUND as IO};
use crate::nif::heap::{self, Term};
#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
use crate::nif::{self, DirtyKind};
use crate::process::Process;
use crate::term::Eterm;
#[cfg(target_arch = "wasm32")]
use crate::sys::errno;
#[cfg(not(target_arch = "wasm32"))]
use libc as errno;
use std::ffi::CStr;
#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
use std::ffi::OsStr;
use std::fs::{self, File, Metadata, OpenOptions};
#[cfg(not(target_arch = "wasm32"))]
use std::fs::Permissions;
use std::io::{self, Read, Seek, SeekFrom, Write};
#[cfg(not(target_arch = "wasm32"))]
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd};
#[cfg(target_os = "wasi")]
use std::os::wasi::ffi::OsStrExt;
#[cfg(not(target_arch = "wasm32"))]
use std::os::unix::ffi::OsStrExt;
#[cfg(not(target_arch = "wasm32"))]
use std::os::unix::fs::{FileExt, FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::Path;
use std::sync::Mutex;

/// An open file: the host's, or one of the executable's own with a read position.
enum Open {
    Host(File),
    Embedded { bytes: &'static [u8], position: u64 },
}

struct Handle {
    file: Mutex<Option<Open>>,
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    owner: Eterm,
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
impl Drop for Handle {
    fn drop(&mut self) {
        if let Some(Open::Host(file)) = self.file.get_mut().unwrap_or_else(|e| e.into_inner()).take()
        {
            // Releasing a file can block, including when GC drops the last term.
            nif::submit_dirty(DirtyKind::Io, move || drop(file));
        }
    }
}

pub(crate) fn entry() -> &'static ErlNifEntry {
    builtin::entry!(c"prim_file", Some(builtin::load_resource::<Handle>);
        c"open_nif"/2 => open, IO;
        c"close_nif"/1 => close, IO;
        c"read_nif"/2 => read, IO;
        c"write_nif"/2 => write, IO;
        c"pread_nif"/3 => pread, IO;
        c"pwrite_nif"/3 => pwrite, IO;
        c"seek_nif"/3 => seek, IO;
        c"sync_nif"/2 => sync, IO;
        c"truncate_nif"/1 => truncate, IO;
        c"allocate_nif"/3 => allocate, IO;
        c"advise_nif"/4 => advise, IO;
        c"read_handle_info_nif"/1 => handle_info, IO;
        c"read_info_nif"/2 => read_info, IO;
        c"make_hard_link_nif"/2 => hard_link, IO;
        c"make_soft_link_nif"/2 => soft_link, IO;
        c"rename_nif"/2 => rename, IO;
        c"set_permissions_nif"/2 => set_permissions, IO;
        c"set_owner_nif"/3 => set_owner, IO;
        c"set_time_nif"/4 => set_time, IO;
        c"list_dir_nif"/1 => list_dir, IO;
        c"read_link_nif"/1 => read_link, IO;
        c"make_dir_nif"/1 => make_dir, IO;
        c"del_file_nif"/1 => del_file, IO;
        c"del_dir_nif"/1 => del_dir, IO;
        c"get_device_cwd_nif"/1 => device_cwd, 0;
        c"get_cwd_nif"/0 => get_cwd, IO;
        c"set_cwd_nif"/1 => set_cwd, IO;
        c"read_file_nif"/1 => read_file, IO;
        c"ipread_s32bu_p32bu_nif"/3 => ipread, IO;
        c"get_handle_nif"/1 => get_handle, IO;
        c"delayed_close_nif"/1 => close, IO;
        c"altname_nif"/1 => altname, 0;
        c"file_desc_to_ref_nif"/1 => from_fd, IO;
    )
}

type Result = builtin::Result;

fn error(env: &mut ErlNifEnv, reason: &str) -> Term {
    env.heap
        .tuple(&[heap::mk_atom("error"), heap::mk_atom(reason)])
}

fn errno(env: &mut ErlNifEnv, e: io::Error) -> Term {
    error(env, crate::os_error::atom_name(&e))
}

fn raw_error(code: i32) -> io::Error {
    io::Error::from_raw_os_error(code)
}

#[cfg(not(target_arch = "wasm32"))]
fn os_result(result: i32) -> io::Result<()> {
    if result == -1 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

fn path(term: &Term) -> io::Result<&CStr> {
    heap::binary_bytes(*term)
        .and_then(|bytes| CStr::from_bytes_with_nul(bytes).ok())
        .ok_or_else(|| raw_error(errno::EINVAL))
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
#[allow(clippy::unnecessary_wraps)] // Supports the same call sites as the reactor.
fn os_path(path: &CStr) -> io::Result<&Path> {
    Ok(Path::new(OsStr::from_bytes(path.to_bytes())))
}

/// The reactor's file system is the executable's tree: a path outside it names nothing.
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
fn os_path(_: &CStr) -> io::Result<&Path> {
    Err(raw_error(errno::ENOENT))
}

fn reply<T>(
    env: &mut ErlNifEnv,
    result: io::Result<T>,
    encode: impl FnOnce(&mut ErlNifEnv, T) -> Term,
) -> Result {
    Ok(match result {
        Ok(value) => encode(env, value),
        Err(e) => errno(env, e),
    })
}

fn status(env: &mut ErlNifEnv, result: io::Result<()>) -> Result {
    reply(env, result, |_, ()| heap::mk_atom("ok"))
}

fn binary_reply(env: &mut ErlNifEnv, bytes: &[u8]) -> Term {
    let binary = env.heap.binary(bytes);
    ok(env, binary)
}

/// The place of `path` in the executable's own file tree, if it lies there. `..` is
/// resolved by name, as the tree has no links: `/__beamrt__/a/../b` is the tree's `b`.
/// On the host a `..` after a symbolic link leads elsewhere, so a path that only passes
/// through the root's name (`/x/../__beamrt__/b`) is the tree's too, whatever `/x` is,
/// and one that leaves the root is handed to the host as written.
fn embedded(path: &CStr) -> Option<String> {
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    if !path.to_bytes().starts_with(b"/") {
        // The reactor's current directory is the bundle root (`get_cwd`).
        let mut absolute = BUNDLE_ROOT.as_bytes().to_vec();
        absolute.push(b'/');
        absolute.extend_from_slice(path.to_bytes());
        return code_reg::embedded_path(&absolute);
    }
    code_reg::embedded_path(path.to_bytes())
}

fn embedded_node(relative: &str) -> io::Result<Embedded> {
    code_reg::embedded_lookup(relative).ok_or_else(|| raw_error(errno::ENOENT))
}

/// Fails with `erofs` when `path` lies in the executable's file tree, which never changes.
fn writable(path: &CStr) -> io::Result<&CStr> {
    match embedded(path) {
        Some(_) => Err(raw_error(errno::EROFS)),
        None => Ok(path),
    }
}

/// A binary over the executable's own bytes: shared, not copied, unless it is small
/// enough to live on the heap.
fn static_binary(env: &mut ErlNifEnv, bytes: &'static [u8]) -> Term {
    if bytes.len() <= heap::HEAP_BIN_LIMIT {
        return env.heap.binary(bytes);
    }
    let blob = crate::binary::RcBinary::from_static(bytes);
    env.heap.refc_binary_owned(blob, 0, bytes.len())
}

/// The part of an embedded file a read of at most `limit` bytes at `offset` gives.
fn embedded_range(bytes: &'static [u8], offset: u64, limit: u64) -> &'static [u8] {
    let start = usize::try_from(offset).map_or(bytes.len(), |start| start.min(bytes.len()));
    let len = usize::try_from(limit).unwrap_or(usize::MAX);
    &bytes[start..start.saturating_add(len).min(bytes.len())]
}

/// What a read gives: bytes copied from the host's file, or a part of an embedded one.
enum Bytes {
    Copied(Vec<u8>),
    Shared(&'static [u8]),
}

impl Bytes {
    fn as_slice(&self) -> &[u8] {
        match self {
            Bytes::Copied(bytes) => bytes,
            Bytes::Shared(bytes) => bytes,
        }
    }

    fn into_term(self, env: &mut ErlNifEnv) -> Term {
        match self {
            Bytes::Copied(bytes) => env.heap.binary(&bytes),
            Bytes::Shared(bytes) => static_binary(env, bytes),
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn new_handle(env: &mut ErlNifEnv, file: io::Result<File>) -> Result {
    new_open(env, file.map(Open::Host))
}

fn new_open(env: &mut ErlNifEnv, file: io::Result<Open>) -> Result {
    match file {
        Ok(file) => {
            // This library's load callback registers Handle as its resource.
            let handle = Handle {
                file: Mutex::new(Some(file)),
                #[cfg(any(target_os = "linux", target_os = "macos"))]
                owner: Eterm(env.self_pid),
            };
            let handle = unsafe { builtin::make_resource(env, handle) }?;
            Ok(ok(env, handle))
        }
        Err(e) => Ok(errno(env, e)),
    }
}

fn with_open<T>(
    env: &ErlNifEnv,
    arg: &Term,
    f: impl FnOnce(&mut Open) -> io::Result<T>,
) -> builtin::Result<io::Result<T>> {
    let handle = unsafe { builtin::get_resource::<Handle>(env, arg) }?;
    let mut file = handle.file.lock().unwrap_or_else(|e| e.into_inner());
    Ok(match file.as_mut() {
        Some(file) => f(file),
        None => Err(raw_error(errno::EINVAL)),
    })
}

/// For an operation that changes a file: an embedded file is only ever open for reading,
/// so it fails as a write to a read-only descriptor does (`ebadf`).
fn with_handle<T>(
    env: &ErlNifEnv,
    arg: &Term,
    f: impl FnOnce(&mut File) -> io::Result<T>,
) -> builtin::Result<io::Result<T>> {
    with_open(env, arg, |open| match open {
        Open::Host(file) => f(file),
        Open::Embedded { .. } => Err(raw_error(errno::EBADF)),
    })
}

/// Opens a file of the executable's tree: for reading only.
fn open_embedded(relative: &str, modes: &[Term]) -> io::Result<Open> {
    let has = |name| {
        modes
            .iter()
            .any(|&mode| heap::atom_text(mode) == Some(name))
    };
    if has("write") || has("append") || has("exclusive") {
        return Err(raw_error(errno::EROFS));
    }
    match embedded_node(relative)? {
        Embedded::File(_) if has("directory") => Err(raw_error(errno::ENOTDIR)),
        Embedded::File(bytes) => Ok(Open::Embedded { bytes, position: 0 }),
        // There is no descriptor to give for a directory.
        Embedded::Directory if has("directory") => Err(raw_error(errno::ENOTSUP)),
        Embedded::Directory => Err(raw_error(errno::EISDIR)),
    }
}

fn open_path(path: &Path, modes: &[Term]) -> io::Result<File> {
    let has = |name| {
        modes
            .iter()
            .any(|&mode| heap::atom_text(mode) == Some(name))
    };
    let exclusive = has("exclusive");
    let append = has("append");
    let write = has("write") || append || exclusive;
    let read = has("read") || !write;
    let directory = has("directory");
    let mut options = OpenOptions::new();
    options
        .read(read)
        .write(write)
        .append(append)
        .create(write)
        .create_new(exclusive)
        .truncate(write && !read && !append);
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut flags = 0;
        if has("sync") {
            flags |= libc::O_SYNC;
        }
        if directory {
            flags |= libc::O_DIRECTORY;
        }
        options.custom_flags(flags);
    }
    #[cfg(target_arch = "wasm32")]
    {
        if has("sync") {
            return Err(raw_error(errno::ENOTSUP));
        }
        // Reject mutating directory opens before OpenOptions can create a file.
        if directory && write {
            return Err(raw_error(errno::EINVAL));
        }
    }
    let file = options.open(path)?;
    #[cfg(target_arch = "wasm32")]
    if directory && !file.metadata()?.is_dir() {
        return Err(raw_error(errno::ENOTDIR));
    }
    if !directory && !has("skip_type_check") && file.metadata()?.is_dir() {
        return Err(raw_error(errno::EISDIR));
    }
    Ok(file)
}

fn open(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let modes = heap::list_to_vec(args[1]).ok_or("badarg")?;
    let file = path(&args[0]).and_then(|p| match embedded(p) {
        Some(relative) => open_embedded(&relative, &modes),
        None => open_path(os_path(p)?, &modes).map(Open::Host),
    });
    new_open(env, file)
}

#[cfg(not(target_arch = "wasm32"))]
fn from_fd(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let fd: i32 = integer(args[0])?;
    // Duplicate the borrowed OS descriptor so the new resource owns its lifetime.
    let dup = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 0) };
    let file = os_result(dup).map(|()| unsafe { File::from_raw_fd(dup) });
    new_handle(env, file)
}

#[cfg(target_arch = "wasm32")]
fn from_fd(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _: i32 = integer(args[0])?;
    Ok(error(env, "enotsup"))
}

fn close(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let file = unsafe { builtin::get_resource::<Handle>(env, &args[0]) }?
        .file
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take();
    let result = file.ok_or_else(|| raw_error(errno::EINVAL));
    #[cfg(not(target_arch = "wasm32"))]
    let result = result.and_then(|file| match file {
        // On Linux and Darwin a failed close must not be retried.
        Open::Host(file) => os_result(unsafe { libc::close(file.into_raw_fd()) }),
        Open::Embedded { .. } => Ok(()),
    });
    #[cfg(target_arch = "wasm32")]
    let result = result.map(|_| ());
    status(env, result)
}

#[cfg(target_os = "openbsd")]
fn get_handle(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    // An embedded file has no descriptor: `file:sendfile/2,5` falls back to reading it.
    let result = with_open(env, &args[0], |open| match open {
        Open::Host(f) => Ok(f.as_raw_fd()),
        Open::Embedded { .. } => Err(raw_error(errno::ENOTSUP)),
    })?;
    reply(env, result, |env, fd| env.heap.binary(&fd.to_ne_bytes()))
}

#[cfg(target_arch = "wasm32")]
fn get_handle(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let result = with_open(env, &args[0], |_| Err(raw_error(errno::ENOTSUP)))?;
    status(env, result)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn get_handle(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    use crate::nif::resource;

    let handle = unsafe { builtin::get_resource::<Handle>(env, &args[0]) }?;
    if handle.owner != Eterm(env.self_pid)
        || handle.file.lock().unwrap_or_else(|e| e.into_inner()).is_none()
    {
        return Err("badarg");
    }
    let heap::View::Resource(header) = heap::view(args[0]) else {
        return Err("badarg");
    };
    // SAFETY: get_resource verified the live file term on this NIF's heap.
    let id = unsafe { resource::serial_id(header) };
    Ok(env.heap.binary(&id.to_be_bytes()))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn duplicate_sendfile_source(id: u64, caller: Eterm) -> io::Result<File> {
    use crate::nif::resource;

    let module = nif::loaded_module("prim_file").ok_or_else(|| raw_error(errno::EINVAL))?;
    let header = resource::acquire_ref(id).ok_or_else(|| raw_error(errno::EBADF))?;
    // SAFETY: acquire_ref pins the resource. The built-in module's resource
    // type is exclusively used for Handle objects. The file lock serializes
    // duplication and close so a reused descriptor cannot be duplicated.
    let result = unsafe {
        if (*header).rtype.cast::<core::ffi::c_void>() != module.priv_data() {
            Err(raw_error(errno::EBADF))
        } else {
            let handle = &*resource::obj_of(header).cast::<Handle>();
            if !caller.is_local_pid() || handle.owner != caller {
                Err(raw_error(errno::EPERM))
            } else {
                let file = handle.file.lock().unwrap_or_else(|e| e.into_inner());
                match file.as_ref() {
                    Some(Open::Host(file)) => file.try_clone(),
                    // No descriptor to send from: `file:sendfile/2,5` falls back to
                    // reading the file and sending what it read.
                    Some(Open::Embedded { .. }) => Err(raw_error(errno::ENOTSUP)),
                    None => Err(raw_error(errno::EBADF)),
                }
            }
        }
    };
    // SAFETY: release the reference taken by acquire_ref.
    unsafe { resource::release(header) };
    result
}

// File offsets and sizes that fail integer/range conversion have an errno
// result when the term is numeric. Other kinds of terms raise badarg.
fn nonnegative(term: Term) -> builtin::Result<io::Result<i64>> {
    if !heap::is_number(term) {
        return Err("badarg");
    }
    Ok(integer::<i64>(term)
        .ok()
        .filter(|n| *n >= 0)
        .ok_or_else(|| raw_error(errno::EINVAL)))
}

fn read_up_to(
    mut read: impl FnMut(&mut [u8]) -> io::Result<usize>,
    limit: u64,
) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut chunk = [0; 16 * 1024];
    while (bytes.len() as u64) < limit {
        let len = (limit - bytes.len() as u64).min(chunk.len() as u64) as usize;
        match read(&mut chunk[..len]) {
            Ok(0) => break,
            Ok(n) => {
                bytes.try_reserve(n).map_err(|_| raw_error(errno::ENOMEM))?;
                bytes.extend_from_slice(&chunk[..n]);
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(bytes)
}

#[cfg(not(target_arch = "wasm32"))]
fn read_at(file: &mut File, mut offset: u64, limit: u64) -> io::Result<Vec<u8>> {
    read_up_to(
        |out| {
            let n = file.read_at(out, offset)?;
            offset += n as u64;
            Ok(n)
        },
        limit,
    )
}

#[cfg(target_arch = "wasm32")]
fn at<T>(file: &mut File, offset: u64, f: impl FnOnce(&mut File) -> io::Result<T>) -> io::Result<T> {
    let position = file.stream_position()?;
    file.seek(SeekFrom::Start(offset))?;
    let result = f(file);
    let restored = file.seek(SeekFrom::Start(position));
    result.and_then(|value| restored.map(|_| value))
}

#[cfg(target_arch = "wasm32")]
fn read_at(file: &mut File, offset: u64, limit: u64) -> io::Result<Vec<u8>> {
    at(file, offset, |f| read_up_to(|out| f.read(out), limit))
}

fn read_result(env: &mut ErlNifEnv, bytes: Bytes) -> Term {
    if bytes.as_slice().is_empty() {
        heap::mk_atom("eof")
    } else {
        let binary = bytes.into_term(env);
        ok(env, binary)
    }
}

/// Reads at most `limit` bytes at `offset` without moving the read position.
fn read_open_at(open: &mut Open, offset: u64, limit: u64) -> io::Result<Bytes> {
    match open {
        Open::Host(file) => read_at(file, offset, limit).map(Bytes::Copied),
        Open::Embedded { bytes, .. } => Ok(Bytes::Shared(embedded_range(bytes, offset, limit))),
    }
}

fn read(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let limit = nonnegative(args[1])?;
    let result = with_open(env, &args[0], |open| match open {
        Open::Host(f) => read_up_to(|out| f.read(out), limit? as u64).map(Bytes::Copied),
        Open::Embedded { bytes, position } => {
            let part = embedded_range(bytes, *position, limit? as u64);
            *position += part.len() as u64;
            Ok(Bytes::Shared(part))
        }
    })?;
    reply(env, result, read_result)
}

fn pread(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let offset = nonnegative(args[1])?;
    let limit = nonnegative(args[2])?;
    let result = with_open(env, &args[0], |open| {
        read_open_at(open, offset? as u64, limit? as u64)
    })?;
    reply(env, result, read_result)
}

fn write(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let data = heap::iodata_bytes(args[1]).ok_or("badarg")?;
    status(env, with_handle(env, &args[0], |f| f.write_all(&data))?)
}

fn pwrite(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let offset = nonnegative(args[1])?;
    let data = heap::iodata_bytes(args[2]).ok_or("badarg")?;
    status(
        env,
        with_handle(env, &args[0], |f| {
            #[cfg(not(target_arch = "wasm32"))]
            {
                f.write_all_at(&data, offset? as u64)
            }
            #[cfg(target_arch = "wasm32")]
            {
                at(f, offset? as u64, |f| f.write_all(&data))
            }
        })?,
    )
}

fn seek(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let offset = integer::<i64>(args[2])?;
    let position = match heap::atom_text(args[1]) {
        Some("bof") => u64::try_from(offset).map(SeekFrom::Start).ok(),
        Some("cur") => Some(SeekFrom::Current(offset)),
        Some("eof") => Some(SeekFrom::End(offset)),
        _ => return Err("badarg"),
    };
    let result = with_open(env, &args[0], |open| {
        let seek = position.ok_or_else(|| raw_error(errno::EINVAL))?;
        match open {
            Open::Host(f) => f.seek(seek),
            Open::Embedded { bytes, position } => {
                let target = match seek {
                    SeekFrom::Start(offset) => Some(offset),
                    SeekFrom::Current(offset) => position.checked_add_signed(offset),
                    SeekFrom::End(offset) => (bytes.len() as u64).checked_add_signed(offset),
                };
                *position = target.ok_or_else(|| raw_error(errno::EINVAL))?;
                Ok(*position)
            }
        }
    })?;
    reply(env, result, |env, position| {
        let position = env.heap.uint(position);
        ok(env, position)
    })
}

fn sync(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let data_only = integer::<i32>(args[1])? != 0;
    // Nothing of an embedded file is waiting to be written.
    let result = with_open(env, &args[0], |open| match open {
        Open::Host(f) => sync_file(f, data_only),
        Open::Embedded { .. } => Ok(()),
    })?;
    status(env, result)
}

#[cfg(target_os = "macos")]
fn sync_file(file: &File, _: bool) -> io::Result<()> {
    os_result(unsafe { libc::fcntl(file.as_raw_fd(), libc::F_BARRIERFSYNC) })
}

#[cfg(not(target_os = "macos"))]
fn sync_file(file: &File, data_only: bool) -> io::Result<()> {
    if data_only {
        file.sync_data()
    } else {
        file.sync_all()
    }
}

fn truncate(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    status(
        env,
        with_handle(env, &args[0], |f| {
            let position = f.stream_position()?;
            f.set_len(position)
        })?,
    )
}

fn allocate(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let offset = nonnegative(args[1])?;
    let length = nonnegative(args[2])?;
    status(
        env,
        with_handle(env, &args[0], |f| allocate_file(f, offset?, length?))?,
    )
}

#[cfg(target_os = "linux")]
fn allocate_file(file: &File, offset: i64, length: i64) -> io::Result<()> {
    loop {
        let code = unsafe { libc::posix_fallocate(file.as_raw_fd(), offset, length) };
        match code {
            0 => return Ok(()),
            errno::EINTR => continue,
            code => return Err(raw_error(code)),
        }
    }
}

#[cfg(target_os = "macos")]
fn allocate_file(file: &File, offset: i64, length: i64) -> io::Result<()> {
    let end = offset
        .checked_add(length)
        .ok_or_else(|| raw_error(errno::EINVAL))? as u64;
    let size = file.metadata()?.len();
    if end <= size {
        return Ok(());
    }
    let fd = file.as_raw_fd();
    let mut storage = libc::fstore_t {
        fst_flags: libc::F_ALLOCATECONTIG,
        fst_posmode: libc::F_PEOFPOSMODE,
        fst_offset: 0,
        fst_length: (end - size) as i64,
        fst_bytesalloc: 0,
    };
    if unsafe { libc::fcntl(fd, libc::F_PREALLOCATE, &mut storage) } == -1 {
        storage.fst_flags = libc::F_ALLOCATEALL;
        os_result(unsafe { libc::fcntl(fd, libc::F_PREALLOCATE, &mut storage) })?;
    }
    file.set_len(end)
}

#[cfg(any(target_os = "openbsd", target_arch = "wasm32"))]
fn allocate_file(_: &File, _: i64, _: i64) -> io::Result<()> {
    Err(raw_error(errno::ENOTSUP))
}

enum Advice {
    Normal,
    Random,
    Sequential,
    WillNeed,
    DontNeed,
    NoReuse,
}

fn advise(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let offset = nonnegative(args[1])?;
    let length = nonnegative(args[2])?;
    let advice = match heap::atom_text(args[3]) {
        Some("normal") => Ok(Advice::Normal),
        Some("random") => Ok(Advice::Random),
        Some("sequential") => Ok(Advice::Sequential),
        Some("will_need") => Ok(Advice::WillNeed),
        Some("dont_need") => Ok(Advice::DontNeed),
        Some("no_reuse") => Ok(Advice::NoReuse),
        _ => Err(raw_error(errno::EINVAL)),
    };
    let result = with_open(env, &args[0], |open| match open {
        Open::Host(f) => advise_file(f, offset?, length?, advice?),
        Open::Embedded { .. } => advice.map(|_| ()),
    })?;
    status(env, result)
}

#[cfg(target_os = "linux")]
fn advise_file(file: &File, offset: i64, len: i64, advice: Advice) -> io::Result<()> {
    let advice = match advice {
        Advice::Normal => libc::POSIX_FADV_NORMAL,
        Advice::Random => libc::POSIX_FADV_RANDOM,
        Advice::Sequential => libc::POSIX_FADV_SEQUENTIAL,
        Advice::WillNeed => libc::POSIX_FADV_WILLNEED,
        Advice::DontNeed => libc::POSIX_FADV_DONTNEED,
        Advice::NoReuse => libc::POSIX_FADV_NOREUSE,
    };
    let code = unsafe { libc::posix_fadvise(file.as_raw_fd(), offset, len, advice) };
    if code == 0 {
        Ok(())
    } else {
        Err(raw_error(code))
    }
}

#[cfg(any(target_os = "macos", target_os = "openbsd"))]
fn advise_file(_: &File, _: i64, _: i64, _: Advice) -> io::Result<()> {
    // Darwin and OpenBSD lack posix_fadvise; OTP treats the advice as a successful no-op.
    Ok(())
}

#[cfg(target_arch = "wasm32")]
fn advise_file(_: &File, _: i64, _: i64, _: Advice) -> io::Result<()> {
    Err(raw_error(errno::ENOTSUP))
}

fn ipread(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let offset = nonnegative(args[1])?;
    let max = nonnegative(args[2])?;
    let result = with_open(env, &args[0], |f| {
        let limit = i32::try_from(max?).map_err(|_| raw_error(errno::EINVAL))? as u32;
        let head = read_open_at(f, offset? as u64, 8)?;
        let [s0, s1, s2, s3, p0, p1, p2, p3] = head.as_slice() else {
            return Ok(None);
        };
        let size = u32::from_be_bytes([*s0, *s1, *s2, *s3]);
        let offset = u32::from_be_bytes([*p0, *p1, *p2, *p3]);
        if size > limit {
            return Ok(None);
        }
        Ok(Some((
            size,
            offset,
            read_open_at(f, offset.into(), size.into())?,
        )))
    })?;
    reply(env, result, |env, record| {
        let Some((size, offset, data)) = record else {
            return heap::mk_atom("eof");
        };
        let size = env.heap.uint(size.into());
        let offset = env.heap.uint(offset.into());
        let data = if data.as_slice().is_empty() {
            heap::mk_atom("eof")
        } else {
            data.into_term(env)
        };
        let record = env.heap.tuple(&[size, offset, data]);
        ok(env, record)
    })
}

fn read_file(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let result = path(&args[0]).and_then(|p| {
        if let Some(relative) = embedded(p) {
            return match embedded_node(&relative)? {
                Embedded::File(bytes) => Ok(Bytes::Shared(bytes)),
                Embedded::Directory => Err(raw_error(errno::EISDIR)),
            };
        }
        let mut file = open_path(os_path(p)?, &[])?;
        let size = file.metadata()?.len();
        read_up_to(
            |out| file.read(out),
            if size == 0 { u64::MAX } else { size },
        )
        .map(Bytes::Copied)
    });
    reply(env, result, |env, bytes| {
        let binary = bytes.into_term(env);
        ok(env, binary)
    })
}

fn read_info(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let follow = integer::<i32>(args[1])? != 0;
    let result = path(&args[0]).and_then(|p| {
        if let Some(relative) = embedded(p) {
            return embedded_node(&relative).map(|node| Info::embedded(node, &relative));
        }
        let metadata = if follow {
            fs::metadata(os_path(p)?)
        } else {
            fs::symlink_metadata(os_path(p)?)
        }?;
        #[cfg(not(target_arch = "wasm32"))]
        {
            let read = unsafe { libc::access(p.as_ptr(), libc::R_OK) } == 0;
            let write = unsafe { libc::access(p.as_ptr(), libc::W_OK) } == 0;
            Ok(Info::host(&metadata, read, write))
        }
        #[cfg(target_arch = "wasm32")]
        Ok(Info::host(&metadata, !metadata.permissions().readonly()))
    });
    reply(env, result, file_info)
}

fn handle_info(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let result = with_open(env, &args[0], |open| {
        let f = match open {
            Open::Host(f) => f,
            Open::Embedded { bytes, .. } => {
                return Ok(Info::embedded(Embedded::File(bytes), ""));
            }
        };
        let metadata = f.metadata()?;
        #[cfg(not(target_arch = "wasm32"))]
        {
            let shift = if metadata.uid() == unsafe { libc::geteuid() } {
                6
            } else if metadata.gid() == unsafe { libc::getegid() } {
                3
            } else {
                0
            };
            let mode = metadata.mode() >> shift;
            Ok(Info::host(&metadata, mode & 4 != 0, mode & 2 != 0))
        }
        #[cfg(target_arch = "wasm32")]
        Ok(Info::host(&metadata, !metadata.permissions().readonly()))
    })?;
    reply(env, result, file_info)
}

/// The fields of OTP's `#file_info{}` a file gives.
struct Info {
    size: u64,
    kind: &'static str,
    access: &'static str,
    /// Access, modification and change times, in seconds.
    times: [i64; 3],
    mode: u32,
    links: u32,
    device: u32,
    raw_device: u32,
    inode: u32,
    uid: u32,
    gid: u32,
}

impl Info {
    #[cfg(not(target_arch = "wasm32"))]
    fn host(metadata: &Metadata, read: bool, write: bool) -> Self {
        let kind = metadata.file_type();
        let kind = if kind.is_file() {
            "regular"
        } else if kind.is_dir() {
            "directory"
        } else if kind.is_symlink() {
            "symlink"
        } else if kind.is_char_device() || kind.is_block_device() {
            "device"
        } else {
            "other"
        };
        let access = match (read, write) {
            (true, true) => "read_write",
            (true, false) => "read",
            (false, true) => "write",
            (false, false) => "none",
        };
        // OTP's Unix file_info tuple uses 32-bit fields for device, inode and links.
        Info {
            size: metadata.len(),
            kind,
            access,
            times: [metadata.atime(), metadata.mtime(), metadata.ctime()],
            mode: metadata.mode(),
            links: metadata.nlink() as u32,
            device: metadata.dev() as u32,
            raw_device: metadata.rdev() as u32,
            inode: metadata.ino() as u32,
            uid: metadata.uid(),
            gid: metadata.gid(),
        }
    }

    // WASI preview1 file metadata has no POSIX permissions or ownership.
    // Use the standard library's read-only flag and synthetic mode bits.
    #[cfg(target_arch = "wasm32")]
    fn host(metadata: &Metadata, write: bool) -> Self {
        use std::time::UNIX_EPOCH;
        fn seconds(time: io::Result<std::time::SystemTime>) -> i64 {
            time.map_or(0, |time| {
                time.duration_since(UNIX_EPOCH)
                    .map_or_else(|e| -(e.duration().as_secs() as i64), |d| d.as_secs() as i64)
            })
        }
        let (kind, type_bits) = if metadata.is_file() {
            ("regular", 0o100000)
        } else if metadata.is_dir() {
            ("directory", 0o040000)
        } else if metadata.is_symlink() {
            ("symlink", 0o120000)
        } else {
            ("other", 0)
        };
        Info {
            size: metadata.len(),
            kind,
            access: if write { "read_write" } else { "read" },
            times: [
                seconds(metadata.accessed()),
                seconds(metadata.modified()),
                seconds(metadata.created()),
            ],
            mode: type_bits | if write { 0o666 } else { 0o444 },
            links: 1,
            device: 0,
            raw_device: 0,
            inode: 0,
            uid: 0,
            gid: 0,
        }
    }

    /// A file or directory of the executable's tree (`relative` is a directory's path
    /// there): readable by everyone, never changed (the same executable always reports
    /// the same times: the epoch). Each has an inode number of its own, so that two of
    /// them are not taken for one file by whoever compares device and inode.
    fn embedded(node: Embedded, relative: &str) -> Self {
        let inode = match node {
            Embedded::File(bytes) => code_reg::embedded_file_number(bytes),
            // Files count from 1 and stay below this bit.
            Embedded::Directory => {
                let hash = relative.bytes().fold(0x811c_9dc5u32, |hash, byte| {
                    (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193)
                });
                hash | 1 << 31
            }
        };
        // The file type bits of a mode, the same on every Unix.
        const S_IFREG: u32 = 0o100000;
        const S_IFDIR: u32 = 0o040000;
        let (size, kind, mode) = match node {
            Embedded::File(bytes) => (bytes.len() as u64, "regular", S_IFREG | 0o444),
            Embedded::Directory => (0, "directory", S_IFDIR | 0o555),
        };
        Info {
            size,
            kind,
            access: "read",
            times: [0; 3],
            mode,
            links: 1,
            device: 0,
            raw_device: 0,
            inode,
            uid: 0,
            gid: 0,
        }
    }
}

fn file_info(env: &mut ErlNifEnv, info: Info) -> Term {
    let heap = &mut env.heap;
    let fields = [
        heap::mk_atom("file_info"),
        heap.uint(info.size),
        heap::mk_atom(info.kind),
        heap::mk_atom(info.access),
        heap.int(info.times[0]),
        heap.int(info.times[1]),
        heap.int(info.times[2]),
        heap.uint(info.mode.into()),
        heap.uint(info.links.into()),
        heap.uint(info.device.into()),
        heap.uint(info.raw_device.into()),
        heap.uint(info.inode.into()),
        heap.uint(info.uid.into()),
        heap.uint(info.gid.into()),
    ];
    heap.tuple(&fields)
}

#[cfg(not(target_arch = "wasm32"))]
fn set_permissions(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let mode = integer::<u32>(args[1])? & 0o6777;
    let result = path(&args[0]).and_then(writable).and_then(|p| {
        let set = |mode| fs::set_permissions(os_path(p)?, Permissions::from_mode(mode));
        set(mode).or_else(|_| set(mode & 0o777))
    });
    status(env, result)
}

#[cfg(not(target_arch = "wasm32"))]
fn set_owner(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let uid = integer::<i32>(args[1])? as libc::uid_t;
    let gid = integer::<i32>(args[2])? as libc::gid_t;
    status(
        env,
        path(&args[0])
            .and_then(writable)
            .and_then(|p| os_result(unsafe { libc::chown(p.as_ptr(), uid, gid) })),
    )
}

#[cfg(not(target_arch = "wasm32"))]
fn set_time(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let times = libc::utimbuf {
        actime: integer(args[1])?,
        modtime: integer(args[2])?,
    };
    let _: i64 = integer(args[3])?;
    status(
        env,
        path(&args[0])
            .and_then(writable)
            .and_then(|p| os_result(unsafe { libc::utime(p.as_ptr(), &times) })),
    )
}

#[cfg(target_arch = "wasm32")]
fn unsupported_mutation(env: &mut ErlNifEnv, path_term: &Term) -> Result {
    status(env, path(path_term).and_then(writable).and(Err(raw_error(errno::ENOTSUP))))
}

#[cfg(target_arch = "wasm32")]
fn set_permissions(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _: u32 = integer(args[1])?;
    unsupported_mutation(env, &args[0])
}

#[cfg(target_arch = "wasm32")]
fn set_owner(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _: i32 = integer(args[1])?;
    let _: i32 = integer(args[2])?;
    unsupported_mutation(env, &args[0])
}

#[cfg(target_arch = "wasm32")]
fn set_time(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    for &value in &args[1..] {
        let _: i64 = integer(value)?;
    }
    unsupported_mutation(env, &args[0])
}

fn list_dir(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let result = path(&args[0]).and_then(|p| {
        if let Some(relative) = embedded(p) {
            return match embedded_node(&relative)? {
                Embedded::Directory => Ok(code_reg::embedded_list(&relative)
                    .into_iter()
                    .map(|name| name.as_bytes().to_vec())
                    .collect()),
                Embedded::File(_) => Err(raw_error(errno::ENOTDIR)),
            };
        }
        fs::read_dir(os_path(p)?)?
            .map(|entry| entry.map(|e| e.file_name().into_encoded_bytes()))
            .collect::<io::Result<Vec<Vec<u8>>>>()
    });
    reply(env, result, |env, names| {
        // The Erlang wrapper reverses this list while decoding the names.
        let names: Vec<Term> = names
            .iter()
            .rev()
            .map(|name| env.heap.binary(name))
            .collect();
        let list = env.heap.list(&names);
        ok(env, list)
    })
}

fn read_link(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let result = path(&args[0]).and_then(|p| match embedded(p) {
        // The tree has no links.
        Some(relative) => embedded_node(&relative).and(Err(raw_error(errno::EINVAL))),
        None => fs::read_link(os_path(p)?),
    });
    reply(env, result, |env, name| {
        binary_reply(env, name.as_os_str().as_encoded_bytes())
    })
}

/// For the operations that make or move a name: neither path may be in the executable's tree.
fn two_paths(args: &[Term], f: impl FnOnce(&Path, &Path) -> io::Result<()>) -> io::Result<()> {
    let src = writable(path(&args[0])?)?;
    let dst = writable(path(&args[1])?)?;
    f(os_path(src)?, os_path(dst)?)
}

fn hard_link(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    status(env, two_paths(args, |src, dst| fs::hard_link(src, dst)))
}

#[cfg(not(target_arch = "wasm32"))]
fn soft_link(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    // What a link names is only text: it may name a file of the executable's tree. The
    // link itself cannot be made there.
    let result = path(&args[0]).and_then(|target| {
        let link = writable(path(&args[1])?)?;
        std::os::unix::fs::symlink(os_path(target)?, os_path(link)?)
    });
    status(env, result)
}

#[cfg(target_arch = "wasm32")]
fn soft_link(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let result = path(&args[0]).and_then(|_| path(&args[1]))
        .and_then(writable)
        .and(Err(raw_error(errno::ENOTSUP)));
    status(env, result)
}

fn rename(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    status(
        env,
        two_paths(args, |src, dst| fs::rename(src, dst)).map_err(|e| {
            if e.raw_os_error() == Some(errno::ENOTEMPTY) {
                raw_error(errno::EEXIST)
            } else {
                e
            }
        }),
    )
}

fn make_dir(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    status(
        env,
        path(&args[0])
            .and_then(writable)
            .and_then(|p| fs::create_dir(os_path(p)?)),
    )
}

fn del_file(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    status(
        env,
        path(&args[0])
            .and_then(writable)
            .and_then(|p| fs::remove_file(os_path(p)?))
            .map_err(|e| {
                if e.raw_os_error() == Some(errno::EISDIR) {
                    raw_error(errno::EPERM)
                } else {
                    e
                }
            }),
    )
}

fn del_dir(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    status(
        env,
        path(&args[0])
            .and_then(writable)
            .and_then(|p| fs::remove_dir(os_path(p)?)),
    )
}

fn set_cwd(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    status(
        env,
        path(&args[0]).and_then(|p| match embedded(p) {
            // The process cannot be in a directory the host does not have.
            Some(relative) => embedded_node(&relative).and(Err(raw_error(errno::ENOTSUP))),
            None => std::env::set_current_dir(os_path(p)?),
        }),
    )
}

fn get_cwd(env: &mut ErlNifEnv, _: &[Term]) -> Result {
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    let cwd: io::Result<std::path::PathBuf> = Ok(std::path::PathBuf::from(BUNDLE_ROOT));
    #[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
    let cwd = std::env::current_dir();
    reply(env, cwd, |env, cwd| {
        binary_reply(env, cwd.as_os_str().as_encoded_bytes())
    })
}

fn device_cwd(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let _: i32 = integer(args[0])?;
    Ok(error(env, "enotsup"))
}

fn altname(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    match path(&args[0]) {
        Ok(_) => Ok(error(env, "enotsup")),
        Err(e) => Ok(errno(env, e)),
    }
}

pub fn native_name_encoding(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(crate::atom!("utf8"))
}

pub fn name_to_native(p: &mut Process, args: &[Eterm]) -> BifResult {
    let mut bytes = Vec::new();
    if args[0].is_binary() {
        bytes = crate::binary::to_bytes(args[0]);
    } else {
        let mut lists = vec![args[0]];
        while let Some(mut list) = lists.pop() {
            while list.is_cons() {
                let item = list.head();
                list = list.tail();
                if item.is_cons() {
                    lists.push(list);
                    list = item;
                } else if !item.is_nil() {
                    let ch = item
                        .as_small()
                        .and_then(|n| u32::try_from(n).ok())
                        .and_then(char::from_u32)
                        .ok_or_else(Exc::badarg)?;
                    bytes.extend_from_slice(ch.encode_utf8(&mut [0; 4]).as_bytes());
                }
            }
            if !list.is_nil() {
                return Err(Exc::badarg());
            }
        }
    }
    if bytes.contains(&0) {
        return Err(Exc::badarg());
    }
    bytes.push(0);
    Ok(crate::heap::make_binary(p, &bytes))
}

fn binary_name(term: Eterm) -> std::result::Result<Vec<u8>, Exc> {
    if term.is_binary() {
        Ok(crate::binary::to_bytes(term))
    } else {
        Err(Exc::badarg())
    }
}

pub fn native_to_name(p: &mut Process, args: &[Eterm]) -> BifResult {
    let name = binary_name(args[0])?;
    Ok(match std::str::from_utf8(&name) {
        Ok(text) => crate::heap::make_charlist(p, text),
        Err(_) => crate::heap::make_tuple(p, &[Eterm::ERROR, crate::atom!("warning")]),
    })
}

pub fn normalize_utf8(p: &mut Process, args: &[Eterm]) -> BifResult {
    use unicode_normalization::UnicodeNormalization;
    let name = binary_name(args[0])?;
    let normalized: String = std::str::from_utf8(&name)
        .map_err(|_| Exc::badarg())?
        .nfc()
        .collect();
    Ok(crate::heap::make_charlist(p, &normalized))
}

pub fn is_translatable(_: &mut Process, args: &[Eterm]) -> BifResult {
    Ok(Eterm::from_bool(
        std::str::from_utf8(&binary_name(args[0])?).is_ok(),
    ))
}
