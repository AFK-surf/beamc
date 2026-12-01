//! The prim_buffer NIFs shared by OTP's raw file read-ahead and line readers.

use crate::nif::builtin::{self, integer, ok, Result};
use crate::nif::env::ErlNifEnv;
use crate::nif::ffi::{ErlNifEntry, ERL_NIF_DIRTY_JOB_CPU_BOUND as CPU};
use crate::nif::heap::{self, Term, NIL};
use crate::nif::ioq::ErlNifIOQueue;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard};

#[derive(Default)]
struct Buffer {
    queue: Mutex<ErlNifIOQueue>,
    locked: AtomicBool,
}

pub(crate) fn entry() -> &'static ErlNifEntry {
    builtin::entry!(c"prim_buffer", Some(builtin::load_resource::<Buffer>);
        c"new"/0 => new, 0;
        c"size"/1 => size, 0;
        c"peek_head"/1 => peek_head, 0;
        c"copying_read"/2 => copying_read, 0;
        c"write"/2 => write, CPU;
        c"skip"/2 => skip, 0;
        c"find_byte_index"/2 => find, CPU;
        c"try_lock"/1 => try_lock, 0;
        c"unlock"/1 => unlock, 0;
    )
}

fn buffer<'a>(env: &ErlNifEnv, arg: &'a Term) -> Result<&'a Buffer> {
    // This library's load callback registers Buffer as its resource.
    unsafe { builtin::get_resource::<Buffer>(env, arg) }
}

fn queue<'a>(env: &ErlNifEnv, arg: &'a Term) -> Result<MutexGuard<'a, ErlNifIOQueue>> {
    Ok(buffer(env, arg)?
        .queue
        .lock()
        .unwrap_or_else(|e| e.into_inner()))
}

fn new(env: &mut ErlNifEnv, _: &[Term]) -> Result {
    unsafe { builtin::make_resource(env, Buffer::default()) }
}

fn size(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let len = queue(env, &args[0])?.len();
    Ok(env.heap.uint(len as u64))
}

fn peek_head(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let queue = queue(env, &args[0])?;
    let chunk = queue.chunks().next().ok_or("badarg")?;
    Ok(env.heap.binary(chunk))
}

fn copying_read(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let len: usize = integer(args[1])?;
    let mut queue = queue(env, &args[0])?;
    if len > queue.len() {
        return Err("badarg");
    }
    let mut bytes = Vec::with_capacity(len);
    for chunk in queue.chunks() {
        let left = len - bytes.len();
        if left == 0 {
            break;
        }
        bytes.extend_from_slice(&chunk[..left.min(chunk.len())]);
    }
    queue.dequeue(len);
    Ok(env.heap.binary(&bytes))
}

fn write(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let mut queue = queue(env, &args[0])?;
    let mut data = args[1];
    while data != NIL {
        data = queue.enqueue_iovec(data, 64 * 1024).ok_or("badarg")?;
    }
    Ok(heap::mk_atom("ok"))
}

fn skip(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    if !queue(env, &args[0])?.dequeue(integer(args[1])?) {
        return Err("badarg");
    }
    Ok(heap::mk_atom("ok"))
}

fn find(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let needle: u8 = integer(args[1])?;
    let queue = queue(env, &args[0])?;
    let mut offset = 0;
    for chunk in queue.chunks() {
        if let Some(index) = chunk.iter().position(|&byte| byte == needle) {
            let index = env.heap.uint((offset + index) as u64);
            return Ok(ok(env, index));
        }
        offset += chunk.len();
    }
    Ok(heap::mk_atom("not_found"))
}

fn try_lock(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let locked = buffer(env, &args[0])?.locked.swap(true, Ordering::Acquire);
    Ok(heap::mk_atom(if locked { "busy" } else { "acquired" }))
}

fn unlock(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    if !buffer(env, &args[0])?.locked.swap(false, Ordering::Release) {
        return Err("lock_order_violation");
    }
    Ok(heap::mk_atom("ok"))
}
