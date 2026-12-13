//! `ErlNifIOQueue` / `ErlNifIOVec` (`enif_ioq_*`, `enif_inspect_iovec`).

#![allow(clippy::missing_safety_doc)]

use super::env::{t, ErlNifEnv};
use super::ffi::*;
use super::heap::{self, BinBlob, Term, View, NIL};
use core::ffi::{c_char, c_int, c_void};
use std::collections::VecDeque;

/// Bytes `off..off + len` of `blob` (named by offset: the address comes from the blob).
struct Chunk {
    blob: *mut BinBlob,
    off: usize,
    len: usize,
}

impl Chunk {
    fn data(&self) -> *const u8 {
        // SAFETY: the chunk owns a reference to `blob` and `off + len` lies inside it (`push`).
        unsafe { (*self.blob).data().add(self.off) }
    }
}

impl Drop for Chunk {
    fn drop(&mut self) {
        // SAFETY: each chunk owns one blob reference.
        unsafe { BinBlob::dec(self.blob) };
    }
}

/// `ErlNifIOQueue`.
#[derive(Default)]
pub struct ErlNifIOQueue {
    chunks: VecDeque<Chunk>,
    size: usize,
    peek: Vec<SysIOVec>,
}

// Each chunk owns a reference to an immutable binary. The C peek array holds
// borrowed addresses inside those chunks and moves with their owner.
unsafe impl Send for ErlNifIOQueue {}

impl ErlNifIOQueue {
    pub(crate) fn len(&self) -> usize {
        self.size
    }

    pub(crate) fn chunks(&self) -> impl Iterator<Item = &[u8]> {
        self.chunks.iter().map(|chunk| {
            // The queue owns the underlying binary for this borrow.
            unsafe { core::slice::from_raw_parts(chunk.data(), chunk.len) }
        })
    }

    pub(crate) fn dequeue(&mut self, count: usize) -> bool {
        if count > self.size {
            return false;
        }
        let mut left = count;
        while left > 0 {
            let front = self.chunks.front_mut().expect("size accounting");
            if front.len <= left {
                left -= front.len;
                self.chunks.pop_front();
            } else {
                front.off += left;
                front.len -= left;
                left = 0;
            }
        }
        self.size -= count;
        true
    }

    pub(crate) fn enqueue_iovec(&mut self, term: Term, limit: usize) -> Option<Term> {
        // The inspector owns its result and the queue takes independent references.
        unsafe {
            let mut tail = 0;
            let mut iov = core::ptr::null_mut();
            if enif_inspect_iovec(
                core::ptr::null_mut(),
                limit,
                term,
                &mut tail,
                &mut iov,
            ) == 0
            {
                return None;
            }
            let success = enif_ioq_enqv(self, iov, 0) != 0;
            enif_free_iovec(iov);
            success.then_some(tail)
        }
    }
}

#[no_mangle]
pub extern "C" fn enif_ioq_create(opts: c_int) -> *mut ErlNifIOQueue {
    if opts != 1 {
        return core::ptr::null_mut();
    }
    Box::into_raw(Box::default())
}

#[no_mangle]
pub unsafe extern "C" fn enif_ioq_destroy(q: *mut ErlNifIOQueue) {
    if !q.is_null() {
        drop(Box::from_raw(q));
    }
}

unsafe fn push(q: &mut ErlNifIOQueue, blob: *mut BinBlob, off: usize, len: usize) {
    if len == 0 {
        BinBlob::dec(blob);
        return;
    }
    assert!(
        off.checked_add(len).is_some_and(|end| end <= (*blob).published()),
        "queued range outside its blob"
    );
    q.size += len;
    q.chunks.push_back(Chunk { blob, off, len });
}

#[no_mangle]
pub unsafe extern "C" fn enif_ioq_enq_binary(
    q: *mut ErlNifIOQueue,
    bin: *mut ErlNifBinary,
    skip: usize,
) -> c_int {
    let q = &mut *q;
    let b = &mut *bin;
    if skip > b.size {
        return 0;
    }
    let blob = if b.ref_bin.is_null() {
        match BinBlob::try_from_slice(core::slice::from_raw_parts(b.data, b.size)) {
            Some(nb) => nb,
            None => return 0,
        }
    } else {
        let blob = b.ref_bin as *mut BinBlob;
        b.ref_bin = core::ptr::null_mut();
        blob
    };
    push(q, blob, skip, b.size - skip);
    1
}

#[no_mangle]
pub unsafe extern "C" fn enif_ioq_enqv(
    q: *mut ErlNifIOQueue,
    iov: *mut ErlNifIOVec,
    skip: usize,
) -> c_int {
    let q = &mut *q;
    let v = &*iov;
    if skip > v.size {
        return 0;
    }
    // Take every reference first so an allocation failure leaves the queue untouched.
    let mut staged: Vec<(*mut BinBlob, usize, usize)> =
        Vec::with_capacity(v.iovcnt.max(0) as usize);
    for i in 0..v.iovcnt.max(0) as usize {
        let e = *v.iov.add(i);
        let rb = if v.ref_bins.is_null() {
            core::ptr::null_mut()
        } else {
            *v.ref_bins.add(i) as *mut BinBlob
        };
        if rb.is_null() {
            let src = core::slice::from_raw_parts(e.iov_base as *const u8, e.iov_len);
            match BinBlob::try_from_slice(src) {
                Some(nb) => staged.push((nb, 0, e.iov_len)),
                None => {
                    for (b, _, _) in staged {
                        BinBlob::dec(b);
                    }
                    return 0;
                }
            }
        } else {
            let off = (*rb).offset_of(e.iov_base as *const u8, e.iov_len);
            BinBlob::inc(rb);
            staged.push((rb, off, e.iov_len));
        }
    }
    let mut skip = skip;
    for (blob, off, len) in staged {
        let s = skip.min(len);
        skip -= s;
        push(q, blob, off + s, len - s);
    }
    1
}

#[no_mangle]
pub unsafe extern "C" fn enif_ioq_size(q: *mut ErlNifIOQueue) -> usize {
    (*q).size
}

#[no_mangle]
pub unsafe extern "C" fn enif_ioq_deq(
    q: *mut ErlNifIOQueue,
    count: usize,
    size: *mut usize,
) -> c_int {
    let q = &mut *q;
    if !q.dequeue(count) {
        return 0;
    }
    if !size.is_null() {
        *size = q.size;
    }
    1
}

#[no_mangle]
pub unsafe extern "C" fn enif_ioq_peek(q: *mut ErlNifIOQueue, iovlen: *mut c_int) -> *mut SysIOVec {
    let q = &mut *q;
    q.peek = q
        .chunks
        .iter()
        .map(|c| SysIOVec {
            iov_base: c.data() as *mut c_char,
            iov_len: c.len,
        })
        .collect();
    if !iovlen.is_null() {
        *iovlen = q.peek.len() as c_int;
    }
    q.peek.as_mut_ptr()
}

#[no_mangle]
pub unsafe extern "C" fn enif_ioq_peek_head(
    env: *mut ErlNifEnv,
    q: *mut ErlNifIOQueue,
    size: *mut usize,
    head: *mut ErlNifTerm,
) -> c_int {
    let q = &mut *q;
    let Some(c) = q.chunks.front() else { return 0 };
    let term = (*env).heap.refc_binary_shared(c.blob, c.off, c.len);
    if !size.is_null() {
        *size = c.len;
    }
    *head = term;
    1
}

#[no_mangle]
pub unsafe extern "C" fn enif_inspect_iovec(
    env: *mut ErlNifEnv,
    max_length: usize,
    iovec_term: ErlNifTerm,
    tail: *mut ErlNifTerm,
    iovec: *mut *mut ErlNifIOVec,
) -> c_int {
    let _ = env;
    let mut cur: Term = t(iovec_term);
    let mut parts: Vec<(*mut BinBlob, *const u8, usize)> = Vec::new();
    let mut total = 0usize;
    while heap::is_list(cur) && total < max_length {
        let (h, tl) = heap::cons_parts(cur);
        let (data, bits, blob) = match heap::view(h) {
            View::Binary { data, bits, blob } if bits % 8 == 0 => (data, bits, blob),
            _ => {
                for (b, _, _) in parts {
                    BinBlob::dec(b);
                }
                return 0;
            }
        };
        let len = bits / 8;
        let (blob, base) = match blob {
            Some(b) => {
                BinBlob::inc(b);
                (b, data)
            }
            None => match BinBlob::try_from_slice(core::slice::from_raw_parts(data, len)) {
                Some(nb) => (nb, (*nb).data() as *const u8),
                None => {
                    for (b, _, _) in parts {
                        BinBlob::dec(b);
                    }
                    return 0;
                }
            },
        };
        parts.push((blob, base, len));
        total += len;
        cur = tl;
    }
    if !heap::is_list(cur) && cur != NIL {
        for (b, _, _) in parts {
            BinBlob::dec(b);
        }
        return 0;
    }
    let n = parts.len();
    let mut v = Box::new(ErlNifIOVec {
        iovcnt: n as c_int,
        size: total,
        iov: core::ptr::null_mut(),
        ref_bins: core::ptr::null_mut(),
        flags: 0,
        small_iov: [SysIOVec {
            iov_base: core::ptr::null_mut(),
            iov_len: 0,
        }; ERL_NIF_IOVEC_SIZE],
        small_ref_bin: [core::ptr::null_mut(); ERL_NIF_IOVEC_SIZE],
    });
    if n <= ERL_NIF_IOVEC_SIZE {
        v.iov = v.small_iov.as_mut_ptr();
        v.ref_bins = v.small_ref_bin.as_mut_ptr();
    } else {
        v.iov = Box::leak(
            vec![
                SysIOVec {
                    iov_base: core::ptr::null_mut(),
                    iov_len: 0
                };
                n
            ]
            .into_boxed_slice(),
        )
        .as_mut_ptr();
        v.ref_bins =
            Box::leak(vec![core::ptr::null_mut::<c_void>(); n].into_boxed_slice()).as_mut_ptr();
        v.flags = 1;
    }
    for (i, (blob, base, len)) in parts.into_iter().enumerate() {
        *v.iov.add(i) = SysIOVec {
            iov_base: base as *mut c_char,
            iov_len: len,
        };
        *v.ref_bins.add(i) = blob.cast();
    }
    *tail = cur;
    *iovec = Box::into_raw(v);
    1
}

#[no_mangle]
pub unsafe extern "C" fn enif_free_iovec(iov: *mut ErlNifIOVec) {
    if iov.is_null() {
        return;
    }
    let v = Box::from_raw(iov);
    let n = v.iovcnt as usize;
    for i in 0..n {
        let b = *v.ref_bins.add(i) as *mut BinBlob;
        if !b.is_null() {
            BinBlob::dec(b);
        }
    }
    if v.flags == 1 {
        drop(Box::from_raw(core::ptr::slice_from_raw_parts_mut(v.iov, n)));
        drop(Box::from_raw(core::ptr::slice_from_raw_parts_mut(
            v.ref_bins, n,
        )));
    }
}
