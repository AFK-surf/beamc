//! The exported `enif_*` C symbols (OTP 29, NIF API 2.18).
//!
//! All functions follow the documented `erl_nif` contracts: pointers coming
//! from C are trusted to be valid as required by the API, terms must belong to
//! the given env (or be immediates).

#![allow(clippy::missing_safety_doc)]

use super::env::{env_mut, t, EnvKind, ErlNifEnv, Scheduled};
use super::ffi::*;
use super::heap::{self, Heap, OwnedTerm, Term, View, NIL, NON_VALUE};
use super::resource::{self, ResourceType};
use super::{atom, hooks, sys, thread_type};
use crate::term::Eterm;
use beamc_core::abi;
use core::ffi::{c_char, c_int, c_long, c_uint, c_ulong, c_void, CStr};
use core::sync::atomic::{AtomicI64, AtomicU64, Ordering};
use std::borrow::Cow;
#[cfg(not(target_arch = "wasm32"))]
use std::ffi::CString;

#[inline]
unsafe fn envr<'a, 'p>(env: *mut ErlNifEnv<'p>) -> &'a mut ErlNifEnv<'p> {
    &mut *env
}

#[inline]
fn r(x: Term) -> ErlNifTerm {
    x
}

#[inline]
fn b(v: bool) -> c_int {
    v as c_int
}

unsafe fn bytes<'a>(p: *const c_char, len: usize) -> &'a [u8] {
    if len == 0 {
        &[]
    } else {
        core::slice::from_raw_parts(p.cast::<u8>(), len)
    }
}

unsafe fn cstr_bytes<'a>(p: *const c_char) -> &'a [u8] {
    if p.is_null() {
        &[]
    } else {
        CStr::from_ptr(p).to_bytes()
    }
}

fn decode_text(raw: &[u8], enc: c_int) -> Option<Cow<'_, str>> {
    match enc {
        ERL_NIF_LATIN1 if raw.is_ascii() => {
            // SAFETY: ASCII bytes are already valid UTF-8.
            Some(Cow::Borrowed(unsafe {
                core::str::from_utf8_unchecked(raw)
            }))
        }
        ERL_NIF_LATIN1 => Some(Cow::Owned(atom::latin1_to_string(raw))),
        ERL_NIF_UTF8 => core::str::from_utf8(raw).ok().map(Cow::Borrowed),
        _ => None,
    }
}

#[cfg(test)]
#[test]
fn nif_atom_text_preserves_latin1_and_utf8_decoding() {
    let raw = b"ok\0";
    for encoding in [ERL_NIF_LATIN1, ERL_NIF_UTF8] {
        assert!(matches!(
            decode_text(raw, encoding),
            Some(Cow::Borrowed("ok\0"))
        ));
    }
    let utf8 = "é".as_bytes();
    assert!(matches!(
        decode_text(utf8, ERL_NIF_UTF8),
        Some(Cow::Borrowed("é"))
    ));
    assert!(matches!(decode_text(utf8, ERL_NIF_LATIN1), Some(Cow::Owned(text)) if text == "Ã©"));
    assert!(decode_text(&[0xff], ERL_NIF_UTF8).is_none());
}

fn badarg(env: &mut ErlNifEnv) -> ErlNifTerm {
    env.exception = heap::atom_term(abi::ATOM_BADARG);
    r(NON_VALUE)
}

// ---------------------------------------------------------------------------
// Memory
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_alloc(size: usize) -> *mut c_void {
    sys::malloc(size)
}

#[no_mangle]
pub unsafe extern "C" fn enif_realloc(ptr: *mut c_void, size: usize) -> *mut c_void {
    sys::realloc(ptr, size)
}

#[no_mangle]
pub unsafe extern "C" fn enif_free(ptr: *mut c_void) {
    sys::free(ptr)
}

// ---------------------------------------------------------------------------
// Environments
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_priv_data(env: *mut ErlNifEnv) -> *mut c_void {
    let Some(e) = env_mut(env) else {
        return core::ptr::null_mut();
    };
    if e.kind == EnvKind::Load && !e.load_priv.is_null() {
        return *e.load_priv;
    }
    e.module().map_or(core::ptr::null_mut(), |m| m.priv_data())
}

#[no_mangle]
pub extern "C" fn enif_alloc_env() -> *mut ErlNifEnv<'static> {
    Box::into_raw(Box::new(ErlNifEnv::new(EnvKind::Independent)))
}

#[no_mangle]
pub unsafe extern "C" fn enif_free_env(env: *mut ErlNifEnv) {
    if env
        .as_ref()
        .is_some_and(|env| env.kind == EnvKind::Independent)
    {
        drop(Box::from_raw(env));
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_clear_env(env: *mut ErlNifEnv) {
    if let Some(e) = env_mut(env) {
        e.clear();
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_make_copy(
    dst_env: *mut ErlNifEnv,
    src_term: ErlNifTerm,
) -> ErlNifTerm {
    r(heap::copy_term(t(src_term), &mut envr(dst_env).heap))
}

// ---------------------------------------------------------------------------
// Type predicates
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn enif_is_atom(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::is_atom(t(term)))
}
#[no_mangle]
pub extern "C" fn enif_is_binary(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(matches!(heap::binary_data(t(term)), Some((_, bits)) if bits % 8 == 0))
}
#[no_mangle]
pub extern "C" fn enif_is_ref(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::is_ref(t(term)))
}
#[no_mangle]
pub extern "C" fn enif_is_fun(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::is_fun(t(term)))
}
#[no_mangle]
pub extern "C" fn enif_is_pid(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::is_pid(t(term)))
}
#[no_mangle]
pub extern "C" fn enif_is_port(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::is_port(t(term)))
}
#[no_mangle]
pub extern "C" fn enif_is_list(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::is_list(t(term)) || t(term) == NIL)
}
#[no_mangle]
pub extern "C" fn enif_is_tuple(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::tuple_elems(t(term)).is_some())
}
#[no_mangle]
pub extern "C" fn enif_is_empty_list(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(t(term) == NIL)
}
#[no_mangle]
pub extern "C" fn enif_is_map(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(Eterm(t(term)).is_map())
}
#[no_mangle]
pub extern "C" fn enif_is_number(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(heap::is_number(t(term)))
}
#[no_mangle]
pub unsafe extern "C" fn enif_is_exception(env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    b(t(term) == NON_VALUE && env_mut(env).is_some_and(|e| e.has_exception()))
}
#[no_mangle]
pub extern "C" fn enif_is_identical(lhs: ErlNifTerm, rhs: ErlNifTerm) -> c_int {
    b(heap::eq_exact(t(lhs), t(rhs)))
}
#[no_mangle]
pub extern "C" fn enif_compare(lhs: ErlNifTerm, rhs: ErlNifTerm) -> c_int {
    heap::compare(t(lhs), t(rhs)) as c_int
}

#[no_mangle]
pub extern "C" fn enif_term_type(_env: *mut ErlNifEnv, term: ErlNifTerm) -> c_int {
    match heap::view(t(term)) {
        View::Atom(_) => ERL_NIF_TERM_TYPE_ATOM,
        View::Binary { .. } => ERL_NIF_TERM_TYPE_BITSTRING,
        View::Float(_) => ERL_NIF_TERM_TYPE_FLOAT,
        View::Fun { .. } | View::Export { .. } => ERL_NIF_TERM_TYPE_FUN,
        View::Small(_) | View::Big { .. } => ERL_NIF_TERM_TYPE_INTEGER,
        View::Nil | View::Cons(..) => ERL_NIF_TERM_TYPE_LIST,
        View::Map => ERL_NIF_TERM_TYPE_MAP,
        View::LocalPid(_) | View::ExtPid { .. } => ERL_NIF_TERM_TYPE_PID,
        View::LocalPort(_) | View::ExtPort { .. } => ERL_NIF_TERM_TYPE_PORT,
        View::LocalRef | View::ExtRef { .. } | View::Resource(_) => ERL_NIF_TERM_TYPE_REFERENCE,
        View::Tuple(_) => ERL_NIF_TERM_TYPE_TUPLE,
        View::NonValue | View::Unknown(_) => -1,
    }
}

// ---------------------------------------------------------------------------
// Numbers
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn enif_make_int(_env: *mut ErlNifEnv, i: c_int) -> ErlNifTerm {
    r(heap::small(i as i64))
}
#[no_mangle]
pub extern "C" fn enif_make_uint(_env: *mut ErlNifEnv, i: c_uint) -> ErlNifTerm {
    r(heap::small(i as i64))
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_long(env: *mut ErlNifEnv, i: c_long) -> ErlNifTerm {
    make_signed(env, i)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_ulong(env: *mut ErlNifEnv, i: c_ulong) -> ErlNifTerm {
    make_unsigned(env, i)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_int64(env: *mut ErlNifEnv, i: i64) -> ErlNifTerm {
    make_signed(env, i)
}

unsafe fn make_signed(env: *mut ErlNifEnv, i: impl Into<i64>) -> ErlNifTerm {
    let i = i.into();
    if let Some(s) = beamc_core::abi::encode_small(i) {
        return r(s);
    }
    r(envr(env).heap.int(i))
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_uint64(env: *mut ErlNifEnv, i: u64) -> ErlNifTerm {
    make_unsigned(env, i)
}

unsafe fn make_unsigned(env: *mut ErlNifEnv, i: impl Into<u64>) -> ErlNifTerm {
    let i = i.into();
    if i <= (i64::MAX >> beamc_core::abi::SMALL_SHIFT) as u64 {
        return r(crate::term::Eterm::small(i as i64).0);
    }
    r(envr(env).heap.uint(i))
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_double(env: *mut ErlNifEnv, d: f64) -> ErlNifTerm {
    let e = envr(env);
    if !d.is_finite() {
        return badarg(e);
    }
    r(e.heap.float(d))
}

#[inline(always)]
fn get_int_in<T: TryFrom<i64> + TryFrom<i128>>(term: ErlNifTerm) -> Option<T> {
    let et = crate::term::Eterm(t(term));
    if let Some(v) = et.as_small() {
        return T::try_from(v).ok();
    }
    heap::int_value(et.0).and_then(|v| T::try_from(v).ok())
}

#[no_mangle]
pub unsafe extern "C" fn enif_get_int(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    ip: *mut c_int,
) -> c_int {
    match get_int_in::<c_int>(term) {
        Some(v) => {
            *ip = v;
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_uint(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    ip: *mut c_uint,
) -> c_int {
    match get_int_in::<c_uint>(term) {
        Some(v) => {
            *ip = v;
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_long(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    ip: *mut c_long,
) -> c_int {
    match get_int_in::<c_long>(term) {
        Some(v) => {
            *ip = v;
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_ulong(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    ip: *mut c_ulong,
) -> c_int {
    match get_int_in::<c_ulong>(term) {
        Some(v) => {
            *ip = v;
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_int64(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    ip: *mut i64,
) -> c_int {
    match get_int_in::<i64>(term) {
        Some(v) => {
            *ip = v;
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_uint64(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    ip: *mut u64,
) -> c_int {
    match get_int_in::<u64>(term) {
        Some(v) => {
            *ip = v;
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_double(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    dp: *mut f64,
) -> c_int {
    match heap::float_value(t(term)) {
        Some(f) => {
            *dp = f;
            1
        }
        None => 0,
    }
}

// ---------------------------------------------------------------------------
// Atoms
// ---------------------------------------------------------------------------

unsafe fn make_atom_bytes(env: *mut ErlNifEnv, raw: &[u8], enc: c_int) -> ErlNifTerm {
    let e = envr(env);
    match decode_text(raw, enc).and_then(|s| atom::intern(&s).ok()) {
        Some(id) => r(heap::atom_term(id)),
        None => badarg(e),
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_make_atom(env: *mut ErlNifEnv, name: *const c_char) -> ErlNifTerm {
    make_atom_bytes(env, cstr_bytes(name), ERL_NIF_LATIN1)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_atom_len(
    env: *mut ErlNifEnv,
    name: *const c_char,
    len: usize,
) -> ErlNifTerm {
    make_atom_bytes(env, bytes(name, len), ERL_NIF_LATIN1)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_new_atom(
    env: *mut ErlNifEnv,
    name: *const c_char,
    atom_out: *mut ErlNifTerm,
    enc: c_int,
) -> c_int {
    enif_make_new_atom_len(env, name, cstr_bytes(name).len(), atom_out, enc)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_new_atom_len(
    _env: *mut ErlNifEnv,
    name: *const c_char,
    len: usize,
    atom_out: *mut ErlNifTerm,
    enc: c_int,
) -> c_int {
    match decode_text(bytes(name, len), enc).and_then(|s| atom::intern(&s).ok()) {
        Some(id) => {
            *atom_out = r(heap::atom_term(id));
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_existing_atom(
    env: *mut ErlNifEnv,
    name: *const c_char,
    atom_out: *mut ErlNifTerm,
    enc: c_int,
) -> c_int {
    enif_make_existing_atom_len(env, name, cstr_bytes(name).len(), atom_out, enc)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_existing_atom_len(
    _env: *mut ErlNifEnv,
    name: *const c_char,
    len: usize,
    atom_out: *mut ErlNifTerm,
    enc: c_int,
) -> c_int {
    match decode_text(bytes(name, len), enc).and_then(|s| atom::lookup_existing(&s)) {
        Some(id) => {
            *atom_out = r(heap::atom_term(id));
            1
        }
        None => 0,
    }
}

fn encode_text(s: &str, enc: c_int) -> Option<Vec<u8>> {
    match enc {
        ERL_NIF_LATIN1 => atom::string_to_latin1(s),
        ERL_NIF_UTF8 => Some(s.as_bytes().to_vec()),
        _ => None,
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_get_atom(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    buf: *mut c_char,
    len: c_uint,
    enc: c_int,
) -> c_int {
    let Some(text) = heap::atom_text(t(term)) else {
        return 0;
    };
    let Some(raw) = encode_text(text, enc) else {
        return 0;
    };
    if raw.len() + 1 > len as usize {
        return 0;
    }
    core::ptr::copy_nonoverlapping(raw.as_ptr(), buf.cast::<u8>(), raw.len());
    *buf.add(raw.len()) = 0;
    (raw.len() + 1) as c_int
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_atom_length(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    len: *mut c_uint,
    enc: c_int,
) -> c_int {
    let Some(text) = heap::atom_text(t(term)) else {
        return 0;
    };
    let Some(raw) = encode_text(text, enc) else {
        return 0;
    };
    *len = raw.len() as c_uint;
    1
}

#[no_mangle]
pub extern "C" fn enif_get_atom_cache_index(
    _env: *mut ErlNifEnv,
    _atom: ErlNifTerm,
    _index: *mut c_uint,
) -> c_int {
    0
}
#[no_mangle]
pub extern "C" fn enif_max_atom_cache_index() -> c_uint {
    0
}

// ---------------------------------------------------------------------------
// Tuples, lists, strings
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_make_tuple(
    env: *mut ErlNifEnv,
    cnt: c_uint,
    mut args: ...
) -> ErlNifTerm {
    let mut v = Vec::with_capacity(cnt as usize);
    for _ in 0..cnt {
        v.push(args.next_arg::<ErlNifTerm>());
    }
    r(envr(env).heap.tuple(&v))
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_tuple_from_array(
    env: *mut ErlNifEnv,
    arr: *const ErlNifTerm,
    cnt: c_uint,
) -> ErlNifTerm {
    let s = if cnt == 0 {
        &[][..]
    } else {
        core::slice::from_raw_parts(arr, cnt as usize)
    };
    r(envr(env).heap.tuple(s))
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_tuple(
    _env: *mut ErlNifEnv,
    tpl: ErlNifTerm,
    arity: *mut c_int,
    array: *mut *const ErlNifTerm,
) -> c_int {
    match heap::tuple_elems(t(tpl)) {
        Some(e) => {
            *arity = e.len() as c_int;
            *array = e.as_ptr();
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_list(
    env: *mut ErlNifEnv,
    cnt: c_uint,
    mut args: ...
) -> ErlNifTerm {
    let mut v = Vec::with_capacity(cnt as usize);
    for _ in 0..cnt {
        v.push(args.next_arg::<ErlNifTerm>());
    }
    r(envr(env).heap.list(&v))
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_list_from_array(
    env: *mut ErlNifEnv,
    arr: *const ErlNifTerm,
    cnt: c_uint,
) -> ErlNifTerm {
    let s = if cnt == 0 {
        &[][..]
    } else {
        core::slice::from_raw_parts(arr, cnt as usize)
    };
    r(envr(env).heap.list(s))
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_list_cell(
    env: *mut ErlNifEnv,
    car: ErlNifTerm,
    cdr: ErlNifTerm,
) -> ErlNifTerm {
    r(envr(env).heap.cons(t(car), t(cdr)))
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_list_cell(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    head: *mut ErlNifTerm,
    tail: *mut ErlNifTerm,
) -> c_int {
    if !heap::is_list(t(term)) {
        return 0;
    }
    let (h, tl) = heap::cons_parts(t(term));
    *head = r(h);
    *tail = r(tl);
    1
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_list_length(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    len: *mut c_uint,
) -> c_int {
    let mut n: usize = 0;
    let mut cur = t(term);
    while heap::is_list(cur) {
        n += 1;
        cur = heap::cons_parts(cur).1;
    }
    if cur != NIL || n > c_uint::MAX as usize {
        return 0;
    }
    *len = n as c_uint;
    1
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_reverse_list(
    env: *mut ErlNifEnv,
    term: ErlNifTerm,
    list: *mut ErlNifTerm,
) -> c_int {
    let e = envr(env);
    let mut acc = NIL;
    let mut cur = t(term);
    while heap::is_list(cur) {
        let (h, tl) = heap::cons_parts(cur);
        acc = e.heap.cons(h, acc);
        cur = tl;
    }
    if cur != NIL {
        return 0;
    }
    *list = r(acc);
    1
}

unsafe fn make_string_bytes(env: *mut ErlNifEnv, raw: &[u8], enc: c_int) -> ErlNifTerm {
    let e = envr(env);
    match enc {
        ERL_NIF_UTF8 => match core::str::from_utf8(raw) {
            Ok(s) => r(e.heap.unicode_string(s)),
            Err(_) => badarg(e),
        },
        _ => r(e.heap.string(raw)),
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_make_string(
    env: *mut ErlNifEnv,
    string: *const c_char,
    enc: c_int,
) -> ErlNifTerm {
    make_string_bytes(env, cstr_bytes(string), enc)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_string_len(
    env: *mut ErlNifEnv,
    string: *const c_char,
    len: usize,
    enc: c_int,
) -> ErlNifTerm {
    make_string_bytes(env, bytes(string, len), enc)
}

fn string_bytes(list: Term, enc: c_int) -> Option<Vec<u8>> {
    let mut out = crate::scope::Out::default();
    for i in heap::list_elems(list)? {
        if !heap::is_small(i) {
            return None;
        }
        let v = heap::small_value(i);
        match enc {
            ERL_NIF_LATIN1 if (0..=255).contains(&v) => out.push(v as u8),
            ERL_NIF_UTF8 => {
                let c = char::from_u32(u32::try_from(v).ok()?)?;
                let mut buf = [0u8; 4];
                out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
            }
            _ => return None,
        }
    }
    out.into_vec().ok()
}

#[no_mangle]
pub unsafe extern "C" fn enif_get_string(
    _env: *mut ErlNifEnv,
    list: ErlNifTerm,
    buf: *mut c_char,
    len: c_uint,
    enc: c_int,
) -> c_int {
    if len < 1 {
        return 0;
    }
    let Some(raw) = string_bytes(t(list), enc) else {
        return 0;
    };
    let cap = len as usize - 1;
    let n = raw.len().min(cap);
    core::ptr::copy_nonoverlapping(raw.as_ptr(), buf.cast::<u8>(), n);
    *buf.add(n) = 0;
    if raw.len() > cap {
        -(len as c_int)
    } else {
        (n + 1) as c_int
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_string_length(
    _env: *mut ErlNifEnv,
    list: ErlNifTerm,
    len: *mut c_uint,
    enc: c_int,
) -> c_int {
    match string_bytes(t(list), enc) {
        Some(raw) => {
            *len = raw.len() as c_uint;
            1
        }
        None => 0,
    }
}

// ---------------------------------------------------------------------------
// Binaries
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_alloc_binary(size: usize, bin: *mut ErlNifBinary) -> c_int {
    match heap::BinBlob::alloc(size) {
        Some(blob) => {
            (*bin).size = size;
            (*bin).data = (*blob).data();
            (*bin).ref_bin = blob.cast();
            (*bin).set_source(0);
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_realloc_binary(bin: *mut ErlNifBinary, size: usize) -> c_int {
    let b = &mut *bin;
    if b.ref_bin.is_null() {
        let old = bytes(b.data as *const c_char, b.size.min(size));
        let Some(blob) = heap::BinBlob::alloc(size) else {
            return 0;
        };
        core::ptr::copy_nonoverlapping(old.as_ptr(), (*blob).data(), old.len());
        b.ref_bin = blob.cast();
        b.data = (*blob).data();
        b.size = size;
        return 1;
    }
    let blob = b.ref_bin as *mut heap::BinBlob;
    if !heap::BinBlob::realloc(blob, size) {
        return 0;
    }
    b.data = (*blob).data();
    b.size = size;
    1
}
#[no_mangle]
pub unsafe extern "C" fn enif_release_binary(bin: *mut ErlNifBinary) {
    let b = &mut *bin;
    if !b.ref_bin.is_null() {
        heap::BinBlob::dec(b.ref_bin.cast());
        b.ref_bin = core::ptr::null_mut();
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_inspect_binary(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    bin: *mut ErlNifBinary,
) -> c_int {
    match heap::binary_data(t(term)) {
        Some((data, bits)) if bits % 8 == 0 => {
            let b = &mut *bin;
            let Ok(size) = usize::try_from(bits / 8) else { return 0 };
            b.size = size;
            b.data = data as *mut u8;
            b.ref_bin = core::ptr::null_mut();
            b.set_source(term);
            1
        }
        _ => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_inspect_iolist_as_binary(
    env: *mut ErlNifEnv,
    term: ErlNifTerm,
    bin: *mut ErlNifBinary,
) -> c_int {
    if heap::binary_bytes(t(term)).is_some() {
        return enif_inspect_binary(env, term, bin);
    }
    let mut out = Vec::new();
    if !heap::flatten_iolist(t(term), &mut out) {
        return 0;
    }
    let Some(bt) = envr(env).heap.try_binary(&out) else {
        return 0;
    };
    enif_inspect_binary(env, r(bt), bin)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_binary(
    env: *mut ErlNifEnv,
    bin: *mut ErlNifBinary,
) -> ErlNifTerm {
    let e = envr(env);
    let b = &mut *bin;
    if !b.ref_bin.is_null() {
        let blob = b.ref_bin as *mut heap::BinBlob;
        b.ref_bin = core::ptr::null_mut();
        let off = (*blob).offset_of(b.data, b.size);
        let term = e.heap.refc_binary_owned(blob, off, b.size);
        b.set_source(term);
        return r(term);
    }
    let source = b.source();
    if source != 0 {
        return source;
    }
    match e.heap.try_binary(bytes(b.data as *const c_char, b.size)) {
        Some(t) => r(t),
        None => badarg(e),
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_new_binary(
    env: *mut ErlNifEnv,
    size: usize,
    termp: *mut ErlNifTerm,
) -> *mut u8 {
    let Some((term, data)) = envr(env).heap.try_new_binary(size) else {
        return core::ptr::null_mut();
    };
    *termp = r(term);
    data
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_sub_binary(
    env: *mut ErlNifEnv,
    bin_term: ErlNifTerm,
    pos: usize,
    size: usize,
) -> ErlNifTerm {
    let e = envr(env);
    match e.heap.slice_binary(t(bin_term), pos, size) {
        Some(s) => r(s),
        None => badarg(e),
    }
}

// ---------------------------------------------------------------------------
// Maps
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_make_new_map(env: *mut ErlNifEnv) -> ErlNifTerm {
    r(envr(env).heap.map_sorted(&[]))
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_map_size(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    size: *mut usize,
) -> c_int {
    let map = Eterm(t(term));
    if !map.is_map() {
        return 0;
    }
    *size = crate::map::size(map);
    1
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_map_put(
    env: *mut ErlNifEnv,
    map_in: ErlNifTerm,
    key: ErlNifTerm,
    value: ErlNifTerm,
    map_out: *mut ErlNifTerm,
) -> c_int {
    match envr(env).heap.map_put(t(map_in), t(key), t(value)) {
        Some(m) => {
            *map_out = r(m);
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_map_value(
    _env: *mut ErlNifEnv,
    map: ErlNifTerm,
    key: ErlNifTerm,
    value: *mut ErlNifTerm,
) -> c_int {
    match heap::map_get(t(map), t(key)) {
        Some(v) => {
            *value = r(v);
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_map_update(
    env: *mut ErlNifEnv,
    map_in: ErlNifTerm,
    key: ErlNifTerm,
    value: ErlNifTerm,
    map_out: *mut ErlNifTerm,
) -> c_int {
    if heap::map_get(t(map_in), t(key)).is_none() {
        return 0;
    }
    enif_make_map_put(env, map_in, key, value, map_out)
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_map_remove(
    env: *mut ErlNifEnv,
    map_in: ErlNifTerm,
    key: ErlNifTerm,
    map_out: *mut ErlNifTerm,
) -> c_int {
    match envr(env).heap.map_remove(t(map_in), t(key)) {
        Some(m) => {
            *map_out = r(m);
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_map_from_arrays(
    env: *mut ErlNifEnv,
    keys: *const ErlNifTerm,
    values: *const ErlNifTerm,
    cnt: usize,
    map_out: *mut ErlNifTerm,
) -> c_int {
    let built = if cnt <= crate::map::FLAT_MAX {
        let mut stack = [core::mem::MaybeUninit::<(Term, Term)>::uninit(); crate::map::FLAT_MAX];
        for (i, slot) in stack[..cnt].iter_mut().enumerate() {
            slot.write((t(*keys.add(i)), t(*values.add(i))));
        }
        // SAFETY: `stack[..cnt]` was initialized above and `MaybeUninit<(Term, Term)>` is transparent.
        let pairs = core::slice::from_raw_parts(stack.as_ptr().cast::<(Term, Term)>(), cnt);
        envr(env).heap.map(pairs, true)
    } else {
        let pairs: Vec<(Term, Term)> = (0..cnt)
            .map(|i| (t(*keys.add(i)), t(*values.add(i))))
            .collect();
        envr(env).heap.map(&pairs, true)
    };
    match built {
        Some(m) => {
            *map_out = r(m);
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_map_iterator_create(
    _env: *mut ErlNifEnv,
    map: ErlNifTerm,
    iter: *mut ErlNifMapIterator,
    entry: c_int,
) -> c_int {
    let terms = Eterm(t(map));
    if !terms.is_map() {
        return 0;
    }
    let it = &mut *iter;
    it.map = map;
    it.size = crate::map::size(terms) as u64;
    it.idx = match entry {
        ERL_NIF_MAP_ITERATOR_FIRST => 1,
        ERL_NIF_MAP_ITERATOR_LAST => it.size,
        _ => return 0,
    };
    it.spare = [core::ptr::null_mut(); 2];
    let (keys, values) = if let Some((keys, values)) = crate::map::flat_parts(terms) {
        (keys.as_ptr(), values.as_ptr())
    } else {
        // The keys and then the values, the iterator's own until it is destroyed.
        let entries = crate::map::sorted_entries(terms);
        let words: Box<[u64]> = entries.iter().map(|entry| entry.0 .0).chain(entries.iter().map(|entry| entry.1 .0)).collect();
        let own = Box::into_raw(words).cast::<u64>();
        it.spare[0] = own.cast();
        (own.cast_const(), own.cast_const().add(entries.len()))
    };
    it.u.ks = keys as *mut ErlNifTerm;
    it.u.vs = values as *mut ErlNifTerm;
    1
}
/// A library that does not call this leaks what the iterator of a large map holds, as with OTP.
#[no_mangle]
pub unsafe extern "C" fn enif_map_iterator_destroy(_env: *mut ErlNifEnv, iter: *mut ErlNifMapIterator) {
    let it = &mut *iter;
    let own = core::mem::replace(&mut it.spare[0], core::ptr::null_mut());
    if !own.is_null() {
        // SAFETY: `enif_map_iterator_create` made it, of `size` keys and as many values.
        drop(Box::from_raw(core::ptr::slice_from_raw_parts_mut(own.cast::<u64>(), 2 * it.size as usize)));
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_map_iterator_is_head(
    _env: *mut ErlNifEnv,
    iter: *mut ErlNifMapIterator,
) -> c_int {
    b((*iter).size == 0 || (*iter).idx == 0)
}
#[no_mangle]
pub unsafe extern "C" fn enif_map_iterator_is_tail(
    _env: *mut ErlNifEnv,
    iter: *mut ErlNifMapIterator,
) -> c_int {
    b((*iter).size == 0 || (*iter).idx > (*iter).size)
}
#[no_mangle]
pub unsafe extern "C" fn enif_map_iterator_next(
    _env: *mut ErlNifEnv,
    iter: *mut ErlNifMapIterator,
) -> c_int {
    let it = &mut *iter;
    if it.idx <= it.size {
        it.idx += 1;
    }
    b(it.idx >= 1 && it.idx <= it.size)
}
#[no_mangle]
pub unsafe extern "C" fn enif_map_iterator_prev(
    _env: *mut ErlNifEnv,
    iter: *mut ErlNifMapIterator,
) -> c_int {
    let it = &mut *iter;
    if it.idx > 0 {
        it.idx -= 1;
    }
    b(it.idx >= 1 && it.idx <= it.size)
}
#[no_mangle]
pub unsafe extern "C" fn enif_map_iterator_get_pair(
    _env: *mut ErlNifEnv,
    iter: *mut ErlNifMapIterator,
    key: *mut ErlNifTerm,
    value: *mut ErlNifTerm,
) -> c_int {
    let it = &*iter;
    if it.idx == 0 || it.idx > it.size {
        return 0;
    }
    let Ok(index) = usize::try_from(it.idx - 1) else { return 0 };
    *key = *it.u.ks.add(index);
    *value = *it.u.vs.add(index);
    1
}

// ---------------------------------------------------------------------------
// Exceptions and scheduling
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_make_badarg(env: *mut ErlNifEnv) -> ErlNifTerm {
    badarg(envr(env))
}
#[no_mangle]
pub unsafe extern "C" fn enif_raise_exception(
    env: *mut ErlNifEnv,
    reason: ErlNifTerm,
) -> ErlNifTerm {
    envr(env).exception = t(reason);
    r(NON_VALUE)
}
#[no_mangle]
pub unsafe extern "C" fn enif_has_pending_exception(
    env: *mut ErlNifEnv,
    reason: *mut ErlNifTerm,
) -> c_int {
    let e = envr(env);
    if !e.has_exception() {
        return 0;
    }
    if !reason.is_null() {
        *reason = r(e.exception);
    }
    1
}
#[no_mangle]
pub unsafe extern "C" fn enif_schedule_nif(
    env: *mut ErlNifEnv,
    fun_name: *const c_char,
    flags: c_int,
    fp: Option<NifFptr>,
    argc: c_int,
    argv: *const ErlNifTerm,
) -> ErlNifTerm {
    let e = envr(env);
    let flags = flags as c_uint;
    let bad_flags = flags & !(ERL_NIF_DIRTY_JOB_CPU_BOUND | ERL_NIF_DIRTY_JOB_IO_BOUND) != 0
        || flags == (ERL_NIF_DIRTY_JOB_CPU_BOUND | ERL_NIF_DIRTY_JOB_IO_BOUND);
    let Some(fp) = fp else { return badarg(e) };
    if bad_flags || argc < 0 || e.kind != EnvKind::Process {
        return badarg(e);
    }
    let args = if argc == 0 {
        Vec::new()
    } else {
        core::slice::from_raw_parts(argv as *const Term, argc as usize).to_vec()
    };
    let name = String::from_utf8_lossy(cstr_bytes(fun_name)).into_owned();
    // Every scheduled call costs at least one reduction even for a NIF
    // which never calls enif_consume_timeslice.
    if let Some(ctx) = e.context() {
        crate::account::charge_running(Some(ctx), 1 + i64::from(argc) / crate::work::ELEMENTS as i64);
    }
    e.scheduled = Some(Scheduled {
        name,
        flags,
        fptr: fp,
        args,
    });
    r(NON_VALUE)
}
#[no_mangle]
pub unsafe extern "C" fn enif_consume_timeslice(env: *mut ErlNifEnv, percent: c_int) -> c_int {
    let e = envr(env);
    if !(1..=100).contains(&percent) || thread_type() > ERL_NIF_THR_NORMAL_SCHEDULER {
        return 0;
    }
    e.timeslice_pct = e.timeslice_pct.saturating_add(percent);
    if let Some(ctx) = e.context() {
        crate::account::charge_running(Some(ctx), abi::CONTEXT_REDS * percent as i64 / 100);
        if ctx.reds_left.get() <= 0 {
            return 1;
        }
    }
    b(e.timeslice_pct >= 100)
}
#[no_mangle]
pub extern "C" fn enif_thread_type() -> c_int {
    thread_type()
}

// ---------------------------------------------------------------------------
// Processes, ports, messages
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_self(
    caller_env: *mut ErlNifEnv,
    pid: *mut ErlNifPid,
) -> *mut ErlNifPid {
    match env_mut(caller_env) {
        Some(e) if e.self_pid != NON_VALUE => {
            (*pid).pid = r(e.self_pid);
            pid
        }
        _ => core::ptr::null_mut(),
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_local_pid(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    pid: *mut ErlNifPid,
) -> c_int {
    if heap::is_local_pid(t(term)) {
        (*pid).pid = term;
        1
    } else {
        0
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_get_local_port(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    port: *mut ErlNifPort,
) -> c_int {
    if heap::is_local_port(t(term)) {
        (*port).port_id = term;
        1
    } else {
        0
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_set_pid_undefined(pid: *mut ErlNifPid) {
    (*pid).pid = r(heap::atom_term(abi::ATOM_UNDEFINED));
}
#[no_mangle]
pub unsafe extern "C" fn enif_is_pid_undefined(pid: *const ErlNifPid) -> c_int {
    b((*pid).pid == r(heap::atom_term(abi::ATOM_UNDEFINED)))
}

unsafe fn take_message(msg_env: *mut ErlNifEnv, msg: ErlNifTerm) -> Option<OwnedTerm> {
    match env_mut(msg_env) {
        Some(me) => me
            .take_message_heap()
            .map(|heap| OwnedTerm::from_heap(heap, t(msg))),
        None => Some(OwnedTerm::new(t(msg))),
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_send(
    _env: *mut ErlNifEnv,
    to_pid: *const ErlNifPid,
    msg_env: *mut ErlNifEnv,
    msg: ErlNifTerm,
) -> c_int {
    let to = t((*to_pid).pid);
    let Some(owned) = take_message(msg_env, msg) else {
        return 0;
    };
    if !heap::is_pid(to) {
        return 0;
    }
    b(hooks().send(to, owned))
}
#[no_mangle]
pub unsafe extern "C" fn enif_port_command(
    _env: *mut ErlNifEnv,
    to_port: *const ErlNifPort,
    msg_env: *mut ErlNifEnv,
    msg: ErlNifTerm,
) -> c_int {
    let Some(owned) = take_message(msg_env, msg) else {
        return 0;
    };
    b(hooks().port_command(t((*to_port).port_id), owned))
}
#[no_mangle]
pub unsafe extern "C" fn enif_is_current_process_alive(env: *mut ErlNifEnv) -> c_int {
    match env_mut(env) {
        Some(e) if e.self_pid != NON_VALUE => b(hooks().is_process_alive(e.self_pid)),
        _ => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_is_process_alive(_env: *mut ErlNifEnv, pid: *mut ErlNifPid) -> c_int {
    b(hooks().is_process_alive(t((*pid).pid)))
}
#[no_mangle]
pub unsafe extern "C" fn enif_is_port_alive(_env: *mut ErlNifEnv, port: *mut ErlNifPort) -> c_int {
    b(hooks().is_port_alive(t((*port).port_id)))
}
#[no_mangle]
pub unsafe extern "C" fn enif_whereis_pid(
    _env: *mut ErlNifEnv,
    name: ErlNifTerm,
    pid: *mut ErlNifPid,
) -> c_int {
    match hooks().whereis(t(name)) {
        Some(p) => {
            (*pid).pid = r(p);
            1
        }
        None => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_whereis_port(
    _env: *mut ErlNifEnv,
    name: ErlNifTerm,
    port: *mut ErlNifPort,
) -> c_int {
    match hooks().whereis_port(t(name)) {
        Some(p) => {
            (*port).port_id = r(p);
            1
        }
        None => 0,
    }
}

// ---------------------------------------------------------------------------
// References, unique integers, hashing, term <-> binary
// ---------------------------------------------------------------------------

pub(crate) static REF_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Fresh local reference id words (3 × u32, like ERTS ordinary refs).
pub fn new_ref_words() -> [u32; 3] {
    let n = REF_COUNTER.fetch_add(1, Ordering::Relaxed);
    let salt = ref_salt();
    [(n & 0x3_FFFF) as u32, (n >> 18) as u32, salt]
}

fn ref_salt() -> u32 {
    static SALT: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *SALT.get_or_init(|| {
        let ts = sys::now(sys::CLOCK_REALTIME);
        (ts.tv_nsec as u32) ^ (crate::sys::process_id().rotate_left(16))
    })
}

#[no_mangle]
pub unsafe extern "C" fn enif_make_ref(env: *mut ErlNifEnv) -> ErlNifTerm {
    r(envr(env).heap.local_ref(&new_ref_words()))
}

pub(crate) static UNIQUE: AtomicI64 = AtomicI64::new(1);

#[no_mangle]
pub unsafe extern "C" fn enif_make_unique_integer(
    env: *mut ErlNifEnv,
    properties: c_int,
) -> ErlNifTerm {
    let v = UNIQUE.fetch_add(1, Ordering::Relaxed);
    let v = if properties & ERL_NIF_UNIQUE_POSITIVE != 0 {
        v
    } else {
        v - (1 << 40)
    };
    r(envr(env).heap.int(v))
}

#[no_mangle]
pub extern "C" fn enif_hash(htype: c_int, term: ErlNifTerm, salt: u64) -> u64 {
    match htype {
        ERL_NIF_PHASH2 => {
            // enif_hash has no error channel. A refused scope is ending and
            // cannot use the return value. Never expose a partial hash.
            crate::otp_hash::phash2_raw(crate::Eterm(t(term))).map_or(0, |h| u64::from(h) % (1 << 27))
        }
        _ => heap::hash_exact(t(term), salt),
    }
}

#[cfg(test)]
#[test]
fn nif_portable_hash_matches_otp_and_ignores_salt() {
    let term = r(crate::Eterm::small(0).0);
    // OTP 29.1.2 erlang:phash2(0).
    assert_eq!(enif_hash(ERL_NIF_PHASH2, term, 0), 88_723_725);
    assert_eq!(enif_hash(ERL_NIF_PHASH2, term, u64::MAX), 88_723_725);
}

#[no_mangle]
pub unsafe extern "C" fn enif_term_to_binary(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    bin: *mut ErlNifBinary,
) -> c_int {
    let Ok(data) = crate::dist::etf::encode(t(term)) else {
        return 0;
    };
    if enif_alloc_binary(data.len(), bin) == 0 {
        return 0;
    }
    core::ptr::copy_nonoverlapping(data.as_ptr(), (*bin).data, data.len());
    1
}
#[no_mangle]
pub unsafe extern "C" fn enif_binary_to_term(
    env: *mut ErlNifEnv,
    data: *const u8,
    sz: usize,
    term: *mut ErlNifTerm,
    opts: c_uint,
) -> usize {
    let input = if sz == 0 {
        &[][..]
    } else {
        core::slice::from_raw_parts(data, sz)
    };
    let safe = opts & ERL_NIF_BIN2TERM_SAFE != 0;
    if opts & !ERL_NIF_BIN2TERM_SAFE != 0 {
        return 0;
    }
    match crate::dist::etf::decode_prefix(input, &mut envr(env).heap, safe) {
        Ok((tm, used)) => {
            *term = r(tm);
            used
        }
        Err(_) => 0,
    }
}
#[no_mangle]
pub extern "C" fn enif_term_size(term: ErlNifTerm) -> usize {
    heap::size_words(t(term)) * core::mem::size_of::<Term>()
}

// ---------------------------------------------------------------------------
// Resources
// ---------------------------------------------------------------------------

unsafe fn open_rt(
    env: *mut ErlNifEnv,
    name: *const c_char,
    init: ErlNifResourceTypeInit,
    flags: c_int,
    tried: *mut c_int,
) -> *const ResourceType {
    let Some(e) = env_mut(env) else {
        return core::ptr::null();
    };
    let name = String::from_utf8_lossy(cstr_bytes(name)).into_owned();
    resource::open_type(e, None, &name, init, flags, tried.as_mut())
}

#[no_mangle]
pub unsafe extern "C" fn enif_open_resource_type(
    env: *mut ErlNifEnv,
    _module_str: *const c_char,
    name_str: *const c_char,
    dtor: Option<ErlNifResourceDtor>,
    flags: c_int,
    tried: *mut c_int,
) -> *const ResourceType {
    let init = ErlNifResourceTypeInit {
        dtor,
        stop: None,
        down: None,
        members: 1,
        dyncall: None,
    };
    open_rt(env, name_str, init, flags, tried)
}
#[no_mangle]
pub unsafe extern "C" fn enif_open_resource_type_x(
    env: *mut ErlNifEnv,
    name_str: *const c_char,
    init: *const ErlNifResourceTypeInit,
    flags: c_int,
    tried: *mut c_int,
) -> *const ResourceType {
    let i = &*init;
    let init = ErlNifResourceTypeInit {
        dtor: i.dtor,
        stop: i.stop,
        down: i.down,
        members: 3,
        dyncall: None,
    };
    open_rt(env, name_str, init, flags, tried)
}
#[no_mangle]
pub unsafe extern "C" fn enif_init_resource_type(
    env: *mut ErlNifEnv,
    name_str: *const c_char,
    init: *const ErlNifResourceTypeInit,
    flags: c_int,
    tried: *mut c_int,
) -> *const ResourceType {
    let i = &*init;
    let m = i.members;
    let init = ErlNifResourceTypeInit {
        dtor: if m >= 1 { i.dtor } else { None },
        stop: if m >= 2 { i.stop } else { None },
        down: if m >= 3 { i.down } else { None },
        members: m,
        dyncall: if m >= 4 { i.dyncall } else { None },
    };
    open_rt(env, name_str, init, flags, tried)
}
#[no_mangle]
pub unsafe extern "C" fn enif_alloc_resource(
    rtype: *const ResourceType,
    size: usize,
) -> *mut c_void {
    if rtype.is_null() {
        return core::ptr::null_mut();
    }
    // The native API, unlike Rust allocations, reports failure with null.
    let _trying = crate::fatal::TryAlloc::begin();
    resource::alloc(rtype, size)
}
#[no_mangle]
pub unsafe extern "C" fn enif_release_resource(obj: *mut c_void) {
    if !obj.is_null() {
        resource::release(resource::hdr_of(obj));
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_keep_resource(obj: *mut c_void) {
    if !obj.is_null() {
        resource::keep(resource::hdr_of(obj));
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_resource(env: *mut ErlNifEnv, obj: *mut c_void) -> ErlNifTerm {
    r(envr(env).heap.resource(resource::hdr_of(obj)))
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_resource_binary(
    env: *mut ErlNifEnv,
    obj: *mut c_void,
    data: *const c_void,
    size: usize,
) -> ErlNifTerm {
    let blob = heap::BinBlob::for_resource(resource::hdr_of(obj), data as *const u8, size);
    r(envr(env)
        .heap
        .refc_binary_owned(blob, 0, size))
}

/// Resource header behind a resource term or resource binary.
pub fn term_resource(term: Term) -> Option<*mut resource::ResourceHdr> {
    match heap::view(term) {
        View::Resource(h) => Some(h),
        // SAFETY: refc binaries reference a live blob.
        View::Binary {
            blob: Some(blob), ..
        } => match unsafe { (*blob).owner } {
            heap::BlobOwner::Resource(h) => Some(h),
            _ => None,
        },
        _ => None,
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_get_resource(
    _env: *mut ErlNifEnv,
    term: ErlNifTerm,
    rtype: *const ResourceType,
    objp: *mut *mut c_void,
) -> c_int {
    match term_resource(t(term)) {
        Some(h) if (*h).rtype == rtype => {
            *objp = resource::obj_of(h);
            1
        }
        _ => 0,
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_sizeof_resource(obj: *mut c_void) -> usize {
    (*resource::hdr_of(obj)).size
}
#[no_mangle]
pub unsafe extern "C" fn enif_dynamic_resource_call(
    env: *mut ErlNifEnv,
    module: ErlNifTerm,
    name: ErlNifTerm,
    rsrc: ErlNifTerm,
    call_data: *mut c_void,
) -> c_int {
    let (Some(m), Some(n)) = (heap::atom_text(t(module)), heap::atom_text(t(name))) else {
        return 1;
    };
    let Some(ty) = resource::find_type(m, n) else {
        return 1;
    };
    match term_resource(t(rsrc)) {
        Some(h) if (*h).rtype == ty => match (*ty).callbacks().dyncall {
            Some(f) => {
                f(env, resource::obj_of(h), call_data);
                0
            }
            None => 1,
        },
        _ => 1,
    }
}

fn monitor_token(reference: [u32; 3], id: u64, owner: usize) -> ErlNifMonitor {
    let mut token = ErlNifMonitor::default();
    for (slot, word) in token.data[..12].as_chunks_mut::<4>().0.iter_mut().zip(reference) {
        slot.copy_from_slice(&word.to_ne_bytes());
    }
    token.data[16..24].copy_from_slice(&id.to_ne_bytes());
    token.data[24..32].copy_from_slice(&(owner as u64).to_ne_bytes());
    token
}

#[cfg(test)]
#[test]
fn monitor_token_uses_fixed_width_slots() {
    let token = monitor_token([3, 5, 7], (1 << 44) + 11, 0x1234_5678);
    assert_eq!(token.data[..4], 3u32.to_ne_bytes());
    assert_eq!(token.data[12..16], [0; 4]);
    assert_eq!(token.data[16..24], ((1u64 << 44) + 11).to_ne_bytes());
    assert_eq!(token.data[24..], 0x1234_5678u64.to_ne_bytes());
}

pub(crate) static MONITOR_COUNTER: AtomicU64 = AtomicU64::new(1);

#[no_mangle]
pub unsafe extern "C" fn enif_monitor_process(
    _env: *mut ErlNifEnv,
    obj: *mut c_void,
    target_pid: *const ErlNifPid,
    monitor: *mut ErlNifMonitor,
) -> c_int {
    let hdr = resource::hdr_of(obj);
    if (*(*hdr).rtype).callbacks().down.is_none() {
        return -1;
    }
    let id = MONITOR_COUNTER.fetch_add(1, Ordering::Relaxed);
    let mon = monitor_token(new_ref_words(), id, hdr as usize);
    resource::add_monitor(hdr, mon);
    if !hooks().monitor_process(hdr, t((*target_pid).pid), &mon) {
        resource::remove_monitor(hdr, &mon);
        return 1;
    }
    if !monitor.is_null() {
        *monitor = mon;
    }
    0
}
#[no_mangle]
pub unsafe extern "C" fn enif_demonitor_process(
    _env: *mut ErlNifEnv,
    obj: *mut c_void,
    monitor: *const ErlNifMonitor,
) -> c_int {
    let hdr = resource::hdr_of(obj);
    if !resource::remove_monitor(hdr, &*monitor) {
        return 1;
    }
    hooks().demonitor_process(hdr, &*monitor);
    0
}
#[no_mangle]
pub unsafe extern "C" fn enif_compare_monitors(
    a: *const ErlNifMonitor,
    b2: *const ErlNifMonitor,
) -> c_int {
    (*a).data.cmp(&(*b2).data) as c_int
}
#[no_mangle]
pub unsafe extern "C" fn enif_make_monitor_term(
    env: *mut ErlNifEnv,
    mon: *const ErlNifMonitor,
) -> ErlNifTerm {
    let d = &(*mon).data;
    let w = [
        u32::from_ne_bytes(d[0..4].try_into().expect("4")),
        u32::from_ne_bytes(d[4..8].try_into().expect("4")),
        u32::from_ne_bytes(d[8..12].try_into().expect("4")),
    ];
    r(envr(env).heap.local_ref(&w))
}

// ---------------------------------------------------------------------------
// Time
// ---------------------------------------------------------------------------

fn unit_per_sec(unit: c_int) -> Option<i64> {
    match unit {
        ERL_NIF_SEC => Some(1),
        ERL_NIF_MSEC => Some(1_000),
        ERL_NIF_USEC => Some(1_000_000),
        ERL_NIF_NSEC => Some(1_000_000_000),
        _ => None,
    }
}

fn ns(ts: sys::timespec) -> i64 {
    ts.tv_sec * 1_000_000_000 + ts.tv_nsec
}

fn convert(val: i64, from: i64, to: i64) -> i64 {
    let v = val as i128 * to as i128;
    v.div_euclid(from as i128) as i64
}

#[no_mangle]
pub extern "C" fn enif_monotonic_time(unit: c_int) -> i64 {
    match unit_per_sec(unit) {
        Some(u) => convert(ns(sys::now(sys::CLOCK_MONOTONIC)), 1_000_000_000, u),
        None => ERL_NIF_TIME_ERROR,
    }
}
#[no_mangle]
pub extern "C" fn enif_time_offset(unit: c_int) -> i64 {
    match unit_per_sec(unit) {
        Some(u) => {
            let off = ns(sys::now(sys::CLOCK_REALTIME)) - ns(sys::now(sys::CLOCK_MONOTONIC));
            convert(off, 1_000_000_000, u)
        }
        None => ERL_NIF_TIME_ERROR,
    }
}
#[no_mangle]
pub extern "C" fn enif_convert_time_unit(val: i64, from: c_int, to: c_int) -> i64 {
    match (unit_per_sec(from), unit_per_sec(to)) {
        (Some(f), Some(t2)) => convert(val, f, t2),
        _ => ERL_NIF_TIME_ERROR,
    }
}

pub(crate) static LAST_NOW: AtomicI64 = AtomicI64::new(0);

#[no_mangle]
pub unsafe extern "C" fn enif_now_time(env: *mut ErlNifEnv) -> ErlNifTerm {
    let now = ns(sys::now(sys::CLOCK_REALTIME)) / 1000;
    let mut prev = LAST_NOW.load(Ordering::Relaxed);
    let us = loop {
        let next = now.max(prev + 1);
        match LAST_NOW.compare_exchange_weak(prev, next, Ordering::AcqRel, Ordering::Relaxed) {
            Ok(_) => break next,
            Err(p) => prev = p,
        }
    };
    let e = envr(env);
    r(e.heap.tuple(&crate::heap::timestamp_parts(i128::from(us)).map(heap::small)))
}
#[no_mangle]
pub unsafe extern "C" fn enif_cpu_time(env: *mut ErlNifEnv) -> ErlNifTerm {
    let us = ns(sys::now(sys::CLOCK_PROCESS_CPUTIME_ID)) / 1000;
    let e = envr(env);
    r(e.heap.tuple(&crate::heap::timestamp_parts(i128::from(us)).map(heap::small)))
}

// ---------------------------------------------------------------------------
// System
// ---------------------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_system_info(sip: *mut ErlNifSysInfo, si_size: usize) {
    static ERTS: &CStr = c"17.1.1";
    static OTP: &CStr = c"29";
    let info = ErlNifSysInfo {
        driver_major_version: 3,
        driver_minor_version: 3,
        erts_version: ERTS.as_ptr() as *mut c_char,
        otp_release: OTP.as_ptr() as *mut c_char,
        thread_support: i32::from(!cfg!(target_arch = "wasm32")),
        smp_support: i32::from(!cfg!(target_arch = "wasm32")),
        async_threads: 0,
        scheduler_threads: crate::bif::logical_cpus() as c_int,
        nif_major_version: ERL_NIF_MAJOR_VERSION,
        nif_minor_version: ERL_NIF_MINOR_VERSION,
        dirty_scheduler_support: 1,
    };
    let n = si_size.min(core::mem::size_of::<ErlNifSysInfo>());
    core::ptr::copy_nonoverlapping(
        &info as *const ErlNifSysInfo as *const u8,
        sip as *mut u8,
        n,
    );
}

#[no_mangle]
pub unsafe extern "C" fn enif_getenv(
    key: *const c_char,
    value: *mut c_char,
    value_size: *mut usize,
) -> c_int {
    let k = String::from_utf8_lossy(cstr_bytes(key)).into_owned();
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    let Some(v) = crate::sys::env::var(&k) else {
        return -1;
    };
    #[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
    let Some(v) = std::env::var_os(&k).map(|v| v.to_string_lossy().into_owned()) else {
        return -1;
    };
    if v.len() + 1 > *value_size {
        *value_size = v.len() + 1;
        return 1;
    }
    core::ptr::copy_nonoverlapping(v.as_ptr(), value.cast::<u8>(), v.len());
    *value.add(v.len()) = 0;
    *value_size = v.len();
    0
}

type DlErrHandler = Option<unsafe extern "C" fn(*mut c_void, *const c_char)>;

#[cfg(not(target_arch = "wasm32"))]
#[no_mangle]
pub unsafe extern "C" fn enif_dlopen(
    lib: *const c_char,
    err_handler: DlErrHandler,
    err_arg: *mut c_void,
) -> *mut c_void {
    let mut path = String::from_utf8_lossy(cstr_bytes(lib)).into_owned();
    if !path.ends_with(".so") && !path.ends_with(".dylib") {
        path.push_str(".so");
    }
    let c = resource::cstring(&path);
    let h = sys::dlopen(c.as_ptr(), sys::RTLD_NOW);
    if h.is_null() {
        if let Some(f) = err_handler {
            let msg = CString::new(sys::last_dl_error()).unwrap_or_default();
            f(err_arg, msg.as_ptr());
        }
    }
    h
}
#[cfg(not(target_arch = "wasm32"))]
#[no_mangle]
pub unsafe extern "C" fn enif_dlsym(
    handle: *mut c_void,
    symbol: *const c_char,
    err_handler: DlErrHandler,
    err_arg: *mut c_void,
) -> *mut c_void {
    let p = sys::dlsym(handle, symbol);
    if p.is_null() {
        if let Some(f) = err_handler {
            let msg = CString::new(sys::last_dl_error()).unwrap_or_default();
            f(err_arg, msg.as_ptr());
        }
    }
    p
}

#[cfg(target_arch = "wasm32")]
unsafe fn no_dynamic_library(handler: DlErrHandler, arg: *mut c_void) -> *mut c_void {
    if let Some(handler) = handler {
        handler(arg, c"dynamic NIF libraries are unavailable on Wasm; link statically".as_ptr());
    }
    core::ptr::null_mut()
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub unsafe extern "C" fn enif_dlopen(
    _: *const c_char,
    handler: DlErrHandler,
    arg: *mut c_void,
) -> *mut c_void {
    no_dynamic_library(handler, arg)
}

#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub unsafe extern "C" fn enif_dlsym(
    _: *mut c_void,
    _: *const c_char,
    handler: DlErrHandler,
    arg: *mut c_void,
) -> *mut c_void {
    no_dynamic_library(handler, arg)
}

#[no_mangle]
pub unsafe extern "C" fn enif_set_option(env: *mut ErlNifEnv, opt: c_int, mut args: ...) -> c_int {
    let Some(e) = env_mut(env) else {
        return sys::EINVAL;
    };
    if e.kind != EnvKind::Load {
        return sys::EINVAL;
    }
    let Some(m) = e.module() else {
        return sys::EINVAL;
    };
    match opt {
        ERL_NIF_OPT_DELAY_HALT => {
            m.delay_halt.store(true, Ordering::Release);
            0
        }
        ERL_NIF_OPT_ON_HALT | ERL_NIF_OPT_ON_UNLOAD_THREAD => {
            let p = args.next_arg::<usize>();
            let cb: Option<unsafe extern "C" fn(*mut c_void)> = if p == 0 {
                None
            } else {
                Some(core::mem::transmute::<
                    usize,
                    unsafe extern "C" fn(*mut c_void),
                >(p))
            };
            let slot = if opt == ERL_NIF_OPT_ON_HALT {
                &m.on_halt
            } else {
                &m.on_unload_thread
            };
            *slot.lock().unwrap_or_else(|e| e.into_inner()) = cb;
            0
        }
        _ => sys::EINVAL,
    }
}

/// Builds a heap-independent copy (helper for Rust callers).
pub fn heap_copy(term: Term, dst: &mut Heap) -> Term {
    heap::copy_term(term, dst)
}
