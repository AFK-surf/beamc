//! `enif_{,v}{s,f}printf`: C `printf` formatting plus the ERTS `%T` term
//! conversion. Hosted builds delegate standard conversions to C `snprintf`.

#![allow(clippy::missing_safety_doc)]

use super::ffi::ErlNifTerm;
use super::heap;
#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
use super::sys;
use core::ffi::{c_char, c_int, c_void, CStr, VaList};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Len {
    None,
    Hh,
    H,
    L,
    Ll,
    BigL,
    Size,
}

/// Formats `fmt` consuming arguments from `args`.
///
/// # Safety
/// `args` must match the conversions in `fmt`, as for C `vsnprintf`.
pub unsafe fn format(fmt: &[u8], args: &mut VaList<'_>) -> Vec<u8> {
    let mut out = Vec::with_capacity(fmt.len() + 16);
    let mut i = 0;
    while i < fmt.len() {
        let c = fmt[i];
        if c != b'%' {
            out.push(c);
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        if i < fmt.len() && fmt[i] == b'%' {
            out.push(b'%');
            i += 1;
            continue;
        }
        let mut spec: Vec<u8> = vec![b'%'];
        while i < fmt.len() && b"-+ #0'".contains(&fmt[i]) {
            spec.push(fmt[i]);
            i += 1;
        }
        if i < fmt.len() && fmt[i] == b'*' {
            let w = args.next_arg::<c_int>();
            spec.extend_from_slice(w.to_string().as_bytes());
            i += 1;
        } else {
            while i < fmt.len() && fmt[i].is_ascii_digit() {
                spec.push(fmt[i]);
                i += 1;
            }
        }
        if i < fmt.len() && fmt[i] == b'.' {
            spec.push(b'.');
            i += 1;
            if i < fmt.len() && fmt[i] == b'*' {
                let p = args.next_arg::<c_int>();
                spec.extend_from_slice(p.max(0).to_string().as_bytes());
                i += 1;
            } else {
                while i < fmt.len() && fmt[i].is_ascii_digit() {
                    spec.push(fmt[i]);
                    i += 1;
                }
            }
        }
        let mut len = Len::None;
        while i < fmt.len() {
            match fmt[i] {
                b'h' => len = if len == Len::H { Len::Hh } else { Len::H },
                b'l' => len = if len == Len::L { Len::Ll } else { Len::L },
                b'q' => len = Len::Ll,
                b'L' => len = Len::BigL,
                b'j' => len = Len::Ll,
                b'z' | b't' => len = Len::Size,
                _ => break,
            }
            i += 1;
        }
        if i >= fmt.len() {
            out.extend_from_slice(&fmt[start..]);
            break;
        }
        let conv = fmt[i];
        i += 1;
        match conv {
            b'T' => {
                let t = args.next_arg::<ErlNifTerm>();
                out.extend_from_slice(heap::format_term(t).as_bytes());
            }
            b'd' | b'i' => {
                let wide = len == Len::Ll
                    || (len == Len::L && size_of::<core::ffi::c_long>() == 8)
                    || (len == Len::Size && usize::BITS == 64);
                spec.extend_from_slice(if wide { b"lld" } else { b"d" });
                if wide {
                    emit(&mut out, &spec, Arg::I64(args.next_arg::<i64>()));
                } else {
                    let v = args.next_arg::<c_int>();
                    let v = match len {
                        Len::Hh => v as i8 as c_int,
                        Len::H => v as i16 as c_int,
                        _ => v,
                    };
                    emit(&mut out, &spec, Arg::I32(v));
                }
            }
            b'u' | b'o' | b'x' | b'X' => {
                let wide = len == Len::Ll
                    || (len == Len::L && size_of::<core::ffi::c_long>() == 8)
                    || (len == Len::Size && usize::BITS == 64);
                if wide {
                    spec.extend_from_slice(b"ll");
                }
                spec.push(conv);
                if wide {
                    emit(&mut out, &spec, Arg::U64(args.next_arg::<u64>()));
                } else {
                    let v = args.next_arg::<u32>();
                    let v = match len {
                        Len::Hh => v as u8 as u32,
                        Len::H => v as u16 as u32,
                        _ => v,
                    };
                    emit(&mut out, &spec, Arg::U32(v));
                }
            }
            b'c' => {
                spec.push(b'c');
                emit(&mut out, &spec, Arg::I32(args.next_arg::<c_int>()));
            }
            b'e' | b'E' | b'f' | b'F' | b'g' | b'G' | b'a' | b'A' => {
                if len == Len::BigL {
                    // `long double` varargs are not representable; render a marker.
                    out.extend_from_slice(b"<long double>");
                    continue;
                }
                spec.push(conv);
                emit(&mut out, &spec, Arg::F64(args.next_arg::<f64>()));
            }
            b's' => {
                spec.push(b's');
                let p = args.next_arg::<*const c_char>();
                if p.is_null() {
                    out.extend_from_slice(b"(null)");
                } else {
                    emit(&mut out, &spec, Arg::Ptr(p as *const c_void));
                }
            }
            b'p' => {
                spec.push(b'p');
                emit(&mut out, &spec, Arg::Ptr(args.next_arg::<*const c_void>()));
            }
            b'n' => {
                let _ = args.next_arg::<*mut c_void>();
            }
            _ => out.extend_from_slice(&fmt[start..i]),
        }
    }
    out
}

enum Arg {
    I32(c_int),
    U32(u32),
    I64(i64),
    U64(u64),
    F64(f64),
    Ptr(*const c_void),
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
unsafe fn emit(out: &mut Vec<u8>, spec: &[u8], arg: Arg) {
    let mut cspec = spec.to_vec();
    cspec.push(0);
    let f = cspec.as_ptr() as *const c_char;
    let call = |buf: *mut c_char, n: usize| -> c_int {
        match arg {
            Arg::I32(v) => sys::snprintf(buf, n, f, v),
            Arg::U32(v) => sys::snprintf(buf, n, f, v),
            Arg::I64(v) => sys::snprintf(buf, n, f, v),
            Arg::U64(v) => sys::snprintf(buf, n, f, v),
            Arg::F64(v) => sys::snprintf(buf, n, f, v),
            Arg::Ptr(v) => sys::snprintf(buf, n, f, v),
        }
    };
    let need = call(core::ptr::null_mut(), 0);
    if need <= 0 {
        return;
    }
    let mut buf = vec![0u8; need as usize + 1];
    call(buf.as_mut_ptr() as *mut c_char, buf.len());
    out.extend_from_slice(&buf[..need as usize]);
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
#[path = "printf/wasm.rs"]
mod wasm;
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
use wasm::emit;

unsafe fn write_buf(buffer: *mut c_char, size: usize, data: &[u8]) -> c_int {
    if size > 0 && !buffer.is_null() {
        let n = data.len().min(size - 1);
        core::ptr::copy_nonoverlapping(data.as_ptr(), buffer.cast::<u8>(), n);
        *buffer.add(n) = 0;
    }
    data.len() as c_int
}

#[no_mangle]
pub unsafe extern "C" fn enif_vsnprintf(
    buffer: *mut c_char,
    size: usize,
    fmt: *const c_char,
    mut ap: VaList,
) -> c_int {
    let data = format(CStr::from_ptr(fmt).to_bytes(), &mut ap);
    write_buf(buffer, size, &data)
}

#[no_mangle]
pub unsafe extern "C" fn enif_snprintf(
    buffer: *mut c_char,
    size: usize,
    fmt: *const c_char,
    mut args: ...
) -> c_int {
    let data = format(CStr::from_ptr(fmt).to_bytes(), &mut args);
    write_buf(buffer, size, &data)
}

#[no_mangle]
pub unsafe extern "C" fn enif_vfprintf(
    filep: *mut c_void,
    fmt: *const c_char,
    mut ap: VaList,
) -> c_int {
    let data = format(CStr::from_ptr(fmt).to_bytes(), &mut ap);
    write_file(filep, &data)
}

#[no_mangle]
pub unsafe extern "C" fn enif_fprintf(
    filep: *mut c_void,
    fmt: *const c_char,
    mut args: ...
) -> c_int {
    let data = format(CStr::from_ptr(fmt).to_bytes(), &mut args);
    write_file(filep, &data)
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
unsafe fn write_file(filep: *mut c_void, data: &[u8]) -> c_int {
    sys::fwrite(data.as_ptr().cast(), 1, data.len(), filep);
    data.len() as c_int
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
unsafe fn write_file(_: *mut c_void, _: &[u8]) -> c_int {
    // The reactor has no libc FILE streams. Buffer formatting remains available.
    -1
}
