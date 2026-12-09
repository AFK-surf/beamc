//! `#[repr(C)]` mirrors of the OTP 29 `erl_nif.h` public structures (NIF API 2.18).
//!
//! Every layout here is checked against `crates/beamrt/include/erl_nif.h` by the
//! dynamic `.so` end-to-end test, which compiles a real C NIF against that header
//! (and, when present, against the stock OTP 29 header) and loads it through
//! [`crate::nif::load_nif_dynamic`].

use core::ffi::{c_char, c_int, c_uint, c_void};

/// `ERL_NIF_TERM` — a fixed 64-bit word holding a tagged `Eterm`.
pub type ErlNifTerm = u64;

pub const ERL_NIF_MAJOR_VERSION: c_int = 2;
pub const ERL_NIF_MINOR_VERSION: c_int = 18;
pub const ERL_NIF_MIN_REQUIRED_MAJOR_VERSION_ON_LOAD: c_int = 2;
pub const ERL_NIF_VM_VARIANT: &str = "beam.vanilla";
pub const ERL_NIF_MIN_ERTS_VERSION: &str = "erts-14.0";

pub const ERL_NIF_DIRTY_JOB_CPU_BOUND: c_uint = 1;
pub const ERL_NIF_DIRTY_JOB_IO_BOUND: c_uint = 2;

pub const ERL_NIF_THR_UNDEFINED: c_int = 0;
pub const ERL_NIF_THR_NORMAL_SCHEDULER: c_int = 1;
pub const ERL_NIF_THR_DIRTY_CPU_SCHEDULER: c_int = 2;
pub const ERL_NIF_THR_DIRTY_IO_SCHEDULER: c_int = 3;

pub const ERL_NIF_RT_CREATE: c_int = 1;
pub const ERL_NIF_RT_TAKEOVER: c_int = 2;

pub const ERL_NIF_LATIN1: c_int = 1;
pub const ERL_NIF_UTF8: c_int = 2;

pub const ERL_NIF_SEC: c_int = 0;
pub const ERL_NIF_MSEC: c_int = 1;
pub const ERL_NIF_USEC: c_int = 2;
pub const ERL_NIF_NSEC: c_int = 3;
pub const ERL_NIF_TIME_ERROR: i64 = i64::MIN;

pub const ERL_NIF_SELECT_READ: c_int = 1 << 0;
pub const ERL_NIF_SELECT_WRITE: c_int = 1 << 1;
pub const ERL_NIF_SELECT_STOP: c_int = 1 << 2;
pub const ERL_NIF_SELECT_CANCEL: c_int = 1 << 3;
pub const ERL_NIF_SELECT_CUSTOM_MSG: c_int = 1 << 4;
pub const ERL_NIF_SELECT_ERROR: c_int = 1 << 5;

pub const ERL_NIF_SELECT_STOP_CALLED: c_int = 1 << 0;
pub const ERL_NIF_SELECT_STOP_SCHEDULED: c_int = 1 << 1;
pub const ERL_NIF_SELECT_INVALID_EVENT: c_int = 1 << 2;
pub const ERL_NIF_SELECT_FAILED: c_int = 1 << 3;
pub const ERL_NIF_SELECT_READ_CANCELLED: c_int = 1 << 4;
pub const ERL_NIF_SELECT_WRITE_CANCELLED: c_int = 1 << 5;
pub const ERL_NIF_SELECT_ERROR_CANCELLED: c_int = 1 << 6;
pub const ERL_NIF_SELECT_NOTSUP: c_int = 1 << 7;

pub const ERL_NIF_MAP_ITERATOR_FIRST: c_int = 1;
pub const ERL_NIF_MAP_ITERATOR_LAST: c_int = 2;

pub const ERL_NIF_UNIQUE_POSITIVE: c_int = 1 << 0;
pub const ERL_NIF_UNIQUE_MONOTONIC: c_int = 1 << 1;

pub const ERL_NIF_BIN2TERM_SAFE: c_uint = 0x2000_0000;

pub const ERL_NIF_INTERNAL_HASH: c_int = 1;
pub const ERL_NIF_PHASH2: c_int = 2;

pub const ERL_NIF_TERM_TYPE_ATOM: c_int = 1;
pub const ERL_NIF_TERM_TYPE_BITSTRING: c_int = 2;
pub const ERL_NIF_TERM_TYPE_FLOAT: c_int = 3;
pub const ERL_NIF_TERM_TYPE_FUN: c_int = 4;
pub const ERL_NIF_TERM_TYPE_INTEGER: c_int = 5;
pub const ERL_NIF_TERM_TYPE_LIST: c_int = 6;
pub const ERL_NIF_TERM_TYPE_MAP: c_int = 7;
pub const ERL_NIF_TERM_TYPE_PID: c_int = 8;
pub const ERL_NIF_TERM_TYPE_PORT: c_int = 9;
pub const ERL_NIF_TERM_TYPE_REFERENCE: c_int = 10;
pub const ERL_NIF_TERM_TYPE_TUPLE: c_int = 11;

pub const ERL_NIF_OPT_DELAY_HALT: c_int = 1;
pub const ERL_NIF_OPT_ON_HALT: c_int = 2;
pub const ERL_NIF_OPT_ON_UNLOAD_THREAD: c_int = 3;

pub const ERL_NIF_IOVEC_SIZE: usize = 16;

/// Opaque NIF environment (defined in [`crate::nif::env`]).
pub use super::env::ErlNifEnv;

pub type NifFptr =
    unsafe extern "C" fn(env: *mut ErlNifEnv, argc: c_int, argv: *const ErlNifTerm) -> ErlNifTerm;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct ErlNifFunc {
    pub name: *const c_char,
    pub arity: c_uint,
    pub fptr: Option<NifFptr>,
    pub flags: c_uint,
}

pub type LoadFn = unsafe extern "C" fn(
    env: *mut ErlNifEnv,
    priv_data: *mut *mut c_void,
    load_info: ErlNifTerm,
) -> c_int;
pub type UpgradeFn = unsafe extern "C" fn(
    env: *mut ErlNifEnv,
    priv_data: *mut *mut c_void,
    old_priv_data: *mut *mut c_void,
    load_info: ErlNifTerm,
) -> c_int;
pub type UnloadFn = unsafe extern "C" fn(env: *mut ErlNifEnv, priv_data: *mut c_void);

#[repr(C)]
pub struct ErlNifEntry {
    pub major: c_int,
    pub minor: c_int,
    pub name: *const c_char,
    pub num_of_funcs: c_int,
    pub funcs: *mut ErlNifFunc,
    pub load: Option<LoadFn>,
    pub reload: Option<LoadFn>,
    pub upgrade: Option<UpgradeFn>,
    pub unload: Option<UnloadFn>,
    /// Added in 2.1.
    pub vm_variant: *const c_char,
    /// Added in 2.7.
    pub options: c_uint,
    /// Added in 2.12.
    pub sizeof_erl_nif_resource_type_init: usize,
    /// Added in 2.14.
    pub min_erts: *const c_char,
}

// SAFETY: an `ErlNifEntry` is an immutable static table exported by the NIF library.
unsafe impl Sync for ErlNifEntry {}
unsafe impl Send for ErlNifEntry {}
unsafe impl Sync for ErlNifFunc {}
unsafe impl Send for ErlNifFunc {}

#[repr(C)]
pub struct ErlNifBinary {
    pub size: usize,
    pub data: *mut u8,
    /// Internal: owning `BinBlob*` (or null for inspected binaries).
    pub ref_bin: *mut c_void,
    // C reserves two pointer-sized words here. On a 32-bit host we use both
    // words to store a term, with the low word first.
    pub spare: [usize; 2],
}

impl ErlNifBinary {
    pub(super) fn set_source(&mut self, term: ErlNifTerm) {
        #[cfg(target_pointer_width = "64")]
        { self.spare = [term as usize, 0]; }
        #[cfg(target_pointer_width = "32")]
        { self.spare = [term as usize, (term >> 32) as usize]; }
    }

    pub(super) fn source(&self) -> ErlNifTerm {
        #[cfg(target_pointer_width = "64")]
        { self.spare[0] as ErlNifTerm }
        #[cfg(target_pointer_width = "32")]
        { self.spare[0] as ErlNifTerm | ((self.spare[1] as ErlNifTerm) << 32) }
    }
}

pub type ErlNifEvent = c_int;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErlNifPid {
    pub pid: ErlNifTerm,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErlNifPort {
    pub port_id: ErlNifTerm,
}

/// Opaque NIF monitor storage, matching the bundled C header on both targets.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct ErlNifMonitor {
    pub data: [u8; 32],
}

pub type ErlNifResourceDtor = unsafe extern "C" fn(env: *mut ErlNifEnv, obj: *mut c_void);
pub type ErlNifResourceStop = unsafe extern "C" fn(
    env: *mut ErlNifEnv,
    obj: *mut c_void,
    event: ErlNifEvent,
    is_direct_call: c_int,
);
pub type ErlNifResourceDown = unsafe extern "C" fn(
    env: *mut ErlNifEnv,
    obj: *mut c_void,
    pid: *mut ErlNifPid,
    mon: *mut ErlNifMonitor,
);
pub type ErlNifResourceDynCall =
    unsafe extern "C" fn(env: *mut ErlNifEnv, obj: *mut c_void, call_data: *mut c_void);

#[repr(C)]
#[derive(Clone, Copy)]
pub struct ErlNifResourceTypeInit {
    pub dtor: Option<ErlNifResourceDtor>,
    pub stop: Option<ErlNifResourceStop>,
    pub down: Option<ErlNifResourceDown>,
    pub members: c_int,
    pub dyncall: Option<ErlNifResourceDynCall>,
}

#[repr(C)]
pub struct ErlNifSysInfo {
    pub driver_major_version: c_int,
    pub driver_minor_version: c_int,
    pub erts_version: *mut c_char,
    pub otp_release: *mut c_char,
    pub thread_support: c_int,
    pub smp_support: c_int,
    pub async_threads: c_int,
    pub scheduler_threads: c_int,
    pub nif_major_version: c_int,
    pub nif_minor_version: c_int,
    pub dirty_scheduler_support: c_int,
}

#[repr(C)]
pub struct ErlNifThreadOpts {
    pub suggested_stack_size: c_int,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct ErlNifMapIteratorFlat {
    pub ks: *mut ErlNifTerm,
    pub vs: *mut ErlNifTerm,
}

#[repr(C)]
pub struct ErlNifMapIterator {
    pub map: ErlNifTerm,
    pub size: ErlNifTerm,
    pub idx: ErlNifTerm,
    pub u: ErlNifMapIteratorFlat,
    pub spare: [*mut c_void; 2],
}

/// `SysIOVec` == `struct iovec` on Unix.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct SysIOVec {
    pub iov_base: *mut c_char,
    pub iov_len: usize,
}

#[repr(C)]
pub struct ErlNifIOVec {
    pub iovcnt: c_int,
    pub size: usize,
    pub iov: *mut SysIOVec,
    pub ref_bins: *mut *mut c_void,
    pub flags: c_int,
    pub small_iov: [SysIOVec; ERL_NIF_IOVEC_SIZE],
    pub small_ref_bin: [*mut c_void; ERL_NIF_IOVEC_SIZE],
}

#[cfg(test)]
mod layout_tests {
    use super::*;
    use core::mem::{offset_of, size_of};

    #[cfg(target_pointer_width = "32")]
    #[test]
    fn ilp32_layouts_keep_64_bit_terms() {
        assert_eq!(size_of::<ErlNifTerm>(), 8);
        assert_eq!(size_of::<ErlNifFunc>(), 16);
        assert_eq!(offset_of!(ErlNifFunc, fptr), 8);
        assert_eq!(offset_of!(ErlNifFunc, flags), 12);
        assert_eq!(size_of::<ErlNifEntry>(), 52);
        assert_eq!(offset_of!(ErlNifEntry, funcs), 16);
        assert_eq!(offset_of!(ErlNifEntry, vm_variant), 36);
        assert_eq!(offset_of!(ErlNifEntry, options), 40);
        assert_eq!(offset_of!(ErlNifEntry, sizeof_erl_nif_resource_type_init), 44);
        assert_eq!(offset_of!(ErlNifEntry, min_erts), 48);
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn lp64_layouts_match_otp29_header() {
        assert_eq!(size_of::<ErlNifFunc>(), 32);
        assert_eq!(offset_of!(ErlNifFunc, fptr), 16);
        assert_eq!(offset_of!(ErlNifFunc, flags), 24);
        assert_eq!(size_of::<ErlNifEntry>(), 96);
        assert_eq!(offset_of!(ErlNifEntry, funcs), 24);
        assert_eq!(offset_of!(ErlNifEntry, vm_variant), 64);
        assert_eq!(offset_of!(ErlNifEntry, options), 72);
        assert_eq!(
            offset_of!(ErlNifEntry, sizeof_erl_nif_resource_type_init),
            80
        );
        assert_eq!(offset_of!(ErlNifEntry, min_erts), 88);
        assert_eq!(size_of::<ErlNifBinary>(), 40);
        assert_eq!(size_of::<ErlNifResourceTypeInit>(), 40);
        assert_eq!(size_of::<ErlNifMonitor>(), 32);
        assert_eq!(size_of::<ErlNifMapIterator>(), 56);
        assert_eq!(size_of::<ErlNifSysInfo>(), 56);
        assert_eq!(offset_of!(ErlNifIOVec, small_iov), 40);
        assert_eq!(size_of::<ErlNifIOVec>(), 40 + 16 * 16 + 16 * 8);
    }
}
