//! Stackless Wasm process driver and single-threaded host interface.

pub(crate) mod schedule;

use crate::exports::{self, BootAction};
use crate::heap::{self, OwnedTerm};
use crate::process::{from_ctx, Entry, ProcessCtx, Y_EXIT, Y_NONE};
use crate::{scheduler, stdio, Eterm};
use beamc_wasm_abi::{
    FrameHeader, BLOCK, EXEC_RETURNED, EXEC_SUSPENDED, HOST_ERROR, HOST_OK, HOST_REENTRANT,
    SITE_FLAG_TAIL, SITE_NONE, SITE_ROOT, STEP_ERROR, STRESS_GC, STRESS_REDS, STRESS_STACK,
};
use core::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, Ordering};

type XEntry = unsafe extern "C" fn(*mut ProcessCtx, u32) -> i32;
type Continuation = unsafe extern "C" fn(*mut ProcessCtx, u32, u64) -> i32;
pub(crate) type Resume = extern "C" fn(*mut ProcessCtx, u64, u64, u64) -> u64;

#[derive(Default)]
pub(crate) struct Execution {
    in_compiled_call: bool,
    pub(crate) resume_resolver: bool,
    pub(crate) resume_helper: usize,
    pub(crate) reserve: usize,
}

impl Execution {
    pub(crate) fn reset(&mut self) {
        *self = Self {
            reserve: self.reserve,
            ..Self::default()
        };
    }
}

/// Code addresses are indices into the linker-populated funcref table.
pub(crate) unsafe fn call_entry(ctx: *mut ProcessCtx, sp: u32, entry: usize) -> i32 {
    assert_ne!(entry, 0, "missing Wasm x-entry");
    let code = unsafe { core::mem::transmute::<usize, XEntry>(entry) };
    unsafe { code(ctx, sp) }
}

pub(crate) unsafe fn continue_term(ctx: *mut ProcessCtx, sp: u32, value: u64) -> i32 {
    let index = unsafe { (*(sp as *const FrameHeader)).continuation };
    assert_ne!(index, 0, "missing Wasm term continuation");
    let code = unsafe { core::mem::transmute::<usize, Continuation>(index as usize) };
    unsafe { code(ctx, sp, value) }
}

pub(crate) unsafe fn resolve_entry(ctx: *mut ProcessCtx, sp: u32, result: u64) -> i32 {
    match result {
        BLOCK => EXEC_SUSPENDED,
        0 => unsafe { continue_term(ctx, sp, Eterm::THE_NON_VALUE.0) },
        entry => unsafe { call_entry(ctx, sp, entry as usize) },
    }
}

/// A helper can suspend while direct frames still need to materialize in
/// their chunks. Only normal returns and the driver may retire those chunks.
pub(crate) unsafe fn check_block(ctx: *mut ProcessCtx, helper: impl FnOnce() -> u64) -> u64 {
    let retired = |ctx| {
        unsafe { from_ctx(ctx) }
            .stack
            .as_ref()
            .map(|s| s.retired_chunks())
    };
    let before = retired(ctx);
    let result = helper();
    if result == BLOCK {
        assert_eq!(
            retired(ctx),
            before,
            "a blocking Wasm helper retired a stack chunk"
        );
    }
    result
}

pub(crate) unsafe fn save_resume(
    ctx: *mut ProcessCtx,
    resume: Resume,
    helper: usize,
    args: [u64; 3],
    resolver: bool,
) {
    let p = unsafe { from_ctx(ctx) };
    p.set_resume_fn(resume as *const () as usize);
    p.resume_args = args;
    p.wasm.resume_resolver = resolver;
    p.wasm.resume_helper = helper;
}

extern "C" fn root_return(ctx: *mut ProcessCtx, _sp: u32, value: u64) -> i32 {
    let p = unsafe { from_ctx(ctx) };
    p.return_marks = None;
    p.ret_val = value;
    p.ctx.set_saved_sp(0);
    p.ctx.set_saved_pc(SITE_NONE as usize);
    EXEC_RETURNED
}

unsafe fn start_compiled(ctx: *mut ProcessCtx, entry: usize) -> i32 {
    let p = unsafe { from_ctx(ctx) };
    if p.stack.is_none() {
        p.stack = Some(crate::wasm_stack::Stack::new(p.wasm.reserve));
    }
    let sp = crate::wasm_stack::bind_root(p, root_return as *const () as u32);
    debug_assert!(p.ctx.stack_limit() as u32 <= sp);
    p.ctx.set_saved_pc(SITE_ROOT as usize);
    p.ctx.set_saved_sp(sp as usize);
    p.wasm.in_compiled_call = true;
    unsafe { call_entry(ctx, sp, entry) }
}

unsafe fn resume_compiled(ctx: *mut ProcessCtx) -> i32 {
    let p = unsafe { from_ctx(ctx) };
    if let Some(marks) = &mut p.return_marks {
        if let Some(ret) = marks.pending.take() {
            type Restore = unsafe extern "C" fn(*mut ProcessCtx, u32, *const u64) -> i32;
            let restore = unsafe { core::mem::transmute::<usize, Restore>(ret.resume as usize) };
            let results = marks.results.as_ptr();
            let sp = p.ctx.saved_sp() as u32;
            // The typed adapter loads every value before calling the
            // continuation, which may itself suspend on the next mark.
            return unsafe { restore(ctx, sp, results) };
        }
    }
    let [a, b, c] = p.resume_args;
    let resume = p.resume_fn();
    let result = if resume == 0 {
        0
    } else {
        let resume = unsafe { core::mem::transmute::<usize, Resume>(resume) };
        unsafe { check_block(ctx, || resume(ctx, a, b, c)) }
    };
    if result == BLOCK {
        return EXEC_SUSPENDED;
    }
    let p = unsafe { from_ctx(ctx) };
    p.set_resume_fn(0);
    p.resume_args = [0; 3];
    p.wasm.resume_helper = 0;
    let resolver = core::mem::take(&mut p.wasm.resume_resolver);
    let mut sp = p.ctx.saved_sp() as u32;
    let site = p.ctx.saved_pc() as u32;
    if let Some(site) = crate::program::site_desc(site as usize) {
        if site.flags.contains(SITE_FLAG_TAIL) {
            sp = crate::wasm_stack::pop_frame(p, sp, site.frame_bytes);
        }
    }
    if resolver {
        unsafe { resolve_entry(ctx, sp, result) }
    } else {
        unsafe { continue_term(ctx, sp, result) }
    }
}

/// Runs a single process slice. Only the process and its linear-memory BEAM
/// frames survive suspension. Root boot and I/O state can start subsequent calls.
pub(crate) unsafe fn run_slice(ctx: *mut ProcessCtx) {
    let mut status = None;
    if unsafe { from_ctx(ctx) }.wasm.in_compiled_call {
        status = Some(unsafe { resume_compiled(ctx) });
    }
    let mut root_value = None;
    loop {
        let p = unsafe { from_ctx(ctx) };
        match status.take() {
            Some(EXEC_SUSPENDED) => {
                assert_ne!(
                    p.yield_reason, Y_NONE,
                    "Wasm suspended without a yield reason"
                );
                // Direct callers preserve the deepest frame and linked
                // chunks needed by the next Scheme S slice.
                let sp = p.ctx.saved_sp();
                assert!(
                    p.stack
                        .as_ref()
                        .is_some_and(|stack| stack.contains_frame(sp)),
                    "Wasm suspended without a live stack frame"
                );
                return;
            }
            Some(EXEC_RETURNED) => {
                p.wasm.in_compiled_call = false;
                root_value = Some(p.ret_val);
            }
            Some(other) => panic!("invalid Wasm execution status {other}"),
            None => {}
        }
        let next = match &mut p.entry {
            Entry::Compiled(entry) if root_value.is_none() => Some(*entry),
            Entry::Compiled(_) => {
                p.yield_reason = Y_EXIT;
                return;
            }
            Entry::Boot(state) => {
                let mut boot = state.take().expect("boot state");
                let action = boot.advance(p, root_value.take().unwrap_or(Eterm::OK.0));
                p.entry = Entry::Boot(Some(boot));
                match action {
                    BootAction::Call(entry) => Some(entry),
                    BootAction::Return(value) => {
                        p.ret_val = value;
                        p.yield_reason = Y_EXIT;
                        return;
                    }
                }
            }
            Entry::UserIo(_) => stdio::wasm_user_step(p, root_value.take()),
            Entry::Scope(_) => {
                crate::scope::step(p);
                return;
            }
            Entry::Rust(_) => unreachable!("Wasm processes use explicit root state"),
        };
        if let Some(entry) = next {
            status = Some(unsafe { start_compiled(ctx, entry) });
        } else {
            return;
        }
    }
}

thread_local! {
    static ENTERED: Cell<bool> = const { Cell::new(false) };
    pub(crate) static STEP_REDS: Cell<u64> = const { Cell::new(0) };
    static INITIALIZED: Cell<bool> = const { Cell::new(false) };
    static INIT_PID: Cell<u64> = const { Cell::new(0) };
    static EXIT: Cell<Option<i32>> = const { Cell::new(None) };
    static BUFFERS: RefCell<BTreeMap<usize, HostBuffer>> = const { RefCell::new(BTreeMap::new()) };
}

struct Entered;

impl Entered {
    fn acquire() -> Option<Self> {
        if ENTERED.replace(true) {
            None
        } else {
            Some(Self)
        }
    }
}

impl Drop for Entered {
    fn drop(&mut self) {
        ENTERED.set(false);
    }
}

/// A Wasm instance has one scheduler and one host-controlled stress word.
#[no_mangle]
static beamrt_wasm_stress_flags: AtomicU32 = AtomicU32::new(0);

pub(crate) fn stress_active() -> bool {
    beamrt_wasm_stress_flags.load(Ordering::Relaxed) != 0
}

pub(crate) fn stress_gc() -> bool {
    beamrt_wasm_stress_flags.load(Ordering::Relaxed) & STRESS_GC != 0
}

pub(crate) fn stress_reds() -> bool {
    beamrt_wasm_stress_flags.load(Ordering::Relaxed) & STRESS_REDS != 0
}

pub(crate) fn stress_stack() -> bool {
    beamrt_wasm_stress_flags.load(Ordering::Relaxed) & STRESS_STACK != 0
}

pub(crate) fn exit_status() -> Option<i32> {
    EXIT.get()
}

pub(crate) fn request_halt(code: i32) {
    EXIT.set(Some(code));
}

pub(crate) fn process_exited(pid: u64, reason: Eterm) {
    if pid == INIT_PID.get() && reason != Eterm::NORMAL && exit_status().is_none() {
        let text = format!("beamrt: init process exited: {reason}\n");
        let _ = crate::sys::fd::write_fd_all(2, text.as_bytes());
        request_halt(1);
    }
}

unsafe fn init(
    argc: i32,
    argv: *const *const core::ffi::c_char,
    desc: *const crate::program::ProgramDesc,
) -> i32 {
    if desc.is_null() || INITIALIZED.replace(true) {
        return HOST_ERROR;
    }
    match unsafe { exports::initialize_program(argc, argv, desc) } {
        Ok(program) => {
            let pid = scheduler::spawn_boot(exports::Boot::new(program));
            INIT_PID.set(pid.pid_id());
            HOST_OK
        }
        Err(status) => {
            request_halt(status);
            status
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn beamrt_wasm_init(desc: *const crate::program::ProgramDesc) -> i32 {
    unsafe { beamrt_wasm_init_argv(desc, 0, core::ptr::null()) }
}

/// Initializes a reactor with the same arguments as the WASI command entry.
/// The runtime copies the strings before returning. `argv[0]` is the program name.
///
/// # Safety
/// `desc` must identify the linked program descriptor. For a positive `argc`,
/// `argv` must point to `argc` pointers to readable NUL-terminated strings.
#[no_mangle]
pub unsafe extern "C" fn beamrt_wasm_init_argv(
    desc: *const crate::program::ProgramDesc,
    argc: i32,
    argv: *const *const core::ffi::c_char,
) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    if argc < 0 || (argc > 0 && argv.is_null()) {
        return HOST_ERROR;
    }
    unsafe { init(argc, argv, desc) }
}

#[no_mangle]
pub extern "C" fn beamrt_wasm_step(now_ms: u64, budget_reds: u64) -> u64 {
    let Some(_guard) = Entered::acquire() else {
        return STEP_ERROR;
    };
    if !INITIALIZED.get() {
        return STEP_ERROR;
    }
    // The host renews its per-step budget between steps: the ports that answered
    // `HOST_BUSY` send what they queued first.
    #[cfg(not(target_os = "wasi"))]
    if exit_status().is_none() {
        crate::port::host_ports_new_step();
    }
    // Direct frames carry a signed 32-bit reductions lane.
    STEP_REDS.set(0);
    let result = scheduler::step(now_ms, budget_reds.min(i32::MAX as u64));
    if let Some(code) = result.exit_code() {
        request_halt(code);
    }
    result.to_bits()
}

#[no_mangle]
pub extern "C" fn beamrt_wasm_exit_code() -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    exit_status().unwrap_or(0)
}

#[no_mangle]
pub extern "C" fn beamrt_wasm_set_stress(flags: u32) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    if flags & !(STRESS_GC | STRESS_REDS | STRESS_STACK) != 0 {
        return HOST_ERROR;
    }
    beamrt_wasm_stress_flags.store(flags, Ordering::Relaxed);
    HOST_OK
}

/// Reductions spent by the most recent step, including the full final
/// turn, even when it exhausted the host's allowance.
#[no_mangle]
pub extern "C" fn beamrt_wasm_last_step_reds() -> u64 {
    STEP_REDS.get()
}

/// `beamrt_wasm_set_schedule_seed(seed)`: see [`schedule`].
#[no_mangle]
pub extern "C" fn beamrt_wasm_set_schedule_seed(seed: u64) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    schedule::set_seed(seed);
    HOST_OK
}

/// `beamrt_wasm_socket_ready(fd, events)`: a socket the runtime watches (`socket_watch`) is
/// ready. The next step runs the driver.
#[cfg(not(target_os = "wasi"))]
#[no_mangle]
pub extern "C" fn beamrt_wasm_socket_ready(fd: i32, events: i32) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    if !INITIALIZED.get() || exit_status().is_some() {
        return HOST_ERROR;
    }
    crate::io_poller::host_ready(fd, events);
    HOST_OK
}

/// A buffer `beamrt_wasm_alloc` handed to the host: `len` bytes asked for, in a zeroed system
/// allocation of `layout` (at least one byte).
struct HostBuffer {
    ptr: *mut u8,
    layout: core::alloc::Layout,
    len: usize,
}

impl Drop for HostBuffer {
    fn drop(&mut self) {
        // The buffer registry owns this allocation until a successful free.
        unsafe { std::alloc::GlobalAlloc::dealloc(&std::alloc::System, self.ptr, self.layout) }
    }
}

/// `beamrt_wasm_alloc(len)`: a zeroed buffer of `len` bytes for the host, or 0 when the memory
/// is not there (or the size cannot be represented). The buffer comes from the system allocator,
/// not the runtime's global one, so that a failure returns 0 to the host, as the contract says
/// (`docs/wasm-host-contract.md`), instead of ending the instance here. Registering it in
/// `BUFFERS` afterwards is a runtime allocation like any other: if even that small node cannot
/// be allocated, the instance ends.
#[no_mangle]
pub extern "C" fn beamrt_wasm_alloc(len: usize) -> *mut u8 {
    let Some(_guard) = Entered::acquire() else {
        return core::ptr::null_mut();
    };
    let Ok(layout) = core::alloc::Layout::from_size_align(len.max(1), 1) else {
        return core::ptr::null_mut();
    };
    // SAFETY: `layout` has a non-zero size.
    let ptr = unsafe { std::alloc::GlobalAlloc::alloc_zeroed(&std::alloc::System, layout) };
    if ptr.is_null() {
        return ptr;
    }
    BUFFERS.with_borrow_mut(|buffers| {
        buffers.insert(ptr as usize, HostBuffer { ptr, layout, len });
    });
    ptr
}

#[no_mangle]
pub extern "C" fn beamrt_wasm_free(ptr: *mut u8, len: usize) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    BUFFERS.with_borrow_mut(|buffers| match buffers.entry(ptr as usize) {
        std::collections::btree_map::Entry::Occupied(entry) if entry.get().len == len => {
            entry.remove();
            HOST_OK
        }
        _ => HOST_ERROR,
    })
}

fn deliver(dest: Eterm, bytes: &[u8]) -> bool {
    if dest.is_local_port() {
        return crate::port::host_deliver(dest, bytes);
    }
    let Some(pid) = (if dest.is_atom() {
        scheduler::whereis(dest)
    } else {
        Some(dest)
    }) else {
        return false;
    };
    if !pid.is_local_pid() || !scheduler::is_alive(pid) {
        return false;
    }
    scheduler::deliver_owned(pid, OwnedTerm::build(|frag| heap::make_binary(frag, bytes)));
    true
}

#[no_mangle]
pub extern "C" fn beamrt_wasm_deliver(dest: u64, ptr: *const u8, len: usize) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    if !INITIALIZED.get() || exit_status().is_some() {
        return HOST_ERROR;
    }
    let ok = BUFFERS.with_borrow(|buffers| {
        if ptr.is_null() && len == 0 {
            return deliver(Eterm(dest), &[]);
        }
        buffers.get(&(ptr as usize)).is_some_and(|buf| {
            // The allocation remains registered while the guest borrows these bytes.
            len <= buf.len
                && deliver(Eterm(dest), unsafe {
                    core::slice::from_raw_parts(buf.ptr, len)
                })
        })
    });
    if ok {
        HOST_OK
    } else {
        HOST_ERROR
    }
}

/// Returns [`beamc_wasm_abi::HOST_ABI_VERSION`] so a host can reject an older runtime.
#[cfg(not(target_os = "wasi"))]
#[no_mangle]
pub extern "C" fn beamrt_wasm_abi_version() -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    beamc_wasm_abi::HOST_ABI_VERSION
}

/// Ends an open host port between steps with a [`beamc_wasm_abi::HostReason`] code.
#[cfg(not(target_os = "wasi"))]
#[no_mangle]
pub extern "C" fn beamrt_wasm_port_exit(port: u64, reason: i32) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    if !INITIALIZED.get() || exit_status().is_some() {
        return HOST_ERROR;
    }
    if crate::port::host_exit(Eterm(port), reason) {
        HOST_OK
    } else {
        HOST_ERROR
    }
}

/// Sets or, for a `value_len` of -1, unsets an environment variable between steps,
/// including before initialization. `ptr` starts an allocated buffer holding the key
/// followed by the value. Both must be UTF-8 without NUL, and the key must be nonempty
/// without `=`.
#[cfg(not(target_os = "wasi"))]
#[no_mangle]
pub extern "C" fn beamrt_wasm_setenv(ptr: *const u8, key_len: i32, value_len: i32) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    if key_len < 0 || value_len < -1 {
        return HOST_ERROR;
    }
    let key_len = key_len as usize;
    let Some(total) = key_len.checked_add(value_len.max(0) as usize) else {
        return HOST_ERROR;
    };
    let ok = BUFFERS.with_borrow(|buffers| {
        let Some(buf) = buffers.get(&(ptr as usize)).filter(|buf| total <= buf.len) else {
            return false;
        };
        // The allocation remains registered while the runtime reads these bytes.
        let bytes = unsafe { core::slice::from_raw_parts(buf.ptr, total) };
        let (key, value) = bytes.split_at(key_len);
        let Ok(key) = core::str::from_utf8(key) else {
            return false;
        };
        if !crate::sys::env::valid_key(key) {
            return false;
        }
        if value_len == -1 {
            crate::sys::env::remove_var(key);
            return true;
        }
        match core::str::from_utf8(value) {
            Ok(value) if !value.contains('\0') => {
                crate::sys::env::set_var(key, value);
                true
            }
            _ => false,
        }
    });
    if ok {
        HOST_OK
    } else {
        HOST_ERROR
    }
}

#[cfg(target_os = "wasi")]
#[no_mangle]
pub unsafe extern "C" fn beamrt_entry_main(
    argc: i32,
    argv: *const *const core::ffi::c_char,
    desc: *const crate::program::ProgramDesc,
) -> i32 {
    let Some(_guard) = Entered::acquire() else {
        return HOST_REENTRANT;
    };
    let code = unsafe { init(argc, argv, desc) };
    if code != HOST_OK {
        return code;
    }
    loop {
        let result = scheduler::step(
            crate::sys::clock::monotonic_ms(),
            beamc_core::abi::CONTEXT_REDS as u64,
        );
        if let Some(code) = result.exit_code() {
            request_halt(code);
            return code;
        }
        if let Some(delay) = result.delay_ms() {
            std::thread::sleep(std::time::Duration::from_millis(delay));
        } else if result.tag() == beamc_wasm_abi::IDLE {
            return 0;
        }
    }
}

/// Reserves temporary roots for the operands of the next compiled helper.
#[no_mangle]
pub unsafe extern "C" fn beamrt_wasm_gc_roots(ctx: *mut ProcessCtx, count: u32) -> *mut Eterm {
    let p = unsafe { from_ctx(ctx) };
    let base = p.roots.len();
    p.roots.resize(base + count as usize, Eterm::NIL);
    unsafe { p.roots.as_mut_ptr().add(base) }
}

/// Collects at the published site and leaves the updated operands in the same
/// scratch allocation. The caller reloads them before another runtime call.
#[no_mangle]
pub unsafe extern "C" fn beamrt_wasm_gc_with_roots(ctx: *mut ProcessCtx, count: u32) -> u64 {
    unsafe {
        check_block(ctx, || {
            let p = from_ctx(ctx);
            let base = p
                .roots
                .len()
                .checked_sub(count as usize)
                .expect("Wasm GC operand count exceeds the active root stack");
            crate::gc::collect_at_call(p, 0);
            p.roots.truncate(base);
            // Any previous copies of these operands in x registers are now stale.
            p.live_x = 0;
            if p.pending_exit.is_some() {
                return scheduler::exit_helper(p);
            }
            0
        })
    }
}
