//! Failures that end the whole runtime instance, as OTP's emulator ends the node
//! (`erts_alc_fatal_error` → `erts_exit(ERTS_DUMP_EXIT, "Cannot allocate …")` in
//! `erts/emulator/beam/erl_alloc.c`). No process gets a catchable exception for them.
//!
//! An allocation of the runtime that the memory is not there for is one: every allocator
//! failure of the runtime comes here, through the global allocator ([`FailStop`], installed by
//! `crates/beamrt-static`) or [`out_of_memory`] directly. A request larger than any size the
//! runtime can represent is not one: it raises `system_limit` in the process that made it,
//! checked before anything is allocated. The `erl_nif` allocation functions are not either:
//! as in OTP, they return null (or 0) to the NIF.
//!
//! A panic of the runtime is a broken invariant too: the panic hook every program installs
//! ([`install_panic_hook`]) ends the instance as [`collection_short`] does.
//!
//! The exit allocates nothing and does not unwind. It writes one fixed line to stderr, best
//! effort (it holds up the exit for a second at most, see [`write_or_end`] for the limits): the
//! native write first sets `SIGPIPE` to be ignored (a `std::sync::Once`, already done by
//! then on any program that wrote output), and the WASI one goes through `std`'s stderr
//! lock, which nothing holds across an allocation. Then:
//! - out of memory: native `_exit(EXIT_OUT_OF_MEMORY)` (no atexit handlers, no core dump);
//!   Wasm records the reason in a static block the host reads through the `beamrt_wasm_fatal`
//!   export, then traps (`unreachable`);
//! - a broken runtime invariant (a bug): native `abort()`, which leaves a core dump to debug it
//!   with, as OTP's `ERTS_ABORT_EXIT`; Wasm records it and traps the same way.
//!
//! The first thread to enter the exit ends the instance. Another thread that fails meanwhile
//! waits for it, so the line is written once and the exit status is the first failure's; the
//! same thread failing again while it reports ends the instance at once.

use core::sync::atomic::{AtomicUsize, Ordering};

/// Exit status of a native program whose runtime could not allocate memory:
/// `EX_TEMPFAIL` of `<sysexits.h>` (a temporary failure: the same input may succeed when
/// memory is available again). OTP exits with 1 after writing a crash dump.
pub const EXIT_OUT_OF_MEMORY: i32 = 75;

/// Exit status of a certified image that reached a builtin or NIF its admitted list does not
/// hold (R-RT-BIF-GATE, [`gated`]): `EX_CONFIG` of `<sysexits.h>` (the image, as configured,
/// may not run this).
pub const EXIT_GATED: i32 = 78;

/// The thread that entered the exit first (the address of its [`MARK`]), 0 before.
static ENTERED: AtomicUsize = AtomicUsize::new(0);

std::thread_local! {
    /// A per-thread address. Constant-initialized without a destructor: reading it allocates
    /// nothing.
    static MARK: u8 = const { 0 };
}

/// True on the first entry. Another thread waits here for the first one to end the
/// instance; the first thread entering again (a failure while it reports) gets false.
fn enter() -> bool {
    let me = MARK.with(|m| m as *const u8 as usize);
    match ENTERED.compare_exchange(0, me, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => true,
        Err(first) if first == me => false,
        Err(_) => wait_for_the_first(),
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn wait_for_the_first() -> ! {
    loop {
        // SAFETY: `pause` only blocks the calling thread until a signal arrives.
        unsafe { libc::pause() };
    }
}

#[cfg(target_arch = "wasm32")]
fn wait_for_the_first() -> ! {
    // One thread: only the first one's own re-entry gets here, and `enter` returns false then.
    core::arch::wasm32::unreachable()
}

/// Ends the runtime instance: `bytes` could not be allocated.
#[cold]
#[inline(never)]
pub fn out_of_memory(bytes: usize) -> ! {
    if enter() {
        #[cfg(target_arch = "wasm32")]
        record(beamc_wasm_abi::FATAL_OUT_OF_MEMORY, bytes);
        let mut line = Line::new();
        line.push(b"beamrt: fatal: out of memory: cannot allocate ");
        line.push_decimal(bytes as u64);
        line.push(b" bytes\n");
        report(line.as_bytes(), End::Exit(EXIT_OUT_OF_MEMORY));
    }
    #[cfg(not(target_arch = "wasm32"))]
    // SAFETY: `_exit` ends the process at once; nothing runs after it.
    unsafe {
        libc::_exit(EXIT_OUT_OF_MEMORY)
    }
    #[cfg(target_arch = "wasm32")]
    core::arch::wasm32::unreachable()
}

/// Ends the runtime instance: a certified image reached `what` (a builtin, a NIF, a NIF
/// library or an on-load control call) that its admitted list (`ADMITTED`, see
/// `crate::certified`) does not hold, before running it (R-RT-BIF-GATE, a fail-stop state of
/// the top theorems). `name` is `module:function/arity` or the library's name. Native
/// `_exit(EXIT_GATED)`; Wasm records `FATAL_INTERNAL_ERROR` and traps (the certified build
/// accepts only linux-x86_64). Allocates nothing.
#[cold]
#[inline(never)]
pub fn gated(what: &str, module: &str, name: &str, arity: Option<u32>) -> ! {
    if enter() {
        #[cfg(target_arch = "wasm32")]
        record(beamc_wasm_abi::FATAL_INTERNAL_ERROR, 0);
        let mut line = Line::new();
        line.push(b"beamrt: fail-stop: certified image: ");
        line.push(what.as_bytes());
        line.push(b" ");
        line.push(module.as_bytes());
        if !name.is_empty() {
            line.push(b":");
            line.push(name.as_bytes());
        }
        if let Some(arity) = arity {
            line.push(b"/");
            line.push_decimal(u64::from(arity));
        }
        line.push_end(b" is not admitted\n");
        report(line.as_bytes(), End::Exit(EXIT_GATED));
    }
    #[cfg(not(target_arch = "wasm32"))]
    // SAFETY: `_exit` ends the process at once; nothing runs after it.
    unsafe {
        libc::_exit(EXIT_GATED)
    }
    #[cfg(target_arch = "wasm32")]
    core::arch::wasm32::unreachable()
}

/// Ends the runtime instance: the system would not unmap `bytes` the runtime mapped (Linux
/// `ENOMEM` when the unmap splits a mapping past `vm.max_map_count`). The memory would stay
/// mapped for good, so, like [`out_of_memory`], it is a resource the runtime could not get: the
/// same exit, with its own line. Allocates nothing (the global allocator calls it).
#[cfg(not(target_arch = "wasm32"))]
#[cold]
#[inline(never)]
pub fn unmap_failed(bytes: usize) -> ! {
    if enter() {
        let mut line = Line::new();
        line.push(b"beamrt: fatal: out of memory: cannot unmap ");
        line.push_decimal(bytes as u64);
        line.push(b" bytes\n");
        report(line.as_bytes(), End::Exit(EXIT_OUT_OF_MEMORY));
    }
    // SAFETY: `_exit` ends the process at once; nothing runs after it.
    unsafe { libc::_exit(EXIT_OUT_OF_MEMORY) }
}

/// Ends the runtime instance: the system mapped a process stack whose first usable address,
/// `lo`, is below `asm_ctx::MIN_STACK_LO`, where compiled code's stack check could wrap. Like
/// [`out_of_memory`], it is a resource the runtime could not get, not a runtime bug: the same
/// exit (`_exit(EXIT_OUT_OF_MEMORY)`), with its own line.
#[cfg(not(target_arch = "wasm32"))]
#[cold]
#[inline(never)]
pub fn stack_too_low(lo: usize) -> ! {
    if enter() {
        let mut line = Line::new();
        line.push(b"beamrt: fatal: a process stack was mapped at ");
        line.push_decimal(lo as u64);
        line.push(b", below the lowest address compiled code supports (");
        line.push_decimal(crate::asm_ctx::MIN_STACK_LO as u64);
        line.push(b")\n");
        report(line.as_bytes(), End::Exit(EXIT_OUT_OF_MEMORY));
    }
    // SAFETY: `_exit` ends the process at once; nothing runs after it.
    unsafe { libc::_exit(EXIT_OUT_OF_MEMORY) }
}

/// Ends the runtime instance: the OS refused to spawn a runtime worker thread (e.g. `EAGAIN`
/// or `ENOMEM` when starting a dirty scheduler pool lazily on first use). Like
/// [`out_of_memory`], this is OS resource exhaustion, not a runtime invariant bug.
#[cfg(not(target_arch = "wasm32"))]
#[cold]
#[inline(never)]
pub fn thread_spawn_failed(name: &str) -> ! {
    if enter() {
        let mut line = Line::new();
        line.push(b"beamrt: fatal: out of memory: cannot spawn ");
        line.push(name.as_bytes());
        line.push_end(b" thread\n");
        report(line.as_bytes(), End::Exit(EXIT_OUT_OF_MEMORY));
    }
    // SAFETY: `_exit` ends the process at once; nothing runs after it.
    unsafe { libc::_exit(EXIT_OUT_OF_MEMORY) }
}

/// The line before the abort of a process that overflowed its stack reservation
/// (`scheduler::check_stack_overflow`), written to file descriptor 2 directly ([`report`])
/// rather than through `std`'s stderr, which a test harness captures and loses on abort.
#[cfg(not(target_arch = "wasm32"))]
#[cold]
#[inline(never)]
pub(crate) fn report_stack_overflow(pid: u64, kib: u64) {
    let mut line = Line::new();
    line.push(b"beamrt: process <0.");
    line.push_decimal(pid);
    line.push(b".0> overflowed its ");
    line.push_decimal(kib);
    line.push_end(b" KiB stack reservation\n");
    report(line.as_bytes(), End::Abort);
}

/// Ends the runtime instance: a collection left `free` words where the heap check that asked
/// for it needs `need`. The collector sizes its spaces so that this cannot happen (without
/// memory for them it ends the instance with [`out_of_memory`]), so this is a runtime bug.
#[cold]
#[inline(never)]
pub fn collection_short(free: usize, need: usize) -> ! {
    if enter() {
        #[cfg(target_arch = "wasm32")]
        record(beamc_wasm_abi::FATAL_INTERNAL_ERROR, need.saturating_mul(8));
        let mut line = Line::new();
        line.push(b"beamrt: fatal: internal error: a collection left ");
        line.push_decimal(free as u64);
        line.push(b" of ");
        line.push_decimal(need as u64);
        line.push(b" words needed\n");
        report(line.as_bytes(), End::Abort);
    }
    #[cfg(not(target_arch = "wasm32"))]
    std::process::abort();
    #[cfg(target_arch = "wasm32")]
    core::arch::wasm32::unreachable()
}

/// Ends the runtime instance: the runtime panicked (a broken invariant, a failed `expect`,
/// a thread that could not be created...). Installed as the panic hook of every program
/// ([`install_panic_hook`]), it runs before any unwinding on the panicking thread, so a panic
/// ends the instance whatever thread it is on and whatever the panic strategy of the build;
/// as [`collection_short`]: native `abort()`, Wasm records `FATAL_INTERNAL_ERROR` and traps.
///
/// The hook itself allocates nothing; a panic with formatting arguments has its message
/// allocated by `std` before the hook runs, and if that allocation fails the instance ends
/// through [`out_of_memory`] (`_exit(75)`) instead.
#[cold]
#[inline(never)]
pub fn panicked(info: &std::panic::PanicHookInfo<'_>) -> ! {
    if enter() {
        #[cfg(target_arch = "wasm32")]
        record(beamc_wasm_abi::FATAL_INTERNAL_ERROR, 0);
        let mut line = Line::new();
        line.push(b"beamrt: fatal: internal error: panic");
        if let Some(at) = info.location() {
            line.push(b" at ");
            line.push(at.file().as_bytes());
            line.push(b":");
            line.push_decimal(u64::from(at.line()));
        }
        if let Some(message) = info.payload_as_str() {
            line.push(b": ");
            line.push(message.as_bytes());
        }
        line.push_end(b"\n");
        report(line.as_bytes(), End::Abort);
    }
    #[cfg(not(target_arch = "wasm32"))]
    std::process::abort();
    #[cfg(target_arch = "wasm32")]
    core::arch::wasm32::unreachable()
}

/// Makes every panic of the runtime end the instance ([`panicked`]). Called once when a
/// program starts; Rust hosts that only link the library (tests, benchmarks) keep their own.
pub fn install_panic_hook() {
    std::panic::set_hook(Box::new(|info| panicked(info)));
}

/// Writes the fatal line to stderr, best effort: it may not hold up the exit. Native: one
/// `write`, only when `poll` (timeout 0) reports stderr writable, and at most a second long
/// ([`write_or_end`]). Not writable (a full pipe nobody reads, a terminal stopped by flow
/// control) or an error: the line is skipped. Wasm: the host's `fd_write` cannot block the
/// instance on its own.
fn report(line: &[u8], end: End) {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut fd = libc::pollfd {
            fd: 2,
            events: libc::POLLOUT,
            revents: 0,
        };
        // SIGPIPE is ignored first, so a closed pipe makes the write fail instead of killing
        // the process.
        crate::sys::fd::ignore_sigpipe();
        // SAFETY: a plain libc call on a local `pollfd`.
        if unsafe { libc::poll(&mut fd, 1, 0) } == 1 && fd.revents & libc::POLLOUT != 0 {
            write_or_end(line, end);
        }
    }
    #[cfg(target_arch = "wasm32")]
    let _ = (end, crate::sys::fd::write_fd_all(2, line));
}

/// How the instance ends once the line is written: `_exit` with a status, or `abort()`.
#[derive(Clone, Copy)]
enum End {
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    Exit(i32),
    Abort,
}

/// The [`End`] for the signal handler: an exit status, or 0 for `abort()`.
#[cfg(not(target_arch = "wasm32"))]
static OVERDUE: core::sync::atomic::AtomicI32 = core::sync::atomic::AtomicI32::new(0);

/// Writes `line` to stderr; if that takes a second, ends the instance as `end` says. `poll` does
/// not promise that the write returns: another thread or process may fill the pipe first, and a
/// terminal stopped by flow control may have room for a part of the line only. `O_NONBLOCK` would
/// do, but it changes the descriptor for every process that shares it.
///
/// `SIGALRM` is process-wide and every scheduler thread blocks it (`os_signals`), so its handler
/// runs here or on another thread that is on its OS stack, never in compiled code. A handler, not
/// the default action, which the kernel does not take for the first process of a container.
///
/// Two limits. An `os:set_signal(sigalrm, _)` on another thread within that second would undo the
/// handler; a certified image has none, as `os:set_signal/2` is not in its `ADMITTED` list and ends the
/// instance ([`gated`]). And the write must be one a signal interrupts, as one to a pipe, a socket or a
/// terminal is; one to a file on a network disk that does not answer may not be.
#[cfg(not(target_arch = "wasm32"))]
fn write_or_end(line: &[u8], end: End) {
    extern "C" fn overdue(_: i32) {
        match OVERDUE.load(Ordering::Acquire) {
            0 => std::process::abort(),
            // SAFETY: `_exit` ends the process at once.
            status => unsafe { libc::_exit(status) },
        }
    }
    OVERDUE.store(if let End::Exit(status) = end { status } else { 0 }, Ordering::Release);
    // SAFETY: libc calls on local, initialized values and the line's bytes; the handler only
    // reads an atomic and ends the process.
    unsafe {
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = overdue as extern "C" fn(i32) as usize;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaction(libc::SIGALRM, &action, core::ptr::null_mut());
        let mut alarm: libc::sigset_t = core::mem::zeroed();
        libc::sigemptyset(&mut alarm);
        libc::sigaddset(&mut alarm, libc::SIGALRM);
        libc::pthread_sigmask(libc::SIG_UNBLOCK, &alarm, core::ptr::null_mut());
        libc::alarm(1);
        let _ = libc::write(2, line.as_ptr().cast(), line.len());
        // An `abort()` may take longer than that to write its core dump.
        libc::alarm(0);
    }
}

const LINE_CAPACITY: usize = 256;

/// A fixed-size line built without allocating.
struct Line {
    buf: [u8; LINE_CAPACITY],
    len: usize,
}

impl Line {
    const fn new() -> Self {
        Line { buf: [0; LINE_CAPACITY], len: 0 }
    }

    /// Appends `bytes`, overwriting the tail if the line is full (its end always fits).
    fn push_end(&mut self, bytes: &[u8]) {
        let at = self.len.min(self.buf.len() - bytes.len());
        self.buf[at..at + bytes.len()].copy_from_slice(bytes);
        self.len = at + bytes.len();
    }

    fn push(&mut self, bytes: &[u8]) {
        let n = bytes.len().min(self.buf.len() - self.len);
        self.buf[self.len..self.len + n].copy_from_slice(&bytes[..n]);
        self.len += n;
    }

    fn push_decimal(&mut self, mut value: u64) {
        let mut digits = [0u8; 20];
        let mut i = digits.len();
        loop {
            i -= 1;
            digits[i] = b'0' + (value % 10) as u8;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        self.push(&digits[i..]);
    }

    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

// ------------------------------------------------------------------------------------------
// Wasm: the fatal block the host reads after the trap
// ------------------------------------------------------------------------------------------

#[cfg(target_arch = "wasm32")]
mod wasm {
    use beamc_wasm_abi::{FatalBlock, FATAL_MAGIC};
    use core::cell::UnsafeCell;

    /// Written once, right before the instance traps.
    pub(super) struct Block(pub(super) UnsafeCell<FatalBlock>);
    // SAFETY: the reactor and WASI targets run one thread.
    unsafe impl Sync for Block {}

    pub(super) static FATAL: Block = Block(UnsafeCell::new(FatalBlock {
        magic: 0,
        kind: 0,
        requested: 0,
        memory: 0,
    }));

    pub(super) fn record(kind: u32, bytes: usize) {
        let memory = core::arch::wasm32::memory_size(0).saturating_mul(65_536);
        // SAFETY: single-threaded; the host reads the block only after the trap.
        unsafe {
            *FATAL.0.get() = FatalBlock {
                magic: FATAL_MAGIC,
                kind,
                requested: u32::try_from(bytes).unwrap_or(u32::MAX),
                memory: u32::try_from(memory).unwrap_or(u32::MAX),
            };
        }
    }
}

#[cfg(target_arch = "wasm32")]
use wasm::record;

/// `beamrt_wasm_fatal()`: the address of the fatal block (`beamc_wasm_abi::FatalBlock`):
/// its `magic` is `FATAL_MAGIC` once the instance trapped for a fatal reason, 0 otherwise.
/// The host calls it after any export throws.
#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn beamrt_wasm_fatal() -> u32 {
    wasm::FATAL.0.get() as u32
}

// ------------------------------------------------------------------------------------------
// Global allocator: an allocation failure ends the instance
// ------------------------------------------------------------------------------------------

/// The system allocator, except that a failed allocation ends the instance
/// ([`out_of_memory`]) instead of returning null, unless a `TryAlloc` guard is live.
///
/// beamrt itself is a Rust library and defines no global allocator: the crate that builds
/// `libbeamrt.a`, `beamrt-static` (`crates/beamrt-static`), installs this one, so every
/// program beamc links has it, and Rust hosts that link the library (the compiler's tests, the
/// benchmarks) keep their own.
pub struct FailStop;

std::thread_local! {
    static TRYING: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// While it lives, a failed allocation on this thread returns null (so `try_reserve` reports
/// it) instead of ending the instance. Only for requests with a smaller fallback or an
/// external interface that promises null on failure. Do not hold it over a yield.
pub(crate) struct TryAlloc {
    was: bool,
}

impl TryAlloc {
    pub(crate) fn begin() -> Self {
        TryAlloc { was: TRYING.with(|t| t.replace(true)) }
    }
}

impl Drop for TryAlloc {
    fn drop(&mut self) {
        TRYING.with(|t| t.set(self.was));
    }
}

// Keep the fallible-allocation TLS read off successful reallocations too.
#[cold]
#[inline(never)]
fn failed(layout: core::alloc::Layout) -> *mut u8 {
    if TRYING.try_with(|t| t.get()).unwrap_or(false) {
        return core::ptr::null_mut();
    }
    out_of_memory(layout.size())
}

/// Whether an allocation of this layout gets a mapping of its own
/// (`crate::sys::memory::map_single`): at least OTP's single-block threshold, page-aligned at most.
///
/// Invariant: every allocation of the runtime of at least 512 KiB (binary payloads and
/// transient buffers alike) is a mapping of its own, given back to the OS when freed; the C
/// allocator's arenas only ever hold allocations below 512 KiB. The one constant is
/// `crate::carrier::SINGLE_BLOCK_THRESHOLD` (OTP `binary_alloc`'s `sbct`).
#[cfg(not(target_arch = "wasm32"))]
#[inline]
fn single_block(size: usize, align: usize) -> bool {
    size >= crate::carrier::SINGLE_BLOCK_THRESHOLD && align <= 4096
}

// The gate only selects a path. The same layout always selects the same backend,
// even if another scope opens or closes between allocation and free.
#[cfg(not(target_arch = "wasm32"))]
const IDLE: usize = crate::carrier::SINGLE_BLOCK_THRESHOLD;

#[cfg(not(target_arch = "wasm32"))]
static LIMIT: crate::pad::CachePadded<core::sync::atomic::AtomicUsize> =
    crate::pad::CachePadded::new(core::sync::atomic::AtomicUsize::new(IDLE));
#[cfg(not(target_arch = "wasm32"))]
static SCOPES: std::sync::Mutex<usize> = std::sync::Mutex::new(0);

/// Owned by a limited scope's register, even while the scope is being built.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) struct OpenScope(());

/// Serialize first/last transitions. Publishing the scope (including handing
/// it to a visitor) already synchronizes with its users, and close waits for
/// them all. Thus every allocation in a scope happens after the store of zero
/// and before the reset. A racing root can safely see either path: the gate
/// publishes no data, so Relaxed suffices.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn open_scope() -> OpenScope {
    let mut count = SCOPES.lock().unwrap_or_else(|e| e.into_inner());
    if *count == 0 {
        LIMIT.store(0, core::sync::atomic::Ordering::Relaxed);
    }
    *count += 1;
    OpenScope(())
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for OpenScope {
    fn drop(&mut self) {
        let mut count = SCOPES.lock().unwrap_or_else(|e| e.into_inner());
        *count -= 1;
        if *count == 0 {
            LIMIT.store(IDLE, core::sync::atomic::Ordering::Relaxed);
        }
    }
}

use core::alloc::GlobalAlloc;
use crate::account::{Account, allocations};

/// Below the idle threshold both root paths join at the same System call.
/// The gate alone cannot tell us whether a large block has its own mapping.
#[inline(always)]
#[cfg(not(target_arch = "wasm32"))]
fn dispatch<T>(size: usize, small: impl FnOnce() -> T, slow: impl FnOnce(Option<&Account>) -> T) -> T {
    if size >= LIMIT.load(core::sync::atomic::Ordering::Relaxed) {
        return allocations::with_active(|account| {
            if size >= IDLE || account.is_some() { slow(account) } else { small() }
        });
    }
    small()
}

// On single-threaded Wasm the current account is already a plain global,
// and no layout calls for a separate mapping. One load and one branch.
#[cfg(target_arch = "wasm32")]
#[inline(always)]
fn dispatch<T>(_: usize, small: impl FnOnce() -> T, slow: impl FnOnce(Option<&Account>) -> T) -> T {
    allocations::with_active(|account| if account.is_some() { slow(account) } else { small() })
}

// SAFETY: both paths forward the original layout to Backing. Only sizes
// strictly below the mapping threshold can skip its placement test.
unsafe impl core::alloc::GlobalAlloc for FailStop {
    unsafe fn alloc(&self, layout: core::alloc::Layout) -> *mut u8 {
        dispatch(layout.size(), || unsafe { Backing::<false>.alloc(layout) },
            |account| unsafe { allocate::<false>(account, layout) })
    }

    unsafe fn alloc_zeroed(&self, layout: core::alloc::Layout) -> *mut u8 {
        dispatch(layout.size(), || unsafe { Backing::<false>.alloc_zeroed(layout) },
            |account| unsafe { allocate::<true>(account, layout) })
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: core::alloc::Layout) {
        dispatch(layout.size(), || unsafe { Backing::<false>.dealloc(ptr, layout) },
            |account| unsafe { free(account, ptr, layout) })
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: core::alloc::Layout, size: usize) -> *mut u8 {
        dispatch(layout.size().max(size), || unsafe { Backing::<false>.realloc(ptr, layout, size) },
            |account| unsafe { resize(account, ptr, layout, size) })
    }
}

#[cold]
#[inline(never)]
unsafe fn allocate<const ZERO: bool>(account: Option<&Account>, layout: core::alloc::Layout) -> *mut u8 {
    let ptr = if ZERO { unsafe { Backing::<true>.alloc_zeroed(layout) } }
        else { unsafe { Backing::<true>.alloc(layout) } };
    if let Some(account) = account {
        account.allocated(ptr, layout.size());
        #[cfg(all(test, not(target_arch = "wasm32")))]
        crate::account::unasked::taken(layout.size());
    }
    ptr
}

#[cold]
#[inline(never)]
unsafe fn free(account: Option<&Account>, ptr: *mut u8, layout: core::alloc::Layout) {
    // Remove before another thread can obtain the same address.
    if let Some(account) = account {
        account.freeing(ptr);
    }
    unsafe { Backing::<true>.dealloc(ptr, layout) }
}

#[cold]
#[inline(never)]
unsafe fn resize(account: Option<&Account>, ptr: *mut u8, layout: core::alloc::Layout, size: usize) -> *mut u8 {
    let Some(account) = account else {
        return unsafe { Backing::<true>.realloc(ptr, layout, size) };
    };
    let old = account.freeing(ptr);
    let new = unsafe { Backing::<true>.realloc(ptr, layout, size) };
    if new.is_null() {
        if old != 0 {
            account.allocated(ptr, old);
        }
    } else {
        account.allocated(new, size);
        #[cfg(all(test, not(target_arch = "wasm32")))]
        crate::account::unasked::taken(size.saturating_sub(old));
    }
    new
}

struct Backing<const CHECK: bool>;

// SAFETY: forwards to `System`, which upholds the `GlobalAlloc` contract, or maps a block of
// its own (`single_block`), which is page-aligned, zeroed and at least as large as asked.
unsafe impl<const CHECK: bool> core::alloc::GlobalAlloc for Backing<CHECK> {
    unsafe fn alloc(&self, layout: core::alloc::Layout) -> *mut u8 {
        #[cfg(test)]
        if fail_next::take(layout.size()) {
            return failed(layout);
        }
        #[cfg(not(target_arch = "wasm32"))]
        if CHECK && single_block(layout.size(), layout.align()) {
            #[cfg(test)]
            fail_next::MAPPED.fetch_add(layout.size() as i64, core::sync::atomic::Ordering::Relaxed);
            let p = crate::sys::memory::map_single(layout.size());
            return if p.is_null() { failed(layout) } else { p };
        }
        let p = unsafe { std::alloc::System.alloc(layout) };
        if p.is_null() {
            return failed(layout);
        }
        p
    }

    unsafe fn alloc_zeroed(&self, layout: core::alloc::Layout) -> *mut u8 {
        #[cfg(test)]
        if fail_next::take(layout.size()) {
            return failed(layout);
        }
        #[cfg(not(target_arch = "wasm32"))]
        if CHECK && single_block(layout.size(), layout.align()) {
            #[cfg(test)]
            fail_next::MAPPED.fetch_add(layout.size() as i64, core::sync::atomic::Ordering::Relaxed);
            // Fresh anonymous pages are zero.
            let p = crate::sys::memory::map_single(layout.size());
            return if p.is_null() { failed(layout) } else { p };
        }
        let p = unsafe { std::alloc::System.alloc_zeroed(layout) };
        if p.is_null() {
            return failed(layout);
        }
        p
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: core::alloc::Layout) {
        #[cfg(not(target_arch = "wasm32"))]
        if CHECK && single_block(layout.size(), layout.align()) {
            #[cfg(test)]
            fail_next::MAPPED.fetch_sub(layout.size() as i64, core::sync::atomic::Ordering::Relaxed);
            // SAFETY: allocated by `map_single` for this size (same rule as `alloc`).
            return unsafe { crate::sys::memory::unmap_single(ptr, layout.size()) };
        }
        unsafe { std::alloc::System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: core::alloc::Layout, new_size: usize) -> *mut u8 {
        #[cfg(not(target_arch = "wasm32"))]
        if CHECK && (single_block(layout.size(), layout.align()) || single_block(new_size, layout.align())) {
            // Either side is a mapping of its own: move the bytes to a block of the new size
            // (the `GlobalAlloc::realloc` default, through `alloc` and `dealloc` above).
            // SAFETY: `new_size` makes a valid layout with this alignment (caller contract).
            let new_layout =
                unsafe { core::alloc::Layout::from_size_align_unchecked(new_size, layout.align()) };
            if single_block(layout.size(), layout.align()) && single_block(new_size, layout.align()) {
                #[cfg(test)]
                fail_next::MAPPED
                    .fetch_add(new_size as i64 - layout.size() as i64, core::sync::atomic::Ordering::Relaxed);
                // Both sides mapped: resize the mapping (`mremap` moves pages, not bytes).
                // SAFETY: `ptr` is a `map_single` block of `layout.size()` (same rule as `alloc`).
                let p = unsafe { crate::sys::memory::remap_single(ptr, layout.size(), new_size) };
                return if p.is_null() { failed(new_layout) } else { p };
            }
            let p = unsafe { self.alloc(new_layout) };
            if !p.is_null() {
                // SAFETY: both blocks hold at least the smaller size.
                unsafe {
                    core::ptr::copy_nonoverlapping(ptr, p, layout.size().min(new_size));
                    self.dealloc(ptr, layout);
                }
            }
            return p;
        }
        #[cfg(test)]
        let p = if fail_next::take(new_size) {
            core::ptr::null_mut()
        } else {
            unsafe { std::alloc::System.realloc(ptr, layout, new_size) }
        };
        #[cfg(not(test))]
        let p = unsafe { std::alloc::System.realloc(ptr, layout, new_size) };
        if p.is_null() {
            // SAFETY: `GlobalAlloc::realloc` requires `new_size` to make a valid layout.
            return failed(unsafe {
                core::alloc::Layout::from_size_align_unchecked(new_size, layout.align())
            });
        }
        p
    }
}

/// Unit tests of the two fallbacks that a failed allocation still takes (the collector's
/// exact-size space, `bs_append`'s exact-size copy): the next allocation of at least
/// [`fail_next::arm`]'s size on this thread fails, once, as if `System` had returned null.
/// Only in this crate's test build.
#[cfg(test)]
pub(crate) mod fail_next {
    use core::cell::Cell;
    use core::sync::atomic::AtomicI64;

    /// Bytes of the blocks that are mappings of their own, which the C allocator knows nothing of.
    pub(crate) static MAPPED: AtomicI64 = AtomicI64::new(0);

    std::thread_local! {
        static AT_LEAST: Cell<usize> = const { Cell::new(usize::MAX) };
    }

    // As with account::allocations::active, the allocator can be inlined
    // into any test body, including a frame that suspends. Never let it
    // retain the address of a previous scheduler thread's injection flag.
    #[inline(never)]
    pub(crate) fn arm(bytes: usize) {
        AT_LEAST.with(|a| a.set(bytes));
    }

    /// Whether an allocation of `bytes` fails now (disarming it).
    #[inline(never)]
    pub(crate) fn take(bytes: usize) -> bool {
        AT_LEAST
            .try_with(|a| bytes >= a.get() && a.replace(usize::MAX) != usize::MAX)
            .unwrap_or(false)
    }

    /// This crate's test build runs on the runtime's own global allocator, as programs do, so
    /// that [`super::TryAlloc`] and the exit are exercised: [`take`] fails an allocation the
    /// way `System` would.
    #[global_allocator]
    static GLOBAL: super::FailStop = super::FailStop;
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    /// A `Vec` growing across the single-block threshold moves from the C allocator into a
    /// mapping of its own, then grows inside mappings (`mremap` on Linux) and shrinks back
    /// below the threshold, its bytes intact at every step.
    #[test]
    fn realloc_across_the_single_block_threshold_keeps_the_bytes() {
        use crate::carrier::SINGLE_BLOCK_THRESHOLD as T;
        let fill = |v: &mut Vec<u8>, upto: usize| {
            while v.len() < upto {
                v.push((v.len() % 251) as u8);
            }
        };
        let check = |v: &Vec<u8>| v.iter().enumerate().all(|(i, &b)| b == (i % 251) as u8);
        let mut v: Vec<u8> = Vec::with_capacity(T / 2);
        fill(&mut v, T / 2);
        v.reserve_exact(T); // from the C allocator into a mapping of its own
        assert!(v.capacity() >= T && check(&v));
        fill(&mut v, T + 1);
        v.reserve_exact(4 * T); // mapping to a larger mapping
        assert!(check(&v));
        fill(&mut v, 3 * T);
        assert!(check(&v));
        v.truncate(T / 4);
        v.shrink_to_fit(); // back below the threshold, into the C allocator
        assert!(v.capacity() < T && check(&v));
    }

    /// Gate C: the carrier table is a `Vec` that grows under the carriers' lock, through
    /// this global allocator, which never takes a carriers lock at any size (below the
    /// single-block threshold it is `System`, from it `map_single`), so the growth cannot
    /// re-enter the lock it runs under. This test grows the table through both paths, past
    /// the threshold (two runs of 127 pages per carrier, never touched, so nothing becomes
    /// resident; about 10 GiB of address space); a re-entry would deadlock, which the timeout
    /// turns into a failure.
    #[test]
    fn the_carrier_table_grows_past_a_single_block_without_reentering_its_lock() {
        use crate::carrier::{Carriers, SINGLE_BLOCK_THRESHOLD as T};
        let (done, wait) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let c = Carriers::new(crate::sys::memory::MmapSource::system(), 1);
            let run = T - c.page();
            let mut runs = Vec::new();
            while c.table_bytes() < T {
                runs.push(c.alloc(0, run).expect("address space for the carriers"));
            }
            let carriers = c.census().0;
            for r in runs {
                // SAFETY: each run came from `c.alloc` and is freed once.
                unsafe { c.free(r) };
            }
            done.send((carriers, c.table_bytes(), c.census())).unwrap();
        });
        let (carriers, bytes, after) = wait
            .recv_timeout(std::time::Duration::from_secs(120))
            .expect("the carrier table's growth deadlocked");
        assert!(bytes >= T, "{carriers} carriers, table {bytes} bytes");
        // Every run freed: no live run, the empty carriers kept are the spares.
        assert_eq!(after, (0, carriers.min(crate::carrier::SPARE_CARRIERS), 0));
    }

    #[test]
    fn a_refused_unmap_exits_75_with_one_line() {
        let out = in_child("fatal::tests::a_refused_unmap_exits_75_with_one_line", || {
            super::unmap_failed(4096)
        });
        assert_eq!(out.status.code(), Some(super::EXIT_OUT_OF_MEMORY));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("beamrt: fatal: out of memory: cannot unmap 4096 bytes\n"), "{stderr}");
    }

    /// Runs `test` in a child process of this test binary, where `child` ends it.
    /// `SIGALRM` is blocked in all its threads and ignored, as a scheduler thread, `os:set_signal/2` or
    /// the program that started this one may leave it.
    fn in_child(test: &str, child: fn() -> !) -> std::process::Output {
        use std::os::unix::process::CommandExt;
        if std::env::var_os("BEAMRT_FATAL_CHILD").is_some() {
            child();
        }
        let exe = std::env::current_exe().unwrap();
        let mut command = std::process::Command::new(exe);
        command.args(["--exact", test, "--nocapture", "--test-threads=1"]).env("BEAMRT_FATAL_CHILD", "1");
        // SAFETY: async-signal-safe calls on a local set.
        unsafe {
            command.pre_exec(|| {
                let mut alarm: libc::sigset_t = core::mem::zeroed();
                libc::sigemptyset(&mut alarm);
                libc::sigaddset(&mut alarm, libc::SIGALRM);
                libc::sigprocmask(libc::SIG_BLOCK, &alarm, core::ptr::null_mut());
                libc::signal(libc::SIGALRM, libc::SIG_IGN);
                Ok(())
            });
        }
        command.output().unwrap()
    }

    #[test]
    fn out_of_memory_exits_75_with_one_line() {
        let out = in_child("fatal::tests::out_of_memory_exits_75_with_one_line", || {
            super::out_of_memory(12_345)
        });
        assert_eq!(out.status.code(), Some(super::EXIT_OUT_OF_MEMORY));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("beamrt: fatal: out of memory: cannot allocate 12345 bytes\n"), "{stderr}");
    }

    #[test]
    fn a_short_collection_aborts_as_an_internal_error() {
        use std::os::unix::process::ExitStatusExt;
        let out = in_child("fatal::tests::a_short_collection_aborts_as_an_internal_error", || {
            super::collection_short(1, 2)
        });
        assert_eq!(out.status.signal(), Some(libc::SIGABRT));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("beamrt: fatal: internal error: a collection left 1 of 2 words needed\n"),
            "{stderr}"
        );
    }

    /// stderr, a pipe with no room that nobody reads; `poll` said otherwise a moment ago.
    fn write_to_a_full_pipe(end: super::End) -> ! {
        // SAFETY: plain libc calls on descriptors and values this process owns.
        unsafe {
            let mut fds = [0; 2];
            assert_eq!(libc::pipe(fds.as_mut_ptr()), 0);
            let flags = libc::fcntl(fds[1], libc::F_GETFL);
            libc::fcntl(fds[1], libc::F_SETFL, flags | libc::O_NONBLOCK);
            while libc::write(fds[1], [b'x'; 4096].as_ptr().cast(), 4096) > 0 {}
            while libc::write(fds[1], b"x".as_ptr().cast(), 1) > 0 {}
            libc::fcntl(fds[1], libc::F_SETFL, flags);
            libc::dup2(fds[1], 2);
            // A write that waits for good fails the test instead of holding it up.
            std::thread::spawn(|| {
                std::thread::sleep(std::time::Duration::from_secs(10));
                libc::_exit(1)
            });
        }
        super::write_or_end(b"line\n", end);
        // SAFETY: ends the process; the write did not wait.
        unsafe { libc::_exit(2) }
    }

    #[test]
    fn a_write_that_waits_ends_with_the_exit_status() {
        let out = in_child("fatal::tests::a_write_that_waits_ends_with_the_exit_status", || {
            write_to_a_full_pipe(super::End::Exit(super::EXIT_GATED))
        });
        assert_eq!(out.status.code(), Some(super::EXIT_GATED), "{:?}", out.status);
    }

    #[test]
    fn a_write_that_waits_ends_with_an_abort() {
        use std::os::unix::process::ExitStatusExt;
        let out = in_child("fatal::tests::a_write_that_waits_ends_with_an_abort", || {
            write_to_a_full_pipe(super::End::Abort)
        });
        assert_eq!(out.status.signal(), Some(libc::SIGABRT), "{:?}", out.status);
    }
}
