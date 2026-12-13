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
//! effort (only if stderr can take it without blocking, see [`report`]): the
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
        report(line.as_bytes());
    }
    #[cfg(not(target_arch = "wasm32"))]
    // SAFETY: `_exit` ends the process at once; nothing runs after it.
    unsafe {
        libc::_exit(EXIT_OUT_OF_MEMORY)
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
        report(line.as_bytes());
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
        report(line.as_bytes());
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
    report(line.as_bytes());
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
        report(line.as_bytes());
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
        report(line.as_bytes());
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
/// `write` only when `poll` (timeout 0) reports stderr writable; the line is shorter than
/// `PIPE_BUF`, so on a pipe (`POLLOUT`: at least that much room) the write does not block.
/// Not writable (a full pipe nobody reads, a terminal stopped by flow control) or an error:
/// the line is skipped. Wasm: the host's `fd_write` cannot block the instance on its own.
///
/// Known corners, accepted because the inherited fd 2 must not be switched to `O_NONBLOCK`
/// (that would change it for every process sharing it): another thread may fill the pipe
/// between `poll` and `write`, and a terminal stopped by flow control with less room than the
/// line can still make the `write` wait.
fn report(line: &[u8]) {
    #[cfg(not(target_arch = "wasm32"))]
    {
        const _: () = assert!(LINE_CAPACITY <= 512); // POSIX `PIPE_BUF` is at least 512
        let mut fd = libc::pollfd {
            fd: 2,
            events: libc::POLLOUT,
            revents: 0,
        };
        // SAFETY: plain libc calls on a local `pollfd` and the line's bytes; SIGPIPE is
        // ignored first, so a closed pipe makes the write fail instead of killing the process.
        crate::sys::fd::ignore_sigpipe();
        unsafe {
            if libc::poll(&mut fd, 1, 0) == 1 && fd.revents & libc::POLLOUT != 0 {
                let _ = libc::write(2, line.as_ptr().cast(), line.len());
            }
        }
    }
    #[cfg(target_arch = "wasm32")]
    let _ = crate::sys::fd::write_fd_all(2, line);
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
/// it) instead of ending the instance. Only for a request that has a smaller fallback: the
/// room `<<Acc/binary, X/binary>>` reserves for later appends. Do not hold it across a point
/// where the process can yield.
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

fn failed(layout: core::alloc::Layout) -> *mut u8 {
    if TRYING.try_with(|t| t.get()).unwrap_or(false) {
        return core::ptr::null_mut();
    }
    out_of_memory(layout.size())
}

// SAFETY: forwards to `System`, which upholds the `GlobalAlloc` contract.
unsafe impl core::alloc::GlobalAlloc for FailStop {
    unsafe fn alloc(&self, layout: core::alloc::Layout) -> *mut u8 {
        #[cfg(test)]
        if fail_next::take(layout.size()) {
            return failed(layout);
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
        let p = unsafe { std::alloc::System.alloc_zeroed(layout) };
        if p.is_null() {
            return failed(layout);
        }
        p
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: core::alloc::Layout) {
        unsafe { std::alloc::System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: core::alloc::Layout, new_size: usize) -> *mut u8 {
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

    std::thread_local! {
        static AT_LEAST: Cell<usize> = const { Cell::new(usize::MAX) };
    }

    pub(crate) fn arm(bytes: usize) {
        AT_LEAST.with(|a| a.set(bytes));
    }

    /// Whether an allocation of `bytes` fails now (disarming it).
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
    /// Runs `test` in a child process of this test binary, where `child` ends it.
    fn in_child(test: &str, child: fn() -> !) -> std::process::Output {
        if std::env::var_os("BEAMRT_FATAL_CHILD").is_some() {
            child();
        }
        let exe = std::env::current_exe().unwrap();
        std::process::Command::new(exe)
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env("BEAMRT_FATAL_CHILD", "1")
            .output()
            .unwrap()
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
}
