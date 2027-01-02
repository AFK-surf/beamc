//! Dual-stack execution: per-process native stacks, the process <-> scheduler context
//! switch, the process entry trampoline and the OS-stack call thunks used by every
//! C-ABI runtime helper. Hand-written for x86-64 (System V) and AArch64 (AAPCS64 on
//! Linux, Darwin and OpenBSD; `x18` is never touched).
//!
//! # Register / stack contract with compiled code
//! * Pinned while BEAM code runs: x86-64 `r15 = ProcessCtx*`, `r14 = reds_left`,
//!   `r13 = heap_top`; AArch64 `x28`, `x27`, `x26`. All are callee-saved in the platform
//!   ABI. Compiled thunks store the heap and reductions in the context on entry and
//!   reload them before returning, after any GC or rescheduling.
//! * BEAM code runs on the process stack: initial logical size 2 KiB (`ctx.stack_limit`),
//!   inside a lazily committed virtual reservation (default 1 MiB, see
//!   [`STACK_RESERVE_DEFAULT`]). `beamrt_grow_stack` lowers the limit in O(1) — no copying,
//!   so frames may hold stack addresses (catch frames, frame pointers).
//! * Shared compiled thunks switch to the scheduler OS stack (`ctx.sched_os_sp`).
//!   Native Rust callers use the legacy C entries, which detect the current stack.
//! * Helpers that can suspend the process (yield, receive-wait, trapping BIFs) return the
//!   [`BLOCK`] sentinel from their Rust body. Compiled thunks resume via the saved
//!   scheduler continuation and native Rust callers switch out on their own stack.
//! * GC-capable helpers record `ctx.saved_pc` (return address into compiled code) and
//!   `ctx.saved_sp` (caller's stack pointer after return) as the stack-walk anchor, and
//!   spill the callee-saved registers that may hold `GcLocKind::PhysReg` roots
//!   (x86-64: `rbx, rbp, r12` = PhysReg 0..2; AArch64: `x19..x25` = PhysReg 0..6) into
//!   `Process::cs_regs`, reloading them after the GC.

use crate::mailbox::scan_layout as scan;
use crate::process::{
    ProcessCtx, OFF_CS_REGS, OFF_RESUME_ARGS, OFF_RESUME_FN, OFF_RET_VAL, OFF_SWITCH_SP,
    OFF_YIELD_REASON, Y_EXIT,
};
use crate::term::{export_fun_layout, local_fun_layout};
use beamc_core::abi;
use std::sync::Mutex;

/// Sentinel returned by a blocking helper body: "suspend the process, then call me again".
/// It is a boxed-tagged pointer to an impossible address, so never a valid term.
pub use beamc_wasm_abi::BLOCK;

/// Initial logical stack size for compiled BEAM code.
pub const STACK_INITIAL: usize = 2048;
/// Default per-process virtual stack reservation (committed lazily by the kernel).
pub const STACK_RESERVE_DEFAULT: usize = 1 << 20;
/// Rust-native bodies switching out closer than this to the reservation bottom abort
/// (compiled code is bounded by `ctx.stack_limit` checks instead).
pub(crate) const STACK_LOW_WATER: usize = 16 * 1024;
const MAILBOX_OFFSET: usize = core::mem::offset_of!(crate::process::Process, mbox);

/// Mask matching exactly word-only immediates (`TAG_ATOM`, `TERM_NIL`, `TAG_SMALL`)
/// via `(term & WORD_IMMED_MASK) == WORD_IMMED_MASK`. Excludes `TAG_PID`, `TAG_PORT`,
/// `TAG_CATCH`, and all non-immediate primary tags so exact equality (`=:=`) can reject
/// mismatches without consulting the OS-stack resolver for external pid/port aliases.
const WORD_IMMED_MASK: u64 = abi::TAG_ATOM;
const TUPLE_SECOND_WORD: usize =
    crate::term::cmp_fast_layout::FIRST_WORD + core::mem::size_of::<u64>();

const _: () = {
    assert!(WORD_IMMED_MASK == 0x0B);
    assert!((abi::TAG_ATOM & WORD_IMMED_MASK) == WORD_IMMED_MASK);
    assert!((abi::TERM_NIL & WORD_IMMED_MASK) == WORD_IMMED_MASK);
    assert!((abi::TAG_SMALL & WORD_IMMED_MASK) == WORD_IMMED_MASK);
    assert!((abi::TAG_PID & WORD_IMMED_MASK) != WORD_IMMED_MASK);
    assert!((abi::TAG_PORT & WORD_IMMED_MASK) != WORD_IMMED_MASK);
    assert!((abi::TAG_CATCH & WORD_IMMED_MASK) != WORD_IMMED_MASK);
    assert!((abi::TAG_PRIMARY_HEADER & WORD_IMMED_MASK) != WORD_IMMED_MASK);
    assert!((abi::TAG_PRIMARY_LIST & WORD_IMMED_MASK) != WORD_IMMED_MASK);
    assert!((abi::TAG_PRIMARY_BOXED & WORD_IMMED_MASK) != WORD_IMMED_MASK);
    assert!(MAILBOX_OFFSET < 4096);
    assert!(
        core::mem::offset_of!(crate::process::ProcCell, sh)
            + core::mem::offset_of!(crate::process::Shared, prio_hint)
            < 4096
    );
    assert!(core::mem::align_of::<crate::process::Shared>() == 64);
    assert!(core::mem::size_of::<crate::process::Shared>() <= 192);
    assert!(
        core::mem::offset_of!(crate::process::Shared, inbound)
            + core::mem::size_of::<crate::mailbox::SignalQueue>()
            <= 64
    );
    assert!(
        core::mem::offset_of!(crate::process::Shared, home)
            + core::mem::size_of::<std::sync::atomic::AtomicUsize>()
            <= 64
    );
    assert!(core::mem::offset_of!(crate::process::Shared, prio_hint) == 64);
    assert!(core::mem::size_of::<std::sync::atomic::AtomicUsize>() == 8);
    assert!(core::mem::align_of::<std::sync::atomic::AtomicUsize>() == 8);
    let inbound_state_off = core::mem::offset_of!(crate::process::ProcCell, sh)
        + core::mem::offset_of!(crate::process::Shared, inbound)
        + crate::mailbox::scan_layout::INBOUND_STATE;
    assert!(inbound_state_off.is_multiple_of(8));
    assert!(inbound_state_off < 4096);
};

const DIRECT_ID_LENGTH: u32 = 13;
const DIRECT_ID_NEX: u32 = 22;
const DIRECT_ID_EQX: u32 = 23;
const DIRECT_ID_NOT: u32 = 30;
const DIRECT_ID_SELF: u32 = 38;
const DIRECT_ID_GET1: u32 = 41;
const DIRECT_ID_PUT2: u32 = 42;
const DIRECT_ID_ERASE1: u32 = 44;
const DIRECT_FAST_MASK: u64 = (1u64 << DIRECT_ID_LENGTH)
    | (1u64 << DIRECT_ID_NEX)
    | (1u64 << DIRECT_ID_EQX)
    | (1u64 << DIRECT_ID_NOT)
    | (1u64 << DIRECT_ID_SELF)
    | (1u64 << DIRECT_ID_GET1)
    | (1u64 << DIRECT_ID_PUT2)
    | (1u64 << DIRECT_ID_ERASE1);
const DIRECT_ID_HD: u32 = 161;
const DIRECT_LEAF_BASE: u32 = 157;
const DIRECT_LEAF_SPAN: u32 = 24; // 157..=180
const DIRECT_LEAF_MASK: u32 = (1u32 << (157 - DIRECT_LEAF_BASE))
    | (1u32 << (159 - DIRECT_LEAF_BASE))
    | (1u32 << (160 - DIRECT_LEAF_BASE))
    | (1u32 << (DIRECT_ID_HD - DIRECT_LEAF_BASE))
    | (1u32 << (162 - DIRECT_LEAF_BASE))
    | (1u32 << (165 - DIRECT_LEAF_BASE))
    | (1u32 << (166 - DIRECT_LEAF_BASE))
    | (1u32 << (168 - DIRECT_LEAF_BASE))
    | (1u32 << (172 - DIRECT_LEAF_BASE))
    | (1u32 << (174 - DIRECT_LEAF_BASE))
    | (1u32 << (175 - DIRECT_LEAF_BASE))
    | (1u32 << (176 - DIRECT_LEAF_BASE))
    | (1u32 << (177 - DIRECT_LEAF_BASE))
    | (1u32 << (179 - DIRECT_LEAF_BASE))
    | (1u32 << (180 - DIRECT_LEAF_BASE));
const DIRECT_TERM_TRUE: u64 = crate::term::Eterm::TRUE.0;
const DIRECT_TERM_FALSE: u64 = crate::term::Eterm::FALSE.0;
const CONS_HEAD_OFF: i32 = -(abi::TAG_PRIMARY_LIST as i32);
const CONS_TAIL_OFF: i32 = 8 - abi::TAG_PRIMARY_LIST as i32;

const _: () = {
    const fn eq_str(a: &str, b: &str) -> bool {
        let (a, b) = (a.as_bytes(), b.as_bytes());
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        while i < a.len() {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }
    const fn check_direct(id: usize, m: &str, f: &str, a: u8) {
        let mfas = beamc_core::abi_names::direct_bif::MFAS;
        assert!(eq_str(mfas[id].0, m));
        assert!(eq_str(mfas[id].1, f));
        assert!(mfas[id].2 == a);
    }
    check_direct(DIRECT_ID_LENGTH as usize, "erlang", "length", 1);
    check_direct(DIRECT_ID_NEX as usize, "erlang", "=/=", 2);
    check_direct(DIRECT_ID_EQX as usize, "erlang", "=:=", 2);
    check_direct(DIRECT_ID_NOT as usize, "erlang", "not", 1);
    check_direct(DIRECT_ID_SELF as usize, "erlang", "self", 0);
    check_direct(DIRECT_ID_GET1 as usize, "erlang", "get", 1);
    check_direct(DIRECT_ID_PUT2 as usize, "erlang", "put", 2);
    check_direct(DIRECT_ID_ERASE1 as usize, "erlang", "erase", 1);
    check_direct(157, "erlang", "byte_size", 1);
    check_direct(159, "erlang", "tuple_size", 1);
    check_direct(160, "erlang", "map_size", 1);
    check_direct(DIRECT_ID_HD as usize, "erlang", "hd", 1);
    check_direct(162, "erlang", "tl", 1);
    check_direct(165, "erlang", "is_atom", 1);
    check_direct(166, "erlang", "is_binary", 1);
    check_direct(168, "erlang", "is_boolean", 1);
    check_direct(172, "erlang", "is_integer", 1);
    check_direct(174, "erlang", "is_list", 1);
    check_direct(175, "erlang", "is_map", 1);
    check_direct(176, "erlang", "is_number", 1);
    check_direct(177, "erlang", "is_pid", 1);
    check_direct(179, "erlang", "is_reference", 1);
    check_direct(180, "erlang", "is_tuple", 1);
};

#[cfg(target_os = "linux")]
pub use crate::sys::memory::resident_pages;

/// A process stack: a fixed virtual reservation `[lo, hi)` inside a slab.
pub struct Stack {
    pub lo: usize,
    pub hi: usize,
    class: usize,
    slab: usize,
}

unsafe impl Send for Stack {}

/// Maximum stacks per slab mapping. Slabs are the unit of mmap and of page
/// release, so 1M processes need ~62k mappings and teardown costs one `madvise` per slab.
const SLAB_STACKS: usize = 16;

fn stacks_per_slab(reserve: usize) -> usize {
    if cfg!(target_os = "openbsd") {
        // A single stack may exceed the usual slab size. Keep that mapping
        // to one stack because OpenBSD charges its full size to RLIMIT_DATA.
        (SLAB_STACKS * STACK_RESERVE_DEFAULT / reserve).clamp(1, SLAB_STACKS)
    } else {
        SLAB_STACKS
    }
}

/// Free stacks kept warm (pages left committed) per size class before slabs are released.
const HOT_STACKS: usize = 512;

struct Slab {
    base: usize,
    free: usize,
    /// Pages may be resident (some stack was used since the last release).
    touched: bool,
}

struct Pool {
    reserve: usize,
    slabs: Vec<Slab>,
    free: Vec<Stack>,
}

static POOLS: Mutex<Vec<Pool>> = Mutex::new(Vec::new());

/// Number of slab page releases (`madvise`) performed (observability / tests).
pub static SLAB_RELEASES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// The lowest address a process stack may start at. Compiled code checks its stack with
/// `sp - (frame + slack)` against `stack_limit`, with a frame below `2^31` bytes and a slack of
/// at most 64 bytes; a stack starting at or above this address keeps that subtraction from
/// wrapping. The proofs rely on it (`proofs/README.md` `R-STACK`).
pub const MIN_STACK_LO: usize = (1 << 31) + 64;

/// Whether a stack whose lowest usable address is `lo` is one compiled code can run on.
pub fn stack_lo_supported(lo: usize) -> bool {
    lo >= MIN_STACK_LO
}

/// Allocates a process stack with at least `reserve` bytes of virtual space.
///
/// Ends the instance ([`crate::fatal::stack_too_low`]) if the system maps a stack slab below
/// [`MIN_STACK_LO`]; every stack of a slab starts at or above the slab's first usable address.
pub fn alloc_stack(reserve: usize) -> Stack {
    try_alloc_stack(reserve).unwrap_or_else(|| {
        // What could not be mapped is a slab of the stack's class.
        let class = reserve.max(64 * 1024).next_power_of_two();
        crate::fatal::out_of_memory(class * stacks_per_slab(class))
    })
}

/// [`alloc_stack`], or `None` when a new slab cannot be reserved (`sys::memory::reserve_stack_slab`):
/// a spawn from Erlang code then raises `system_limit` (`scheduler::try_spawn_compiled`).
pub fn try_alloc_stack(reserve: usize) -> Option<Stack> {
    #[cfg(test)]
    if REFUSE_STACKS.with(core::cell::Cell::get) {
        return None;
    }
    let reserve = reserve.max(64 * 1024).next_power_of_two();
    let mut pools = POOLS.lock().unwrap_or_else(|e| e.into_inner());
    let class = match pools.iter().position(|p| p.reserve == reserve) {
        Some(i) => i,
        None => {
            crate::account::allocations::cache_push(&mut pools, Pool {
                reserve,
                slabs: Vec::new(),
                free: Vec::new(),
            });
            pools.len() - 1
        }
    };
    let pool = &mut pools[class];
    let s = match pool.free.pop() {
        Some(s) => s,
        None => {
            let capacity = stacks_per_slab(reserve);
            let (mut base, mut guard) = crate::sys::memory::reserve_stack_slab(reserve, capacity, 0)?;
            if !stack_lo_supported(base + guard) {
                // Systems that place anonymous mappings at random (OpenBSD) may, rarely, pick
                // an address this low: map once more asking for one at the bound.
                // SAFETY: the slab was just mapped and none of its stacks was handed out.
                unsafe { crate::sys::memory::unmap_stack_slab(base, reserve * capacity) };
                (base, guard) =
                    crate::sys::memory::reserve_stack_slab(reserve, capacity, MIN_STACK_LO)?;
                if !stack_lo_supported(base + guard) {
                    crate::fatal::stack_too_low(base + guard);
                }
            }
            let slab = pool.slabs.len();
            crate::account::allocations::cache_push(&mut pool.slabs, Slab {
                base,
                free: capacity,
                touched: false,
            });
            for i in (1..capacity).rev() {
                let lo = base + i * reserve;
                crate::account::allocations::cache_push(&mut pool.free, Stack {
                    lo: lo + guard,
                    hi: lo + reserve,
                    class,
                    slab,
                });
            }
            Stack {
                lo: base + guard,
                hi: base + reserve,
                class,
                slab,
            }
        }
    };
    let slab = &mut pool.slabs[s.slab];
    slab.free -= 1;
    slab.touched = true;
    Some(s)
}

// Makes `try_alloc_stack` fail on this thread, so a test reaches the refusal without filling the
// address space. It is a scheduler thread, which other tests' processes share: a test sets it
// and clears it without yielding in between.
#[cfg(test)]
thread_local! {
    pub(crate) static REFUSE_STACKS: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Returns a stack to its pool. When a whole slab becomes free and enough warm stacks are
/// cached, the slab's pages are released to the OS with a single `madvise`.
///
/// The pool lock is held across that `madvise`: every stack of the slab is on the free list
/// at that point, so releasing the lock first would let a concurrent `alloc_stack` hand one
/// of them to a live process while its pages are being zeroed.
pub fn free_stack(s: Stack) {
    let mut pools = POOLS.lock().unwrap_or_else(|e| e.into_inner());
    let pool = &mut pools[s.class];
    let reserve = pool.reserve;
    let slab_idx = s.slab;
    crate::account::allocations::cache_push(&mut pool.free, s);
    let hot = pool.free.len();
    let slab = &mut pool.slabs[slab_idx];
    slab.free += 1;
    let capacity = stacks_per_slab(reserve);
    if slab.free == capacity && slab.touched && hot > HOT_STACKS {
        slab.touched = false;
        let base = slab.base;
        // `pools` stays locked until the pages are released (see above).
        SLAB_RELEASES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        unsafe { crate::sys::memory::release_stack_pages(base, reserve * capacity) };
    }
    drop(pools);
}

impl Stack {
    /// Sanity check at every switch-out of a Rust-native body: the deepest point we can
    /// observe must stay clear of the reservation bottom.
    pub fn sp_ok(&self, sp: usize) -> bool {
        // Final switch-outs of exiting processes may happen from the OS stack: not checked.
        sp < self.lo || sp >= self.hi || sp >= self.lo + STACK_LOW_WATER
    }
}

/// Prepares a fresh stack so that the first `beamrt_ctx_switch_in` "returns" into the
/// process trampoline, which calls `entry(ctx)`. Returns the initial `switch_sp`.
///
/// # Safety
/// `stack` must be an unused reservation and `ctx` must outlive the process.
pub unsafe fn init_stack(stack: &Stack, ctx: *mut ProcessCtx, entry: usize) -> usize {
    let top = stack.hi & !15;
    // AArch64 restores SP to the synthetic frame's top before the first call.
    // OpenBSD checks that SP itself is mapped as a stack on an instruction fault.
    #[cfg(all(target_os = "openbsd", target_arch = "aarch64"))]
    let top = top - 16;
    #[cfg(target_arch = "x86_64")]
    {
        // [sp] r15=ctx, r14, r13, r12=entry, rbx, rbp, ret=trampoline, pad(16)
        let sp = top - 72;
        let w = sp as *mut usize;
        *w = ctx as usize; // r15
        *w.add(1) = 0; // r14
        *w.add(2) = 0; // r13
        *w.add(3) = entry; // r12
        *w.add(4) = 0; // rbx
        *w.add(5) = 0; // rbp
        *w.add(6) = beamrt_process_trampoline as *const () as usize;
        *w.add(7) = 0;
        *w.add(8) = 0;
        sp
    }
    #[cfg(target_arch = "aarch64")]
    {
        // 160-byte save area: x19..x30 at [0..96), d8..d15 at [96..160).
        let sp = top - 160;
        let w = sp as *mut usize;
        for i in 0..20 {
            *w.add(i) = 0;
        }
        *w = entry; // x19
        *w.add(9) = ctx as usize; // x28
        *w.add(11) = beamrt_process_trampoline as *const () as usize; // x30
        sp
    }
}

// ------------------------------------------------------------------------------------------
// Context switch
// ------------------------------------------------------------------------------------------

// Naked thunks outside this module need only the symbol, never the Rust
// function. Keep the actual switch private to the native driver.
#[cfg(target_arch = "x86_64")]
macro_rules! call_out { () => { "call beamrt_ctx_switch_out" }; }
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
macro_rules! call_out { () => { "bl _beamrt_ctx_switch_out" }; }
#[cfg(all(target_arch = "aarch64", not(target_os = "macos")))]
macro_rules! call_out { () => { "bl beamrt_ctx_switch_out" }; }
pub(crate) use call_out;

/// A single invocation of a process-stack adapter. Only owned, movable
/// state and the process address may live across a step boundary.
pub(crate) enum Step<T> {
    Suspend,
    Call(usize),
    Done(T),
}

type Enter = unsafe fn(*mut ProcessCtx, usize) -> u64;

/// A thread may disappear (including its TLS) at either suspension point.
/// LLVM may cache a TLS address across *any* call, even if it reloads the
/// value. Keep TLS accesses in the callee and make the call opaque even
/// under LTO. No Rust scope guard or thread pointer in this frame.
///
/// The optional word is the result of the previous compiled call.
/// SAFETY: ctx is the running process, Call names a valid x-entry.
#[inline(always)]
pub(crate) unsafe fn drive<T, F: FnMut(Option<u64>) -> Step<T>>(
    ctx: *mut ProcessCtx, enter: Option<Enter>, mut step: F,
) -> T {
    let mut done = None;
    let mut invoke = |result| match step(result) {
        Step::Suspend => {
            let p = unsafe { crate::process::from_ctx(ctx) };
            #[cfg(test)]
            assert!(!p.in_bif, "a builtin suspended its caller");
            if matches!(p.dirty, Some(crate::process::DirtyCall::Job { .. })) {
                p.yield_reason = crate::process::Y_DIRTY;
            }
            Step::Suspend
        }
        Step::Call(entry) => Step::Call(entry),
        Step::Done(value) => {
            done = Some(value);
            Step::Done(())
        }
    };
    unsafe { beamrt_drive(ctx, enter, &mut invoke) };
    done.unwrap()
}

// One symbol for every adapter, checked by driver_has_no_thread_local_access.
// Keep the vtable opaque to interprocedural optimization even with LTO.
#[inline(never)]
#[no_mangle]
unsafe fn beamrt_drive(
    ctx: *mut ProcessCtx, enter: Option<Enter>, step: &mut dyn FnMut(Option<u64>) -> Step<()>,
) {
    let next = core::hint::black_box(step);
    let mut result = None;
    loop {
        match next(result.take()) {
            Step::Suspend => unsafe { beamrt_ctx_switch_out(ctx) },
            Step::Call(entry) => result = Some(unsafe { enter.expect("compiled entry adapter")(ctx, entry) }),
            Step::Done(()) => return,
        }
    }
}

#[cfg(any(test, feature = "test-process"))]
pub(crate) unsafe fn suspend(ctx: *mut ProcessCtx) {
    let mut first = true;
    unsafe {
        drive(ctx, None, |_| if core::mem::take(&mut first) { Step::Suspend } else { Step::Done(()) })
    }
}

/// A terminal action has no continuation and leaves no state to resume.
pub(crate) unsafe fn discard(ctx: *mut ProcessCtx) -> ! {
    #[cfg(test)]
    assert!(!unsafe { crate::process::from_ctx(ctx) }.in_bif, "a builtin discarded its caller");
    unsafe { beamrt_ctx_switch_out(ctx) };
    unreachable!("discarded stack resumed")
}

/// Scheduler -> process. Saves the scheduler's callee-saved registers on its OS stack,
/// publishes that stack pointer in `ctx.sched_os_sp` and resumes the process at
/// `switch_sp`. Returns when the process switches out.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_ctx_switch_in(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "mov [rdi + {os_sp}], rsp",
        "mov rsp, [rdi + {sw_sp}]",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        sw_sp = const OFF_SWITCH_SP,
    )
}

/// Process -> scheduler. Saves the process callee-saved registers on the process stack
/// (`switch_sp`) and resumes the scheduler inside `beamrt_ctx_switch_in`.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
unsafe extern "C" fn beamrt_ctx_switch_out(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "mov [rdi + {sw_sp}], rsp",
        "mov rsp, [rdi + {os_sp}]",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        sw_sp = const OFF_SWITCH_SP,
    )
}

/// First code a process runs: loads the pinned registers and calls `entry(ctx)`; when it
/// returns, records the result and switches out for good.
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_process_trampoline() {
    core::arch::naked_asm!(
        "mov rdi, r15",
        "mov r14, [r15 + {reds}]",
        "mov r13, [r15 + {htop}]",
        "call r12",
        "mov [r15 + {ret}], rax",
        "mov qword ptr [r15 + {reason}], {exit}",
        "mov rdi, r15",
        "call {out}",
        "ud2",
        reds = const abi::CTX_OFF_REDS_LEFT,
        htop = const abi::CTX_OFF_HEAP_TOP,
        ret = const OFF_RET_VAL,
        reason = const OFF_YIELD_REASON,
        exit = const Y_EXIT,
        out = sym beamrt_ctx_switch_out,
    )
}

#[cfg(target_arch = "aarch64")]
macro_rules! a64_save {
    () => {
        concat!(
            "sub sp, sp, #160\n",
            "stp x19, x20, [sp, #0]\n",
            "stp x21, x22, [sp, #16]\n",
            "stp x23, x24, [sp, #32]\n",
            "stp x25, x26, [sp, #48]\n",
            "stp x27, x28, [sp, #64]\n",
            "stp x29, x30, [sp, #80]\n",
            "stp d8, d9, [sp, #96]\n",
            "stp d10, d11, [sp, #112]\n",
            "stp d12, d13, [sp, #128]\n",
            "stp d14, d15, [sp, #144]\n",
        )
    };
}

#[cfg(target_arch = "aarch64")]
macro_rules! a64_restore {
    () => {
        concat!(
            "ldp x19, x20, [sp, #0]\n",
            "ldp x21, x22, [sp, #16]\n",
            "ldp x23, x24, [sp, #32]\n",
            "ldp x25, x26, [sp, #48]\n",
            "ldp x27, x28, [sp, #64]\n",
            "ldp x29, x30, [sp, #80]\n",
            "ldp d8, d9, [sp, #96]\n",
            "ldp d10, d11, [sp, #112]\n",
            "ldp d12, d13, [sp, #128]\n",
            "ldp d14, d15, [sp, #144]\n",
            "add sp, sp, #160\n",
            "ret\n",
        )
    };
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_ctx_switch_in(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        a64_save!(),
        "mov x9, sp",
        "str x9, [x0, #{os_sp}]",
        "ldr x9, [x0, #{sw_sp}]",
        "mov sp, x9",
        a64_restore!(),
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        sw_sp = const OFF_SWITCH_SP,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
unsafe extern "C" fn beamrt_ctx_switch_out(ctx: *mut ProcessCtx) {
    core::arch::naked_asm!(
        a64_save!(),
        "mov x9, sp",
        "str x9, [x0, #{sw_sp}]",
        "ldr x9, [x0, #{os_sp}]",
        "mov sp, x9",
        a64_restore!(),
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        sw_sp = const OFF_SWITCH_SP,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_process_trampoline() {
    core::arch::naked_asm!(
        "mov x0, x28",
        "ldr x27, [x28, #{reds}]",
        "ldr x26, [x28, #{htop}]",
        "blr x19",
        "str x0, [x28, #{ret}]",
        "mov x9, #{exit}",
        "str x9, [x28, #{reason}]",
        "mov x0, x28",
        "bl {out}",
        "brk #1",
        reds = const abi::CTX_OFF_REDS_LEFT,
        htop = const abi::CTX_OFF_HEAP_TOP,
        ret = const OFF_RET_VAL,
        reason = const OFF_YIELD_REASON,
        exit = const Y_EXIT,
        out = sym beamrt_ctx_switch_out,
    )
}

// ------------------------------------------------------------------------------------------
// OS-stack thunks
// ------------------------------------------------------------------------------------------

/// Defines `#[no_mangle] extern "C" fn $name(args) -> u64` that runs `$imp` on the
/// scheduler OS stack.
#[macro_export]
#[doc(hidden)]
macro_rules! os_thunk {
    ($(#[$m:meta])* $name:ident => $imp:path; ($($arg:ident : $ty:ty),*)) => {
        $(#[$m])*
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name($($arg: $ty),*) -> u64 {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "push rbp",
                "mov rbp, rsp",
                "mov rax, [rdi + {lo}]",
                "cmp rsp, rax",
                "jb 2f",
                "mov rax, [rdi + {hi}]",
                "cmp rsp, rax",
                "jae 2f",
                "mov rax, [rdi + {os_sp}]",
                "test rax, rax",
                "jz 2f",
                "mov rsp, rax",
                "2:",
                "and rsp, -16",
                "call {imp}",
                "mov rsp, rbp",
                "pop rbp",
                "ret",
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "stp x29, x30, [sp, #-16]!",
                "mov x29, sp",
                "ldr x9, [x0, #{lo}]",
                "cmp x29, x9",
                "b.lo 2f",
                "ldr x9, [x0, #{hi}]",
                "cmp x29, x9",
                "b.hs 2f",
                "ldr x9, [x0, #{os_sp}]",
                "cbz x9, 2f",
                "and x9, x9, #0xfffffffffffffff0",
                "mov sp, x9",
                "2:",
                "bl {imp}",
                "mov sp, x29",
                "ldp x29, x30, [sp], #16",
                "ret",
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
            );
        }
    };
}

/// Like [`os_thunk!`] but records the stack-walk anchor (`saved_pc`/`saved_sp`) and spills
/// the PhysReg-root registers to `Process::cs_regs`, reloading them afterwards (they may
/// have been updated by the GC).
#[macro_export]
#[doc(hidden)]
macro_rules! gc_thunk {
    ($(#[$m:meta])* $name:ident, $legacy:ident => $imp:path; ($($arg:ident : $ty:ty),*)) => {
        #[unsafe(naked)]
        #[doc(hidden)]
        pub unsafe extern "C" fn $legacy($($arg: $ty),*) -> u64 {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "mov rax, [rsp]",
                "mov [rdi + {spc}], rax",
                "lea rax, [rsp + 8]",
                "mov [rdi + {ssp}], rax",
                "mov [rdi + {cs}], rbx",
                "mov [rdi + {cs} + 8], rbp",
                "mov [rdi + {cs} + 16], r12",
                "push rbp",
                "push rbx",
                "mov rbp, rsp",
                "mov rbx, rdi",
                "mov rax, [rdi + {lo}]",
                "cmp rsp, rax",
                "jb 2f",
                "mov rax, [rdi + {hi}]",
                "cmp rsp, rax",
                "jae 2f",
                "mov rax, [rdi + {os_sp}]",
                "test rax, rax",
                "jz 2f",
                "mov rsp, rax",
                "2:",
                "and rsp, -16",
                "call {imp}",
                "mov rsp, rbp",
                "add rsp, 16",
                "mov rbp, [rbx + {cs} + 8]",
                "mov r12, [rbx + {cs} + 16]",
                "mov rbx, [rbx + {cs}]",
                "ret",
                spc = const beamc_core::abi::CTX_OFF_SAVED_PC,
                ssp = const beamc_core::abi::CTX_OFF_SAVED_SP,
                cs = const $crate::process::OFF_CS_REGS,
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "str x30, [x0, #{spc}]",
                "mov x9, sp",
                "str x9, [x0, #{ssp}]",
                "add x9, x0, #{cs}",
                "stp x19, x20, [x9, #0]",
                "stp x21, x22, [x9, #16]",
                "stp x23, x24, [x9, #32]",
                "str x25, [x9, #48]",
                "stp x29, x30, [sp, #-32]!",
                "str x19, [sp, #16]",
                "mov x29, sp",
                "mov x19, x0",
                "ldr x9, [x0, #{lo}]",
                "cmp x29, x9",
                "b.lo 2f",
                "ldr x9, [x0, #{hi}]",
                "cmp x29, x9",
                "b.hs 2f",
                "ldr x9, [x0, #{os_sp}]",
                "cbz x9, 2f",
                "and x9, x9, #0xfffffffffffffff0",
                "mov sp, x9",
                "2:",
                "bl {imp}",
                "mov sp, x29",
                "add x9, x19, #{cs}",
                "ldp x20, x21, [x9, #8]",
                "ldp x22, x23, [x9, #24]",
                "ldp x24, x25, [x9, #40]",
                "ldr x19, [x9, #0]",
                "ldp x29, x30, [sp], #32",
                "ret",
                spc = const beamc_core::abi::CTX_OFF_SAVED_PC,
                ssp = const beamc_core::abi::CTX_OFF_SAVED_SP,
                cs = const $crate::process::OFF_CS_REGS,
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
            );
        }
        $(#[$m])*
        ///
        /// Dual-mode entry: on the process stack (Rust-native callers) it records the walk
        /// anchor like the legacy thunk; on the scheduler OS stack (beamc code, which already
        /// stored `saved_pc`/`saved_sp`) the body runs in place.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name($($arg: $ty),*) -> u64 {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "mov rax, [rdi + {lo}]",
                "cmp rsp, rax",
                "jb 2f",
                "mov rax, [rdi + {hi}]",
                "cmp rsp, rax",
                "jae 2f",
                "jmp {legacy}",
                "2:",
                "push rbp",
                "mov rbp, rsp",
                "and rsp, -16",
                "call {imp}",
                "mov rsp, rbp",
                "pop rbp",
                "ret",
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                legacy = sym $legacy,
                imp = sym $imp,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "ldr x9, [x0, #{lo}]",
                "mov x10, sp",
                "cmp x10, x9",
                "b.lo 2f",
                "ldr x9, [x0, #{hi}]",
                "cmp x10, x9",
                "b.hs 2f",
                "b {legacy}",
                "2:",
                "stp x29, x30, [sp, #-16]!",
                "mov x29, sp",
                "bl {imp}",
                "ldp x29, x30, [sp], #16",
                "ret",
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                legacy = sym $legacy,
                imp = sym $imp,
            );
        }
    };
}

/// Like [`os_thunk!`] for helpers that may suspend the process (at most 4 arguments).
/// The Rust body returns [`BLOCK`] after setting `Process::yield_reason`; the thunk then
/// switches out on the process stack and calls the body again once resumed.
#[macro_export]
#[doc(hidden)]
macro_rules! blocking_thunk {
    ($(#[$m:meta])* $name:ident, $legacy:ident => $imp:path; ($($arg:ident : $ty:ty),*) $(; $kind:ident)?) => {
        #[unsafe(naked)]
        #[doc(hidden)]
        pub unsafe extern "C" fn $legacy($($arg: $ty),*) -> u64 {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "mov rax, [rsp]",
                "mov [rdi + {spc}], rax",
                "lea rax, [rsp + 8]",
                "mov [rdi + {ssp}], rax",
                "mov [rdi + {cs}], rbx",
                "mov [rdi + {cs} + 8], rbp",
                "mov [rdi + {cs} + 16], r12",
                "push rbp",
                "mov rbp, rsp",
                "push rbx",
                "push r12",
                "push r13",
                "push r14",
                "mov rbx, rdi",
                "mov r12, rsi",
                "mov r13, rdx",
                "mov r14, rcx",
                "3:",
                "mov rdi, rbx",
                "mov rsi, r12",
                "mov rdx, r13",
                "mov rcx, r14",
                "mov rax, [rbx + {lo}]",
                "cmp rsp, rax",
                "jb 2f",
                "mov rax, [rbx + {hi}]",
                "cmp rsp, rax",
                "jae 2f",
                "mov rax, [rbx + {os_sp}]",
                "test rax, rax",
                "jz 2f",
                "mov rsp, rax",
                "2:",
                "and rsp, -16",
                "call {imp}",
                "lea rsp, [rbp - 32]",
                "cmp rax, -2",
                "jne 4f",
                "mov rdi, rbx",
                $crate::asm_ctx::call_out!(),
                "jmp 3b",
                "4:",
                "pop r14",
                "pop r13",
                "add rsp, 24",
                "mov rbp, [rbx + {cs} + 8]",
                "mov r12, [rbx + {cs} + 16]",
                "mov rbx, [rbx + {cs}]",
                "ret",
                spc = const beamc_core::abi::CTX_OFF_SAVED_PC,
                ssp = const beamc_core::abi::CTX_OFF_SAVED_SP,
                cs = const $crate::process::OFF_CS_REGS,
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "str x30, [x0, #{spc}]",
                "mov x9, sp",
                "str x9, [x0, #{ssp}]",
                "add x9, x0, #{cs}",
                "stp x19, x20, [x9, #0]",
                "stp x21, x22, [x9, #16]",
                "stp x23, x24, [x9, #32]",
                "str x25, [x9, #48]",
                "stp x29, x30, [sp, #-48]!",
                "mov x29, sp",
                "stp x19, x20, [sp, #16]",
                "stp x21, x22, [sp, #32]",
                "mov x19, x0",
                "mov x20, x1",
                "mov x21, x2",
                "mov x22, x3",
                "3:",
                "mov x0, x19",
                "mov x1, x20",
                "mov x2, x21",
                "mov x3, x22",
                "ldr x9, [x19, #{lo}]",
                "cmp x29, x9",
                "b.lo 2f",
                "ldr x9, [x19, #{hi}]",
                "cmp x29, x9",
                "b.hs 2f",
                "ldr x9, [x19, #{os_sp}]",
                "cbz x9, 2f",
                "and x9, x9, #0xfffffffffffffff0",
                "mov sp, x9",
                "2:",
                "bl {imp}",
                "mov sp, x29",
                "cmn x0, #2",
                "b.ne 4f",
                "mov x0, x19",
                $crate::asm_ctx::call_out!(),
                "b 3b",
                "4:",
                "add x9, x19, #{cs}",
                "ldp x20, x21, [x9, #8]",
                "ldp x22, x23, [x9, #24]",
                "ldp x24, x25, [x9, #40]",
                "ldr x19, [x9, #0]",
                "ldp x29, x30, [sp], #48",
                "ret",
                spc = const beamc_core::abi::CTX_OFF_SAVED_PC,
                ssp = const beamc_core::abi::CTX_OFF_SAVED_SP,
                cs = const $crate::process::OFF_CS_REGS,
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
            );
        }
        $(#[$m])*
        ///
        /// Dual-mode entry: on the process stack (Rust-native callers) it behaves like the
        /// legacy thunk (switches out on the process stack). On the scheduler OS stack (beamc
        /// code) the body runs in place; when it returns [`BLOCK`] the process is suspended with
        /// this helper (and its arguments) as the resume continuation, see
        /// [`beamrt_t2_suspend`].
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name($($arg: $ty),*) -> u64 {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "0:",
                "mov rax, [rdi + {lo}]",
                "cmp rsp, rax",
                "jb 2f",
                "mov rax, [rdi + {hi}]",
                "cmp rsp, rax",
                "jae 2f",
                "jmp {legacy}",
                "2:",
                "push rbp",
                "mov rbp, rsp",
                "push rbx",
                "push r12",
                "mov rbx, rdi",
                "mov [rdi + {ra}], rsi",
                "mov [rdi + {ra} + 8], rdx",
                "mov [rdi + {ra} + 16], rcx",
                "and rsp, -16",
                "call {imp}",
                "lea rsp, [rbp - 16]",
                "cmp rax, -2",
                "jne 4f",
                "lea rax, [rip + 0b]",
                "mov [rbx + {rf}], rax",
                "mov rdi, rbx",
                "pop r12",
                "pop rbx",
                "pop rbp",
                "jmp {suspend}",
                "4:",
                "pop r12",
                "pop rbx",
                "pop rbp",
                "ret",
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                ra = const $crate::process::OFF_RESUME_ARGS,
                rf = const $crate::process::OFF_RESUME_FN,
                legacy = sym $legacy,
                imp = sym $imp,
                suspend = sym $crate::asm_ctx::beamrt_t2_suspend,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "0:",
                "ldr x9, [x0, #{lo}]",
                "mov x10, sp",
                "cmp x10, x9",
                "b.lo 2f",
                "ldr x9, [x0, #{hi}]",
                "cmp x10, x9",
                "b.hs 2f",
                "b {legacy}",
                "2:",
                "stp x29, x30, [sp, #-32]!",
                "mov x29, sp",
                "str x19, [sp, #16]",
                "mov x19, x0",
                "str x1, [x0, #{ra}]",
                "str x2, [x0, #{ra} + 8]",
                "str x3, [x0, #{ra} + 16]",
                "bl {imp}",
                "cmn x0, #2",
                "b.ne 4f",
                "adr x9, 0b",
                "str x9, [x19, #{rf}]",
                "mov x0, x19",
                "ldr x19, [sp, #16]",
                "ldp x29, x30, [sp], #32",
                "b {suspend}",
                "4:",
                "ldr x19, [sp, #16]",
                "ldp x29, x30, [sp], #32",
                "ret",
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                ra = const $crate::process::OFF_RESUME_ARGS,
                rf = const $crate::process::OFF_RESUME_FN,
                legacy = sym $legacy,
                imp = sym $imp,
                suspend = sym $crate::asm_ctx::beamrt_t2_suspend,
            );
        }
    };
}

// ------------------------------------------------------------------------------------------
// beamc calling convention (helpers entered on the scheduler OS stack)
// ------------------------------------------------------------------------------------------
//
// A compiled call enters a shared thunk with the native ABI argument registers already
// set. The thunk saves heap_top/reds_left and records the process SP and the compiled
// call's return address. The latter identifies the exact StackMap and Pcln entry.
// Every value live across the call occupies a frame slot, as checked by regalloc.
//
// A helper that must suspend the process therefore cannot switch out "in place" (its frames
// live on the shared OS stack). Instead `beamrt_t2_suspend` writes a fake switch frame below
// `saved_sp` on the process stack whose return address is the resume stub (label `5`): when
// the scheduler switches the process back in, the stub re-invokes `resume_fn(ctx,
// resume_args...)` on the new OS stack, then uses the ordinary compiled return path.

#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
unsafe extern "C" fn return_to_compiled() {
    core::arch::naked_asm!(
        "mov rsp, [r15 + {ssp}]",
        "mov r13, [r15 + {heap}]",
        "mov r14, [r15 + {reds}]",
        "mov rbx, [r15 + {cs}]",
        "mov rbp, [r15 + {cs} + 8]",
        "mov r12, [r15 + {cs} + 16]",
        "push qword ptr [r15 + {spc}]",
        "ret",
        "ud2",
        ssp = const abi::CTX_OFF_SAVED_SP,
        spc = const abi::CTX_OFF_SAVED_PC,
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
        cs = const OFF_CS_REGS,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
unsafe extern "C" fn return_to_compiled() {
    core::arch::naked_asm!(
        "ldr x9, [x28, #{ssp}]",
        "mov sp, x9",
        "ldr x26, [x28, #{heap}]",
        "ldr x27, [x28, #{reds}]",
        "add x9, x28, #{cs}",
        "ldp x19, x20, [x9, #0]",
        "ldp x21, x22, [x9, #16]",
        "ldp x23, x24, [x9, #32]",
        "ldr x25, [x9, #48]",
        "ldr x30, [x28, #{spc}]",
        "ret",
        "brk #0",
        ssp = const abi::CTX_OFF_SAVED_SP,
        spc = const abi::CTX_OFF_SAVED_PC,
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
        cs = const OFF_CS_REGS,
    )
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
macro_rules! mfa_generation_address {
    () => { "adrp x9, {generation}@PAGE\nadd x9, x9, {generation}@PAGEOFF" };
}

#[cfg(all(target_arch = "aarch64", not(target_os = "macos")))]
macro_rules! mfa_generation_address {
    () => { "adrp x9, {generation}\nadd x9, x9, :lo12:{generation}" };
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
macro_rules! pub_fun_cache_address {
    () => { "adrp x11, {pub_cache}@PAGE\nadd x11, x11, {pub_cache}@PAGEOFF" };
}

#[cfg(all(target_arch = "aarch64", not(target_os = "macos")))]
macro_rules! pub_fun_cache_address {
    () => { "adrp x11, {pub_cache}\nadd x11, x11, :lo12:{pub_cache}" };
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
macro_rules! certified_enabled_byte {
    () => { "adrp x10, {certified}@PAGE\nldrb w10, [x10, {certified}@PAGEOFF]" };
}

#[cfg(all(target_arch = "aarch64", not(target_os = "macos")))]
macro_rules! certified_enabled_byte {
    () => { "adrp x10, {certified}\nldrb w10, [x10, :lo12:{certified}]" };
}

const _: () = assert!(core::mem::size_of::<core::sync::atomic::AtomicBool>() == 1);

/// Loads the bound of the unordered literal maps in the `sym` operand `$bound` into `x0`.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
macro_rules! literal_bound {
    ($bound:literal) => {
        concat!("adrp x0, {", $bound, "}@PAGE\nldr x0, [x0, {", $bound, "}@PAGEOFF]")
    };
}

#[cfg(all(target_arch = "aarch64", not(target_os = "macos")))]
macro_rules! literal_bound {
    ($bound:literal) => {
        concat!("adrp x0, {", $bound, "}\nldr x0, [x0, :lo12:{", $bound, "}]")
    };
}

macro_rules! compiled_thunks {
    ($grow:ident => $grow_name:ident; $($rt:ident => $name:ident, $module:ident::$helper:ident;)*
        @native $($native:ident => $native_name:ident, $native_module:ident::$native_helper:ident;)*) => {
        compiled_thunks!(@emit $grow_name; $($name, $module::$helper;)* $($native_name, $native_module::$native_helper;)*);
    };
    // These helpers are called after the compiled thunk has switched to the
    // OS stack. The exported C ABI entry points still support either stack.
    (@callee $name:ident, map::flatmap_put1_thunk) => {
        /// Process-stack fast path for single-key existing-entry flat-map updates
        /// (`MapPutExact` and `MapPutAssoc`).
        ///
        /// Inputs: pinned `ctx` (`r15`/`x28`), `heap_top` (`r13`/`x26`),
        /// `map` (`rsi`/`x1`), `key` (`rdx`/`x2`), `val` (`rcx`/`x3`).
        /// Returns the new boxed flat map in `rax`/`x0` (advancing `heap_top`),
        /// or `FLATMAP_SLOW` (`0`) on miss/empty/HAMT/non-map/non-immed/heap-full/unordered literal
        /// with `heap_top` untouched.
        ///
        /// A map within the bounds of the literal maps that are out of order takes the slow path:
        /// every flat map on the heap has to be ordered (`map::has_ordered_flat_parts`).
        ///
        /// Preserves `rsi`/`rdx`/`rcx` (`x1`/`x2`/`x3`) and all other caller registers
        /// outside `{rax, rdi, r10, r11}` (`{x0, x15, x16, x17}`).
        ///
        /// # Safety
        /// Requires the pinned BEAM registers (`ctx`, `heap_top`) and valid tagged terms.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                // key must be immediate
                "mov eax, edx",
                "and eax, {primary_mask}",
                "cmp eax, {primary_immed}",
                "jne 9f",
                // map must be boxed HDR_MAP with MAP_KIND_FLAT
                "mov eax, esi",
                "and eax, {primary_mask}",
                "cmp eax, {primary_boxed}",
                "jne 9f",
                "mov rax, [rsi - {primary_boxed}]",
                "and eax, 0x3f",
                "cmp eax, {hdr_map}",
                "jne 9f",
                "mov r10, [rsi + {meta_off}]",
                "mov eax, r10d",
                "and eax, {kind_mask}",
                "cmp eax, {kind_flat}",
                "jne 9f",
                // a literal map out of order is not copied here
                "cmp rsi, [rip + {unordered_max}]",
                "jae 4f",
                "cmp rsi, [rip + {unordered_min}]",
                "jae 9f",
                "4:",
                // key_bytes = n * 8; empty flat map cannot hit
                "shr r10, {size_shift}",
                "shl r10, 3",
                "test r10, r10",
                "jz 9f",
                // young-gen heap check: total_bytes = (2 + 2*n) * 8 = 2*key_bytes + 16
                "lea r11, [r10 + r10 + 16]",
                "lea rdi, [r13 + r11]",
                "cmp rdi, [r15 + {heap_limit}]",
                "ja 9f",
                // scan keys[0..n]
                "lea rdi, [rsi + {keys_off}]",
                "xor eax, eax",
                "1:",
                "cmp [rdi + rax], rdx",
                "je 2f",
                "add rax, 8",
                "cmp rax, r10",
                "jb 1b",
                "jmp 9f",
                "2:",
                // rax = &new_map->vals[matched] = old_heap + matched_off + key_bytes + 16
                "lea rax, [r13 + rax]",
                "lea rax, [rax + r10 + 16]",
                // copy total_bytes = r11 from rdi = map - 2 to r13
                "sub rdi, 16",
                "3:",
                "mov r10, [rdi]",
                "mov [r13], r10",
                "add rdi, 8",
                "add r13, 8",
                "sub r11, 8",
                "jnz 3b",
                // overwrite matched value slot with val (rcx)
                "mov [rax], rcx",
                // recover old_heap + TAG_PRIMARY_BOXED = r13 - rdi + rsi
                "mov rax, r13",
                "sub rax, rdi",
                "add rax, rsi",
                "ret",
                "9:",
                "mov [r15 + {x_regs}], rsi",
                "mov [r15 + {x_regs} + 8], rdx",
                "mov [r15 + {x_regs} + 16], rcx",
                "mov eax, {slow_sentinel}",
                "ret",
                primary_mask = const abi::TAG_PRIMARY_MASK as i32,
                primary_immed = const abi::TAG_PRIMARY_IMMED as i32,
                primary_boxed = const abi::TAG_PRIMARY_BOXED as i32,
                hdr_map = const beamc_core::abi_names::native_thunk::FLATMAP_HDR_SUBTAG,
                meta_off = const (beamc_core::abi_names::term_layout::MAP_META * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                keys_off = const ((beamc_core::abi_names::term_layout::MAP_META + 1) * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                kind_mask = const (beamc_core::abi_names::term_layout::MAP_KIND_MASK
                    << abi::SMALL_SHIFT) as i32,
                kind_flat = const (beamc_core::abi_names::term_layout::MAP_KIND_FLAT
                    << abi::SMALL_SHIFT) as i32,
                size_shift = const (beamc_core::abi_names::term_layout::MAP_KIND_SHIFT
                    + abi::SMALL_SHIFT as u8),
                heap_limit = const abi::CTX_OFF_HEAP_LIMIT,
                x_regs = const abi::CTX_OFF_X_REGS,
                slow_sentinel = const beamc_core::abi_names::native_thunk::FLATMAP_SLOW as i32,
                unordered_min = sym crate::heap::UNORDERED_LITERAL_MIN,
                unordered_max = sym crate::heap::UNORDERED_LITERAL_MAX,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                // key must be immediate
                "and x0, x2, #{primary_mask}",
                "cmp x0, #{primary_immed}",
                "b.ne 9f",
                // map must be boxed HDR_MAP with MAP_KIND_FLAT
                "and x0, x1, #{primary_mask}",
                "cmp x0, #{primary_boxed}",
                "b.ne 9f",
                "ldur x0, [x1, #-{primary_boxed}]",
                "and x0, x0, #0x3f",
                "cmp x0, #{hdr_map}",
                "b.ne 9f",
                "ldur x15, [x1, #{meta_off}]",
                "and x0, x15, #{kind_mask}",
                "cmp x0, #{kind_flat}",
                "b.ne 9f",
                // a literal map out of order is not copied here
                literal_bound!("unordered_max"),
                "cmp x1, x0",
                "b.hs 4f",
                literal_bound!("unordered_min"),
                "cmp x1, x0",
                "b.hs 9f",
                "4:",
                // key_bytes = n * 8; empty flat map cannot hit
                "lsr x15, x15, #{size_shift}",
                "lsl x15, x15, #3",
                "cbz x15, 9f",
                // young-gen heap check: total_bytes = 2*key_bytes + 16
                "lsl x16, x15, #1",
                "add x16, x16, #16",
                "add x17, x26, x16",
                "ldr x0, [x28, #{heap_limit}]",
                "cmp x17, x0",
                "b.hi 9f",
                // scan keys[0..n]
                "add x17, x1, #{keys_off}",
                "mov x0, #0",
                "1:",
                "ldr x16, [x17, x0]",
                "cmp x16, x2",
                "b.eq 2f",
                "add x0, x0, #8",
                "cmp x0, x15",
                "b.lo 1b",
                "b 9f",
                "2:",
                // x0 = &new_map->vals[matched] = old_heap + matched_off + key_bytes + 16
                "add x0, x26, x0",
                "add x0, x0, x15",
                "add x0, x0, #16",
                // copy total_bytes from x17 - 16 (`map - 2`) to x26
                "sub x17, x17, #16",
                "lsl x15, x15, #1",
                "add x15, x15, #16",
                "3:",
                "ldr x16, [x17], #8",
                "str x16, [x26], #8",
                "subs x15, x15, #8",
                "b.ne 3b",
                // overwrite matched value slot with val (x3)
                "str x3, [x0]",
                // recover old_heap + TAG_PRIMARY_BOXED = x26 - x17 + x1
                "sub x0, x26, x17",
                "add x0, x0, x1",
                "ret",
                "9:",
                "stp x1, x2, [x28, #{x_regs}]",
                "str x3, [x28, #{x_regs_2}]",
                "mov x0, #{slow_sentinel}",
                "ret",
                primary_mask = const abi::TAG_PRIMARY_MASK as i32,
                primary_immed = const abi::TAG_PRIMARY_IMMED as i32,
                primary_boxed = const abi::TAG_PRIMARY_BOXED as i32,
                hdr_map = const beamc_core::abi_names::native_thunk::FLATMAP_HDR_SUBTAG,
                meta_off = const (beamc_core::abi_names::term_layout::MAP_META * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                keys_off = const ((beamc_core::abi_names::term_layout::MAP_META + 1) * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                kind_mask = const (beamc_core::abi_names::term_layout::MAP_KIND_MASK
                    << abi::SMALL_SHIFT) as i32,
                kind_flat = const (beamc_core::abi_names::term_layout::MAP_KIND_FLAT
                    << abi::SMALL_SHIFT) as i32,
                size_shift = const (beamc_core::abi_names::term_layout::MAP_KIND_SHIFT
                    + abi::SMALL_SHIFT as u8),
                heap_limit = const abi::CTX_OFF_HEAP_LIMIT,
                x_regs = const abi::CTX_OFF_X_REGS,
                x_regs_2 = const (abi::CTX_OFF_X_REGS + 16),
                slow_sentinel = const beamc_core::abi_names::native_thunk::FLATMAP_SLOW as i32,
                unordered_min = sym crate::heap::UNORDERED_LITERAL_MIN,
                unordered_max = sym crate::heap::UNORDERED_LITERAL_MAX,
            );
        }
    };
    (@callee $name:ident, map::flatmap_get1_thunk) => {
        /// Process-stack fast path for single-key flat-map lookups (`MapGetElements`,
        /// `HasMapFields`, and `erlang:is_map_key/2`).
        ///
        /// Inputs: `map` (`rsi`/`x1`), `key` (`rdx`/`x2`).
        /// Returns in `rax`/`x0`:
        /// - matched value `Eterm` on hit (always has primary tag 1, 2, or 3);
        /// - `FLATMAP_GET_MISS` (`4`) on definite miss (empty flat map, or immediate
        ///   non-pid/non-port key not present in the flat map);
        /// - `FLATMAP_SLOW` (`0`) when slow-path dispatch is required (non-map,
        ///   HAMT, non-immediate key, or local pid/port miss).
        ///
        /// Preserves `rsi`/`rdx` (`x1`/`x2`) and all other caller registers outside
        /// `{rax, r10, r11}` (`{x0, x15, x16, x17}`).
        ///
        /// # Safety
        /// Requires valid tagged `map` and `key` operands.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "mov eax, esi",
                "and eax, {primary_mask}",
                "cmp eax, {primary_boxed}",
                "jne 8f",
                "mov rax, [rsi - {primary_boxed}]",
                "and eax, 0x3f",
                "cmp eax, {hdr_map}",
                "jne 8f",
                "mov r10, [rsi + {meta_off}]",
                "mov eax, r10d",
                "and eax, {kind_mask}",
                "cmp eax, {kind_flat}",
                "jne 8f",
                "shr r10, {size_shift}",
                "shl r10, 3",
                "test r10, r10",
                "jz 7f",
                "mov eax, edx",
                "and eax, {primary_mask}",
                "cmp eax, {primary_immed}",
                "jne 8f",
                "lea r11, [rsi + {keys_off}]",
                "xor eax, eax",
                "1:",
                "cmp [r11 + rax], rdx",
                "je 2f",
                "add rax, 8",
                "cmp rax, r10",
                "jb 1b",
                // Local pid and port keys can compare equal to boxed identifiers.
                "mov eax, edx",
                "and eax, {immed2_mask}",
                "cmp eax, {tag_pid}",
                "je 8f",
                "cmp eax, {tag_port}",
                "je 8f",
                "7:",
                "mov eax, {miss_sentinel}",
                "ret",
                "2:",
                "add rax, r10",
                "mov rax, [r11 + rax]",
                "ret",
                "8:",
                "mov [r15 + {x_regs}], rsi",
                "mov [r15 + {x_regs} + 8], rdx",
                "mov eax, {slow_sentinel}",
                "ret",
                primary_mask = const abi::TAG_PRIMARY_MASK as i32,
                primary_immed = const abi::TAG_PRIMARY_IMMED as i32,
                primary_boxed = const abi::TAG_PRIMARY_BOXED as i32,
                hdr_map = const beamc_core::abi_names::native_thunk::FLATMAP_HDR_SUBTAG,
                meta_off = const (beamc_core::abi_names::term_layout::MAP_META * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                keys_off = const ((beamc_core::abi_names::term_layout::MAP_META + 1) * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                kind_mask = const (beamc_core::abi_names::term_layout::MAP_KIND_MASK
                    << abi::SMALL_SHIFT) as i32,
                kind_flat = const (beamc_core::abi_names::term_layout::MAP_KIND_FLAT
                    << abi::SMALL_SHIFT) as i32,
                size_shift = const (beamc_core::abi_names::term_layout::MAP_KIND_SHIFT
                    + abi::SMALL_SHIFT as u8),
                immed2_mask = const abi::TAG_IMMED2_MASK as i32,
                tag_pid = const abi::TAG_PID as i32,
                tag_port = const abi::TAG_PORT as i32,
                x_regs = const abi::CTX_OFF_X_REGS,
                miss_sentinel = const beamc_core::abi_names::native_thunk::FLATMAP_GET_MISS as i32,
                slow_sentinel = const beamc_core::abi_names::native_thunk::FLATMAP_SLOW as i32,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "and x0, x1, #{primary_mask}",
                "cmp x0, #{primary_boxed}",
                "b.ne 8f",
                "ldur x0, [x1, #-{primary_boxed}]",
                "and x0, x0, #0x3f",
                "cmp x0, #{hdr_map}",
                "b.ne 8f",
                "ldur x15, [x1, #{meta_off}]",
                "and x0, x15, #{kind_mask}",
                "cmp x0, #{kind_flat}",
                "b.ne 8f",
                "lsr x15, x15, #{size_shift}",
                "lsl x15, x15, #3",
                "cbz x15, 7f",
                "and x0, x2, #{primary_mask}",
                "cmp x0, #{primary_immed}",
                "b.ne 8f",
                "add x17, x1, #{keys_off}",
                "mov x0, #0",
                "1:",
                "ldr x16, [x17, x0]",
                "cmp x16, x2",
                "b.eq 2f",
                "add x0, x0, #8",
                "cmp x0, x15",
                "b.lo 1b",
                // Local pid and port keys can compare equal to boxed identifiers.
                "and x0, x2, #{immed2_mask}",
                "cmp x0, #{tag_pid}",
                "b.eq 8f",
                "cmp x0, #{tag_port}",
                "b.eq 8f",
                "7:",
                "mov x0, #{miss_sentinel}",
                "ret",
                "2:",
                "add x0, x0, x15",
                "ldr x0, [x17, x0]",
                "ret",
                "8:",
                "stp x1, x2, [x28, #{x_regs}]",
                "mov x0, #{slow_sentinel}",
                "ret",
                primary_mask = const abi::TAG_PRIMARY_MASK as i32,
                primary_immed = const abi::TAG_PRIMARY_IMMED as i32,
                primary_boxed = const abi::TAG_PRIMARY_BOXED as i32,
                hdr_map = const beamc_core::abi_names::native_thunk::FLATMAP_HDR_SUBTAG,
                meta_off = const (beamc_core::abi_names::term_layout::MAP_META * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                keys_off = const ((beamc_core::abi_names::term_layout::MAP_META + 1) * 8) as i32
                    - abi::TAG_PRIMARY_BOXED as i32,
                kind_mask = const (beamc_core::abi_names::term_layout::MAP_KIND_MASK
                    << abi::SMALL_SHIFT) as i32,
                kind_flat = const (beamc_core::abi_names::term_layout::MAP_KIND_FLAT
                    << abi::SMALL_SHIFT) as i32,
                size_shift = const (beamc_core::abi_names::term_layout::MAP_KIND_SHIFT
                    + abi::SMALL_SHIFT as u8),
                immed2_mask = const abi::TAG_IMMED2_MASK as i32,
                tag_pid = const abi::TAG_PID as i32,
                tag_port = const abi::TAG_PORT as i32,
                x_regs = const abi::CTX_OFF_X_REGS,
                miss_sentinel = const beamc_core::abi_names::native_thunk::FLATMAP_GET_MISS as i32,
                slow_sentinel = const beamc_core::abi_names::native_thunk::FLATMAP_SLOW as i32,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_recv_peek) => {
        compiled_thunks!(@os_body [] recv_peek_on_os, crate::exports::recv_peek_impl);

        /// Peek an ordinary message on the process stack while no signal,
        /// pending exit or priority message needs the scheduler's attention.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers and the current process pointer.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            // The private queue belongs to this process. Like recv_peek_impl,
            // defer ordinary signals and pending exits until the scan runs out of messages.
            // The acquire read of the hint pairs with the producer's store
            // after it enqueues a priority signal.
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "cmp qword ptr [r15 + {hint}], 0",
                "jne 2f",
                "cmp qword ptr [r15 + {prio_len}], 0",
                "jne 2f",
                "mov r10d, [r15 + {ord}]",
                "cmp r10d, {nil}",
                "je 30f",
                "mov r11, [r15 + {nodes}]",
                "mov rcx, r10",
                "shl rcx, {node_shift}",
                "add rcx, r11",
                "mov rax, [rcx + {term}]",
                "mov r10d, [rcx + {node_next}]",
                "cmp rax, {non_value}",
                "je 1f",
                "bts r10, 32",
                "mov [r15 + {next}], r10",
                "ret",
                "1:",
                "cmp r10d, {nil}",
                "je 3f",
                "mov ecx, r10d",
                "shl r10, {node_shift}",
                "add r10, r11",
                "mov rax, [r10 + {term}]",
                "mov r10d, [r10 + {node_next}]",
                "cmp rax, {non_value}",
                "je 1b",
                "mov [r15 + {ord}], ecx",
                "bts r10, 32",
                "mov [r15 + {next}], r10",
                "ret",
                "3:",
                "mov [r15 + {ord}], r10d",
                "30:",
                "cmp byte ptr [r15 + {exit}], {no_exit}",
                "jne 2f",
                "cmp qword ptr [r15 + {inbound_state}], 0",
                "jne 2f",
                "mov dword ptr [r15 + {peeked}], {end}",
                "mov rax, {non_value}",
                "ret",
                "2:",
                "jmp {slow}",
                hint = const core::mem::offset_of!(crate::process::ProcCell, sh)
                    + core::mem::offset_of!(crate::process::Shared, prio_hint),
                inbound_state = const core::mem::offset_of!(crate::process::ProcCell, sh)
                    + core::mem::offset_of!(crate::process::Shared, inbound)
                    + scan::INBOUND_STATE,
                exit = const core::mem::offset_of!(crate::process::Process, pending_exit),
                no_exit = const crate::process::NO_PENDING_EXIT,
                prio_len = const MAILBOX_OFFSET + scan::PRIO_LEN,
                ord = const MAILBOX_OFFSET + scan::ORD,
                nil = const scan::NIL,
                node_shift = const scan::NODE_SHIFT,
                nodes = const MAILBOX_OFFSET + scan::NODES,
                term = const scan::NODE_TERM,
                non_value = const abi::TERM_THE_NON_VALUE,
                node_next = const scan::NODE_NEXT,
                next = const MAILBOX_OFFSET + scan::NEXT,
                peeked = const MAILBOX_OFFSET + scan::PEEKED,
                end = const scan::END,
                slow = sym recv_peek_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "add x9, x28, #{hint}",
                "ldar x9, [x9]",
                "cbnz x9, 2f",
                "add x9, x28, #{mailbox}",
                "ldr x10, [x9, #{prio_len}]",
                "cbnz x10, 2f",
                "ldr w10, [x9, #{ord}]",
                "mov w12, #{nil}",
                "cmp w10, w12",
                "b.eq 30f",
                "ldr x13, [x9, #{nodes}]",
                "add x11, x13, x10, lsl #{node_shift}",
                "ldr x0, [x11, #{term}]",
                "ldr w10, [x11, #{node_next}]",
                "cmp x0, #{non_value}",
                "b.eq 1f",
                "orr x10, x10, #0x100000000",
                "str x10, [x9, #{next}]",
                "ret",
                "1:",
                "cmp w10, w12",
                "b.eq 3f",
                "mov w14, w10",
                "add x11, x13, x10, lsl #{node_shift}",
                "ldr x0, [x11, #{term}]",
                "ldr w10, [x11, #{node_next}]",
                "cmp x0, #{non_value}",
                "b.eq 1b",
                "str w14, [x9, #{ord}]",
                "orr x10, x10, #0x100000000",
                "str x10, [x9, #{next}]",
                "ret",
                "3:",
                "str w10, [x9, #{ord}]",
                "30:",
                "ldrb w11, [x28, #{exit}]",
                "cmp w11, #{no_exit}",
                "b.ne 2f",
                "add x11, x28, #{inbound_state}",
                "ldar x11, [x11]",
                "cbnz x11, 2f",
                "mov w11, #{end}",
                "str w11, [x9, #{peeked}]",
                "mov x0, #{non_value}",
                "ret",
                "2:",
                "b {slow}",
                hint = const core::mem::offset_of!(crate::process::ProcCell, sh)
                    + core::mem::offset_of!(crate::process::Shared, prio_hint),
                inbound_state = const core::mem::offset_of!(crate::process::ProcCell, sh)
                    + core::mem::offset_of!(crate::process::Shared, inbound)
                    + scan::INBOUND_STATE,
                exit = const core::mem::offset_of!(crate::process::Process, pending_exit),
                no_exit = const crate::process::NO_PENDING_EXIT,
                mailbox = const MAILBOX_OFFSET,
                prio_len = const scan::PRIO_LEN,
                ord = const scan::ORD,
                nil = const scan::NIL,
                node_shift = const scan::NODE_SHIFT,
                nodes = const scan::NODES,
                term = const scan::NODE_TERM,
                non_value = const abi::TERM_THE_NON_VALUE,
                node_next = const scan::NODE_NEXT,
                next = const scan::NEXT,
                peeked = const scan::PEEKED,
                end = const scan::END,
                slow = sym recv_peek_on_os,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_recv_next) => {
        /// Advance the selected mailbox cursor from the cached successor.
        ///
        /// # Safety
        /// Requires the compiled BEAM ABI with the current process in the
        /// pinned process register (`r15` on x86_64, `x28` on aarch64).
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "mov r10, [r15 + {next}]",
                "mov rcx, r10",
                "shr rcx, 32",
                "cmp ecx, {ordinary}",
                "jne 2f",
                "mov [r15 + {ord}], r10d",
                "mov dword ptr [r15 + {peeked}], {none}",
                "xor eax, eax",
                "ret",
                "2:",
                "cmp ecx, {priority}",
                "jne 3f",
                "mov [r15 + {prio}], r10d",
                "mov dword ptr [r15 + {peeked}], {none}",
                "3:",
                "xor eax, eax",
                "ret",
                peeked = const MAILBOX_OFFSET + scan::PEEKED,
                next = const MAILBOX_OFFSET + scan::NEXT,
                ord = const MAILBOX_OFFSET + scan::ORD,
                prio = const MAILBOX_OFFSET + scan::PRIO,
                none = const scan::NONE,
                priority = const scan::PRIORITY,
                ordinary = const scan::ORDINARY,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "add x9, x28, #{mailbox}",
                "ldr x11, [x9, #{next}]",
                "lsr x10, x11, #32",
                "cmp w10, #{ordinary}",
                "b.ne 2f",
                "str w11, [x9, #{ord}]",
                "str wzr, [x9, #{peeked}]",
                "mov x0, xzr",
                "ret",
                "2:",
                "cmp w10, #{priority}",
                "b.ne 3f",
                "str w11, [x9, #{prio}]",
                "str wzr, [x9, #{peeked}]",
                "3:",
                "mov x0, xzr",
                "ret",
                mailbox = const MAILBOX_OFFSET,
                peeked = const scan::PEEKED,
                next = const scan::NEXT,
                ord = const scan::ORD,
                prio = const scan::PRIO,
                priority = const scan::PRIORITY,
                ordinary = const scan::ORDINARY,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_bif_cmp) => {
        /// Slow-path OS-stack bridge for `beamrt_bif_cmp_thunk`. Preserves all
        /// allocatable GP and FP registers outside the 4 argument registers and
        /// return register so compiled callers do not spill them around `BifCmp`.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers and valid comparison arguments.
        #[unsafe(naked)]
        unsafe extern "C" fn cmp_on_os() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "pop r11",
                "mov [r15 + {spc}], r11",
                "mov [r15 + {ssp}], rsp",
                "mov [r15 + {heap}], r13",
                "mov [r15 + {reds}], r14",
                "mov rsp, [r15 + {os_sp}]",
                "and rsp, -16",
                // Save SysV caller-saved allocatable registers (r8, r9, xmm0..xmm13).
                // 16 + 14 * 16 = 240 bytes (15 * 16), keeping 16-byte alignment at call.
                "sub rsp, 240",
                "mov [rsp + 0], r8",
                "mov [rsp + 8], r9",
                "movaps [rsp + 16], xmm0",
                "movaps [rsp + 32], xmm1",
                "movaps [rsp + 48], xmm2",
                "movaps [rsp + 64], xmm3",
                "movaps [rsp + 80], xmm4",
                "movaps [rsp + 96], xmm5",
                "movaps [rsp + 112], xmm6",
                "movaps [rsp + 128], xmm7",
                "movaps [rsp + 144], xmm8",
                "movaps [rsp + 160], xmm9",
                "movaps [rsp + 176], xmm10",
                "movaps [rsp + 192], xmm11",
                "movaps [rsp + 208], xmm12",
                "movaps [rsp + 224], xmm13",
                "call {helper}",
                "movaps xmm13, [rsp + 224]",
                "movaps xmm12, [rsp + 208]",
                "movaps xmm11, [rsp + 192]",
                "movaps xmm10, [rsp + 176]",
                "movaps xmm9, [rsp + 160]",
                "movaps xmm8, [rsp + 144]",
                "movaps xmm7, [rsp + 128]",
                "movaps xmm6, [rsp + 112]",
                "movaps xmm5, [rsp + 96]",
                "movaps xmm4, [rsp + 80]",
                "movaps xmm3, [rsp + 64]",
                "movaps xmm2, [rsp + 48]",
                "movaps xmm1, [rsp + 32]",
                "movaps xmm0, [rsp + 16]",
                "mov r9, [rsp + 8]",
                "mov r8, [rsp + 0]",
                // Return directly without touching `Process::cs_regs`: `cmp_impl` never
                // allocates, GCs or suspends, and System V preserves `rbx`/`rbp`/`r12`.
                "mov rsp, [r15 + {ssp}]",
                "mov r13, [r15 + {heap}]",
                "mov r14, [r15 + {reds}]",
                "push qword ptr [r15 + {spc}]",
                "ret",
                "ud2",
                spc = const abi::CTX_OFF_SAVED_PC,
                ssp = const abi::CTX_OFF_SAVED_SP,
                heap = const abi::CTX_OFF_HEAP_TOP,
                reds = const abi::CTX_OFF_REDS_LEFT,
                os_sp = const abi::CTX_OFF_SCHED_OS_SP,
                helper = sym crate::exports::cmp_impl,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                // Use x15 (hardware scratch) to switch stacks so x4..x14 are untouched.
                "str x30, [x28, #{spc}]",
                "mov x15, sp",
                "str x15, [x28, #{ssp}]",
                "str x26, [x28, #{heap}]",
                "str x27, [x28, #{reds}]",
                "ldr x15, [x28, #{os_sp}]",
                "mov sp, x15",
                // Save AAPCS64 caller-saved allocatable registers: x4..x14 (96 B) +
                // d0..d7, d16..d29 (176 B) = 272 B (17 * 16), keeping 16-byte alignment.
                "sub sp, sp, #272",
                "stp x4, x5, [sp, #0]",
                "stp x6, x7, [sp, #16]",
                "stp x8, x9, [sp, #32]",
                "stp x10, x11, [sp, #48]",
                "stp x12, x13, [sp, #64]",
                "str x14, [sp, #80]",
                "stp d0, d1, [sp, #96]",
                "stp d2, d3, [sp, #112]",
                "stp d4, d5, [sp, #128]",
                "stp d6, d7, [sp, #144]",
                "stp d16, d17, [sp, #160]",
                "stp d18, d19, [sp, #176]",
                "stp d20, d21, [sp, #192]",
                "stp d22, d23, [sp, #208]",
                "stp d24, d25, [sp, #224]",
                "stp d26, d27, [sp, #240]",
                "stp d28, d29, [sp, #256]",
                "bl {helper}",
                "ldp d28, d29, [sp, #256]",
                "ldp d26, d27, [sp, #240]",
                "ldp d24, d25, [sp, #224]",
                "ldp d22, d23, [sp, #208]",
                "ldp d20, d21, [sp, #192]",
                "ldp d18, d19, [sp, #176]",
                "ldp d16, d17, [sp, #160]",
                "ldp d6, d7, [sp, #144]",
                "ldp d4, d5, [sp, #128]",
                "ldp d2, d3, [sp, #112]",
                "ldp d0, d1, [sp, #96]",
                "ldr x14, [sp, #80]",
                "ldp x12, x13, [sp, #64]",
                "ldp x10, x11, [sp, #48]",
                "ldp x8, x9, [sp, #32]",
                "ldp x6, x7, [sp, #16]",
                "ldp x4, x5, [sp, #0]",
                // Return directly using x15 (return_to_compiled clobbers x9).
                "ldr x15, [x28, #{ssp}]",
                "mov sp, x15",
                "ldr x26, [x28, #{heap}]",
                "ldr x27, [x28, #{reds}]",
                "ldr x30, [x28, #{spc}]",
                "ret",
                "brk #0",
                spc = const abi::CTX_OFF_SAVED_PC,
                ssp = const abi::CTX_OFF_SAVED_SP,
                heap = const abi::CTX_OFF_HEAP_TOP,
                reds = const abi::CTX_OFF_REDS_LEFT,
                os_sp = const abi::CTX_OFF_SCHED_OS_SP,
                helper = sym crate::exports::cmp_impl,
            );
        }

        /// Resolve common comparisons on the process stack without switching to the OS stack:
        /// - Identical terms (both `exact == 1` and `exact == 0`)
        /// - Small-integer ordering (`exact == 0`)
        /// - Byte-aligned binaries (`HDR_HEAP_BIN`, `HDR_REFC_BIN`, 1-level `HDR_SUB_BIN`)
        /// - 2-tuples, 2-word local refs, and word-only immediate mismatches (`exact == 1`)
        ///
        /// Preserves all allocatable GP and FP registers outside the 4 argument registers and
        /// return register (x86-64: preserves `rbx, rbp, r8, r9, r12, xmm0..xmm13`;
        /// AArch64: preserves `x4..x14, x19..x25, d0..d7, d16..d29`).
        ///
        /// # Safety
        /// Requires the compiled BEAM ABI and valid tagged comparison operands.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "cmp rsi, rdx",
                "je 4f",
                "test rcx, rcx",
                "jz 12f",
                "lea eax, [rsi - {boxed}]",
                "lea r10d, [rdx - {boxed}]",
                "or eax, r10d",
                "test al, {primary}",
                "jnz 11f",
                "mov r10, [rsi - {boxed}]",
                "mov r11, [rdx - {boxed}]",
                // Fast path 0: 2-word local HDR_REF (word 0 is unique identity;
                // word 1 is alias routing state, ignored by exact equality).
                // Hoisted ahead of bitstrings so selective-receive `{^Ref, ...}` scans
                // stay straight-line in the entry cache line with zero taken jumps.
                "cmp r10, {ref2}",
                "jne 8f",
                "cmp r11, {ref2}",
                "jne 7f",
                "mov r10, [rsi + {first}]",
                "xor eax, eax",
                "cmp r10, [rdx + {first}]",
                "setne al",
                "ret",
                // Fast path 1: byte-aligned bitstrings (HDR_REFC_BIN / HDR_HEAP_BIN / HDR_SUB_BIN).
                // Note: HDR_REFC_BIN word 0 is byte_len; HDR_HEAP_BIN and HDR_SUB_BIN word 0 is bit_len.
                "8:",
                "mov eax, r10d",
                "and eax, {subtag_mask}",
                "sub eax, {hdr_refc_bin}",
                "cmp eax, {bin_span}",
                "ja 6f",
                "and r11d, {subtag_mask}",
                "sub r11d, {hdr_refc_bin}",
                "cmp r11d, {bin_span}",
                "ja 3f",
                // Ultra-fast subcase: HDR_HEAP_BIN vs HDR_HEAP_BIN (both word 0 = bit_len, word-padded).
                "cmp eax, {heap_bin_off}",
                "jne 13f",
                "cmp r11d, {heap_bin_off}",
                "jne 13f",
                "mov r10, [rsi + {bin_bit_len}]",
                "cmp r10, [rdx + {bin_bit_len}]",
                "jne 3f",
                "test r10, r10",
                "jz 4f",
                "test r10b, 7",
                "jnz 5f",
                // No fallback to `slow` past this point; rsi/rdx/rcx are free.
                "lea rsi, [rsi + {bin_data}]",
                "lea rdx, [rdx + {bin_data}]",
                "9:",
                "cmp r10, 64",
                "jbe 10f",
                "mov r11, [rsi]",
                "cmp r11, [rdx]",
                "jne 3f",
                "add rsi, 8",
                "add rdx, 8",
                "sub r10, 64",
                "jmp 9b",
                "10:",
                "mov r11, [rsi]",
                "xor r11, [rdx]",
                "mov ecx, 64",
                "sub ecx, r10d",
                "shl r11, cl",
                "xor eax, eax",
                "test r11, r11",
                "setnz al",
                "ret",
                // General byte-aligned binary compare (HEAP_BIN / REFC_BIN / 1-level SUB_BIN).
                // First normalize both lengths to byte_len (r10 = byte_len_a, r11 = byte_len_b)
                // without clobbering rsi/rdx/rcx so any non-byte-aligned bail to `5f` is intact.
                "13:",
                "mov r10, [rsi + {refc_byte_len}]",
                "test eax, eax",
                "jz 130f",
                "test r10b, 7",
                "jnz 5f",
                "shr r10, 3",
                "130:",
                "test r11d, r11d",
                "jz 131f",
                "mov r11, [rdx + {bin_bit_len}]",
                "test r11b, 7",
                "jnz 5f",
                "shr r11, 3",
                "jmp 132f",
                "131:",
                "mov r11, [rdx + {refc_byte_len}]",
                "132:",
                "cmp r10, r11",
                "jne 3f",
                "test r10, r10",
                "jz 4f",
                "cmp r10, {max_inline_bin}",
                "ja 5f",
                // Resolve ptr_a into r10, then ptr_b into r11.
                "cmp eax, {heap_bin_off}",
                "jne 14f",
                "lea r10, [rsi + {bin_data}]",
                "jmp 16f",
                "14:",
                "test eax, eax",
                "jnz 15f",
                "mov r10, [rsi + {refc_blob}]",
                "mov r10, [r10 + {rc_data}]",
                "jmp 16f",
                "15:",
                "mov r10, [rsi + {sub_off}]",
                "test r10b, 7",
                "jnz 5f",
                "btr r10, {match_ctx_bit}",
                "shr r10, 3",
                "mov rax, [rsi + {sub_orig}]",
                "mov r11d, [rax - {boxed}]",
                "and r11d, {subtag_mask}",
                "cmp r11d, {hdr_heap_bin}",
                "jne 150f",
                "lea r10, [rax + r10 + {bin_data}]",
                "jmp 16f",
                "150:",
                "cmp r11d, {hdr_refc_bin}",
                "jne 5f",
                "mov rax, [rax + {refc_blob}]",
                "add r10, [rax + {rc_data}]",
                // Resolve ptr_b into r11.
                "16:",
                "mov eax, [rdx - {boxed}]",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_heap_bin}",
                "jne 160f",
                "lea r11, [rdx + {bin_data}]",
                "jmp 17f",
                "160:",
                "cmp eax, {hdr_refc_bin}",
                "jne 161f",
                "mov r11, [rdx + {refc_blob}]",
                "mov r11, [r11 + {rc_data}]",
                "jmp 17f",
                "161:",
                "mov r11, [rdx + {sub_off}]",
                "test r11b, 7",
                "jnz 5f",
                "btr r11, {match_ctx_bit}",
                "shr r11, 3",
                "mov rax, [rdx + {sub_orig}]",
                "mov ecx, [rax - {boxed}]",
                "and ecx, {subtag_mask}",
                "cmp ecx, {hdr_heap_bin}",
                "jne 162f",
                "lea r11, [rax + r11 + {bin_data}]",
                "jmp 17f",
                "162:",
                "cmp ecx, {hdr_refc_bin}",
                "jne 22f",
                "mov rax, [rax + {refc_blob}]",
                "add r11, [rax + {rc_data}]",
                // Point of no return: r10 = ptr_a, r11 = ptr_b, compute rcx = byte_len > 0.
                // Page-boundary-safe compare (zero out-of-bounds reads).
                "17:",
                "mov rcx, [rsi + {first}]",
                "mov eax, [rsi - {boxed}]",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_refc_bin}",
                "je 170f",
                "shr rcx, 3",
                "170:",
                "cmp rcx, 8",
                "jb 19f",
                "mov rsi, [r10 + rcx - 8]",
                "cmp rsi, [r11 + rcx - 8]",
                "jne 3f",
                "sub rcx, 8",
                "jz 4f",
                "18:",
                "mov rsi, [r10]",
                "cmp rsi, [r11]",
                "jne 3f",
                "add r10, 8",
                "add r11, 8",
                "sub rcx, 8",
                "ja 18b",
                "xor eax, eax",
                "ret",
                "19:",
                "test cl, 4",
                "jz 20f",
                "mov esi, [r10]",
                "cmp esi, [r11]",
                "jne 3f",
                "add r10, 4",
                "add r11, 4",
                "20:",
                "test cl, 2",
                "jz 21f",
                "movzx esi, word ptr [r10]",
                "movzx edx, word ptr [r11]",
                "cmp esi, edx",
                "jne 3f",
                "add r10, 2",
                "add r11, 2",
                "21:",
                "test cl, 1",
                "jz 4f",
                "movzx eax, byte ptr [r10]",
                "movzx edx, byte ptr [r11]",
                "xor eax, edx",
                "setnz al",
                "ret",
                "22:",
                "mov ecx, 1",
                "jmp {slow}",
                // Fast path 2: 2-tuple header, elem0/elem1 identity, or word-only
                // immediate mismatch.
                "6:",
                "cmp r10, {tuple2}",
                "jne 5f",
                "cmp r11, {tuple2}",
                "jne 3f",
                "mov r10, [rsi + {first}]",
                "mov r11, [rdx + {first}]",
                "cmp r10, r11",
                "jne 2f",
                "mov r10, [rsi + {second}]",
                "mov r11, [rdx + {second}]",
                "cmp r10, r11",
                "je 4f",
                "2:",
                "and r10d, {word_immed}",
                "cmp r10d, {word_immed}",
                "je 3f",
                "and r11d, {word_immed}",
                "cmp r11d, {word_immed}",
                "je 3f",
                "jmp {slow}",
                // Cold tail of Fast path 0: `a` is a 2-word local ref, `b` is not.
                "7:",
                "and r11d, {subtag_mask}",
                "cmp r11d, {hdr_ref}",
                "je 5f",
                "mov eax, 1",
                "ret",
                // Non-boxed exact mismatch: if either operand is a word-only
                // immediate (atom, small, or nil), exact equality is impossible.
                "11:",
                "mov eax, esi",
                "and eax, {word_immed}",
                "cmp eax, {word_immed}",
                "je 3f",
                "mov eax, edx",
                "and eax, {word_immed}",
                "cmp eax, {word_immed}",
                "jne 5f",
                "3:",
                "mov eax, 1",
                "ret",
                "4:",
                "xor eax, eax",
                "ret",
                // Non-exact (`exact == 0`, `a != b`): small-integer and byte-aligned
                // HDR_HEAP_BIN ordering on process stack.
                "12:",
                "mov eax, esi",
                "and eax, edx",
                "and eax, {small_mask}",
                "cmp eax, {tag_small}",
                "jne 120f",
                "mov rax, -1",
                "mov r10d, 1",
                "cmp rsi, rdx",
                "cmovg rax, r10",
                "ret",
                "120:",
                "lea eax, [rsi - {boxed}]",
                "lea r10d, [rdx - {boxed}]",
                "or eax, r10d",
                "test al, {primary}",
                "jnz 5f",
                "mov eax, [rsi - {boxed}]",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_heap_bin}",
                "jne 126f",
                "mov eax, [rdx - {boxed}]",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_heap_bin}",
                "jne 126f",
                "mov r10, [rsi + {bin_bit_len}]",
                "mov r11, [rdx + {bin_bit_len}]",
                "mov rax, r10",
                "or rax, r11",
                "test al, 7",
                "jnz 5f",
                // Point of no return: both are byte-aligned HDR_HEAP_BINs (word-padded).
                // Compute rcx = min(len_a, len_b) and rax = cmp(len_a, len_b) in {-1, 0, 1}.
                "xor eax, eax",
                "mov rcx, r10",
                "cmp r10, r11",
                "cmova rcx, r11",
                "mov r11, -1",
                "cmovb rax, r11",
                "mov r11d, 1",
                "cmova rax, r11",
                "test rcx, rcx",
                "jz 125f",
                "mov r10, rax",
                "lea rsi, [rsi + {bin_data}]",
                "lea rdx, [rdx + {bin_data}]",
                "121:",
                "cmp rcx, 64",
                "jb 122f",
                "mov rax, [rsi]",
                "mov r11, [rdx]",
                "cmp rax, r11",
                "jne 123f",
                "add rsi, 8",
                "add rdx, 8",
                "sub rcx, 64",
                "jnz 121b",
                "mov rax, r10",
                "ret",
                "122:",
                "mov rax, [rsi]",
                "mov r11, [rdx]",
                "bswap rax",
                "bswap r11",
                "sub ecx, 64",
                "neg ecx",
                "shr rax, cl",
                "shr r11, cl",
                "cmp rax, r11",
                "je 124f",
                "mov rax, -1",
                "mov r11d, 1",
                "cmova rax, r11",
                "ret",
                "123:",
                "bswap rax",
                "bswap r11",
                "cmp rax, r11",
                "mov rax, -1",
                "mov r11d, 1",
                "cmova rax, r11",
                "ret",
                "124:",
                "mov rax, r10",
                "125:",
                "ret",
                // Non-exact (`exact == 0`) 1-level byte-aligned HDR_SUB_BIN / HDR_HEAP_BIN
                // ordering on process stack (page-safe 8/4/2/1 tail, zero OOB reads).
                "126:",
                "mov eax, [rsi - {boxed}]",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_heap_bin}",
                "jne 1261f",
                "lea r10, [rsi + {bin_data}]",
                "jmp 127f",
                "1261:",
                "cmp eax, {hdr_sub_bin}",
                "jne 5f",
                "mov r10, [rsi + {sub_off}]",
                "test r10b, 7",
                "jnz 5f",
                "btr r10, {match_ctx_bit}",
                "shr r10, 3",
                "mov rax, [rsi + {sub_orig}]",
                "mov ecx, [rax - {boxed}]",
                "and ecx, {subtag_mask}",
                "cmp ecx, {hdr_heap_bin}",
                "jne 1262f",
                "lea r10, [rax + r10 + {bin_data}]",
                "jmp 127f",
                "1262:",
                "cmp ecx, {hdr_refc_bin}",
                "jne 1299f",
                "mov rax, [rax + {refc_blob}]",
                "add r10, [rax + {rc_data}]",
                "127:",
                "mov eax, [rdx - {boxed}]",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_heap_bin}",
                "jne 1271f",
                "lea r11, [rdx + {bin_data}]",
                "jmp 128f",
                "1271:",
                "cmp eax, {hdr_sub_bin}",
                "jne 1299f",
                "mov r11, [rdx + {sub_off}]",
                "test r11b, 7",
                "jnz 1299f",
                "btr r11, {match_ctx_bit}",
                "shr r11, 3",
                "mov rax, [rdx + {sub_orig}]",
                "mov ecx, [rax - {boxed}]",
                "and ecx, {subtag_mask}",
                "cmp ecx, {hdr_heap_bin}",
                "jne 1272f",
                "lea r11, [rax + r11 + {bin_data}]",
                "jmp 128f",
                "1272:",
                "cmp ecx, {hdr_refc_bin}",
                "jne 1299f",
                "mov rax, [rax + {refc_blob}]",
                "add r11, [rax + {rc_data}]",
                "128:",
                "mov rax, [rsi + {bin_bit_len}]",
                "mov rcx, [rdx + {bin_bit_len}]",
                "or rax, rcx",
                "test al, 7",
                "jnz 1299f",
                // Point of no return: r10 = ptr_a, r11 = ptr_b, compute byte lengths.
                "mov rsi, [rsi + {bin_bit_len}]",
                "shr rsi, 3",
                "mov rdx, [rdx + {bin_bit_len}]",
                "shr rdx, 3",
                "xor eax, eax",
                "mov rcx, rsi",
                "cmp rsi, rdx",
                "cmova rcx, rdx",
                "mov rsi, -1",
                "cmovb rax, rsi",
                "mov esi, 1",
                "cmova rax, rsi",
                "test rcx, rcx",
                "jz 125b",
                "mov rdx, rax",
                "1281:",
                "cmp rcx, 8",
                "jb 1282f",
                "mov rax, [r10]",
                "mov rsi, [r11]",
                "cmp rax, rsi",
                "jne 1285f",
                "add r10, 8",
                "add r11, 8",
                "sub rcx, 8",
                "jnz 1281b",
                "mov rax, rdx",
                "ret",
                "1282:",
                "test cl, 4",
                "jz 1283f",
                "mov eax, [r10]",
                "mov esi, [r11]",
                "cmp eax, esi",
                "jne 1286f",
                "add r10, 4",
                "add r11, 4",
                "1283:",
                "test cl, 2",
                "jz 1284f",
                "movzx eax, word ptr [r10]",
                "movzx esi, word ptr [r11]",
                "cmp eax, esi",
                "jne 1287f",
                "add r10, 2",
                "add r11, 2",
                "1284:",
                "test cl, 1",
                "jz 1288f",
                "movzx eax, byte ptr [r10]",
                "movzx esi, byte ptr [r11]",
                "cmp eax, esi",
                "je 1288f",
                "mov rax, -1",
                "mov esi, 1",
                "cmova rax, rsi",
                "ret",
                "1285:",
                "bswap rax",
                "bswap rsi",
                "cmp rax, rsi",
                "mov rax, -1",
                "mov esi, 1",
                "cmova rax, rsi",
                "ret",
                "1286:",
                "bswap eax",
                "bswap esi",
                "cmp eax, esi",
                "mov rax, -1",
                "mov esi, 1",
                "cmova rax, rsi",
                "ret",
                "1287:",
                "rol ax, 8",
                "rol si, 8",
                "cmp eax, esi",
                "mov rax, -1",
                "mov esi, 1",
                "cmova rax, rsi",
                "ret",
                "1288:",
                "mov rax, rdx",
                "ret",
                "1299:",
                "xor ecx, ecx",
                "5:",
                "jmp {slow}",
                primary = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                small_mask = const abi::TAG_SMALL_MASK,
                tag_small = const abi::TAG_SMALL,
                word_immed = const WORD_IMMED_MASK,
                subtag_mask = const crate::term::cmp_fast_layout::SUBTAG_MASK,
                hdr_ref = const crate::term::cmp_fast_layout::REF_SUBTAG,
                hdr_refc_bin = const crate::term::cmp_fast_layout::REFC_BIN_SUBTAG,
                hdr_heap_bin = const crate::term::cmp_fast_layout::HEAP_BIN_SUBTAG,
                hdr_sub_bin = const crate::term::cmp_fast_layout::SUB_BIN_SUBTAG,
                heap_bin_off = const crate::term::cmp_fast_layout::HEAP_BIN_OFF,
                bin_span = const crate::term::cmp_fast_layout::BIN_SUBTAG_SPAN,
                ref2 = const crate::term::cmp_fast_layout::REF_2_HEADER,
                tuple2 = const crate::term::cmp_fast_layout::TUPLE_2_HEADER,
                first = const crate::term::cmp_fast_layout::FIRST_WORD,
                bin_bit_len = const crate::term::cmp_fast_layout::BIN_BIT_LEN_OFF,
                refc_byte_len = const crate::term::cmp_fast_layout::REFC_BIN_BYTE_LEN_OFF,
                second = const TUPLE_SECOND_WORD,
                bin_data = const crate::term::cmp_fast_layout::HEAP_BIN_DATA_OFF,
                refc_blob = const crate::term::cmp_fast_layout::REFC_BIN_BLOB_OFF,
                sub_off = const crate::term::cmp_fast_layout::SUB_BIN_OFFSET_OFF,
                sub_orig = const crate::term::cmp_fast_layout::SUB_BIN_ORIG_OFF,
                rc_data = const crate::term::cmp_fast_layout::RC_BINARY_DATA_OFF,
                max_inline_bin = const crate::term::HEAP_BIN_LIMIT,
                match_ctx_bit = const crate::term::cmp_fast_layout::MATCH_CTX_BIT,
                slow = sym cmp_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "cmp x1, x2",
                "b.eq 4f",
                "cbz x3, 12f",
                "sub x15, x1, #{boxed}",
                "sub x16, x2, #{boxed}",
                "orr x15, x15, x16",
                "tst x15, #{primary}",
                "b.ne 11f",
                "ldur x15, [x1, #-{boxed}]",
                "ldur x16, [x2, #-{boxed}]",
                // Fast path 0: 2-word local HDR_REF.
                "cmp x15, #{ref2}",
                "b.ne 8f",
                "cmp x16, #{ref2}",
                "b.ne 7f",
                "ldur x15, [x1, #{first}]",
                "ldur x16, [x2, #{first}]",
                "cmp x15, x16",
                "cset x0, ne",
                "ret",
                // Fast path 1: byte-aligned bitstrings (HDR_REFC_BIN / HDR_HEAP_BIN / HDR_SUB_BIN).
                // Note: HDR_REFC_BIN word 0 is byte_len; HDR_HEAP_BIN and HDR_SUB_BIN word 0 is bit_len.
                "8:",
                "and x17, x15, #{subtag_mask}",
                "sub x17, x17, #{hdr_refc_bin}",
                "cmp x17, #{bin_span}",
                "b.hi 6f",
                "and x16, x16, #{subtag_mask}",
                "sub x16, x16, #{hdr_refc_bin}",
                "cmp x16, #{bin_span}",
                "b.hi 3f",
                // Ultra-fast subcase: HDR_HEAP_BIN vs HDR_HEAP_BIN (both word 0 = bit_len, word-padded).
                "cmp x17, #{heap_bin_off}",
                "b.ne 13f",
                "cmp x16, #{heap_bin_off}",
                "b.ne 13f",
                "ldur x15, [x1, #{bin_bit_len}]",
                "ldur x16, [x2, #{bin_bit_len}]",
                "cmp x15, x16",
                "b.ne 3f",
                "cbz x15, 4f",
                "tst x15, #7",
                "b.ne 5f",
                // No fallback to `slow` past this point; x1/x2/x3 are free.
                "add x1, x1, #{bin_data}",
                "add x2, x2, #{bin_data}",
                "9:",
                "cmp x15, #64",
                "b.ls 10f",
                "ldr x16, [x1], #8",
                "ldr x17, [x2], #8",
                "cmp x16, x17",
                "b.ne 3f",
                "sub x15, x15, #64",
                "b 9b",
                "10:",
                "ldr x16, [x1]",
                "ldr x17, [x2]",
                "eor x16, x16, x17",
                "mov x3, #64",
                "sub x3, x3, x15",
                "lsl x16, x16, x3",
                "cmp x16, #0",
                "cset x0, ne",
                "ret",
                // General byte-aligned binary compare (HEAP_BIN / REFC_BIN / 1-level SUB_BIN).
                // x17 = subtag_a - hdr_refc_bin, x16 = subtag_b - hdr_refc_bin (0=REFC, 4=HEAP, 8=SUB).
                // First normalize both lengths to byte_len without clobbering x1/x2/x3.
                "13:",
                "ldur x15, [x1, #{refc_byte_len}]",
                "cbz x17, 130f",
                "tst x15, #7",
                "b.ne 5f",
                "lsr x15, x15, #3",
                "130:",
                "cbz x16, 131f",
                "ldur x16, [x2, #{bin_bit_len}]",
                "tst x16, #7",
                "b.ne 5f",
                "lsr x16, x16, #3",
                "b 132f",
                "131:",
                "ldur x16, [x2, #{refc_byte_len}]",
                "132:",
                "cmp x15, x16",
                "b.ne 3f",
                "cbz x15, 4f",
                "cmp x15, #{max_inline_bin}",
                "b.hi 5f",
                // Resolve ptr_a into x15.
                "cmp x17, #{heap_bin_off}",
                "b.ne 14f",
                "add x15, x1, #{bin_data}",
                "b 16f",
                "14:",
                "cbnz x17, 15f",
                "ldur x17, [x1, #{refc_blob}]",
                "ldr x15, [x17, #{rc_data}]",
                "b 16f",
                "15:",
                "ldur x15, [x1, #{sub_off}]",
                "tst x15, #7",
                "b.ne 5f",
                "and x15, x15, #{match_ctx_clear}",
                "lsr x15, x15, #3",
                "ldur x17, [x1, #{sub_orig}]",
                "ldur x16, [x17, #-{boxed}]",
                "and x16, x16, #{subtag_mask}",
                "cmp x16, #{hdr_heap_bin}",
                "b.ne 150f",
                "add x17, x17, #{bin_data}",
                "add x15, x15, x17",
                "b 16f",
                "150:",
                "cmp x16, #{hdr_refc_bin}",
                "b.ne 5f",
                "ldur x17, [x17, #{refc_blob}]",
                "ldr x17, [x17, #{rc_data}]",
                "add x15, x15, x17",
                // Resolve ptr_b into x16.
                "16:",
                "ldur x16, [x2, #-{boxed}]",
                "and x16, x16, #{subtag_mask}",
                "cmp x16, #{hdr_heap_bin}",
                "b.ne 160f",
                "add x16, x2, #{bin_data}",
                "b 17f",
                "160:",
                "cmp x16, #{hdr_refc_bin}",
                "b.ne 161f",
                "ldur x17, [x2, #{refc_blob}]",
                "ldr x16, [x17, #{rc_data}]",
                "b 17f",
                "161:",
                "ldur x16, [x2, #{sub_off}]",
                "tst x16, #7",
                "b.ne 5f",
                "and x16, x16, #{match_ctx_clear}",
                "lsr x16, x16, #3",
                "ldur x17, [x2, #{sub_orig}]",
                "ldur x3, [x17, #-{boxed}]",
                "and x3, x3, #{subtag_mask}",
                "cmp x3, #{hdr_heap_bin}",
                "b.ne 162f",
                "add x17, x17, #{bin_data}",
                "add x16, x16, x17",
                "b 17f",
                "162:",
                "cmp x3, #{hdr_refc_bin}",
                "b.ne 22f",
                "ldur x17, [x17, #{refc_blob}]",
                "ldr x17, [x17, #{rc_data}]",
                "add x16, x16, x17",
                // Point of no return: x15 = ptr_a, x16 = ptr_b, compute x3 = byte_len > 0.
                "17:",
                "ldur x3, [x1, #{first}]",
                "ldur x17, [x1, #-{boxed}]",
                "and x17, x17, #{subtag_mask}",
                "cmp x17, #{hdr_refc_bin}",
                "b.eq 170f",
                "lsr x3, x3, #3",
                "170:",
                "cmp x3, #8",
                "b.lo 19f",
                "sub x17, x3, #8",
                "ldr x1, [x15, x17]",
                "ldr x2, [x16, x17]",
                "cmp x1, x2",
                "b.ne 3f",
                "cbz x17, 4f",
                "18:",
                "ldr x1, [x15], #8",
                "ldr x2, [x16], #8",
                "cmp x1, x2",
                "b.ne 3f",
                "subs x17, x17, #8",
                "b.hi 18b",
                "mov x0, xzr",
                "ret",
                "19:",
                "tbz x3, #2, 20f",
                "ldr w1, [x15], #4",
                "ldr w2, [x16], #4",
                "cmp w1, w2",
                "b.ne 3f",
                "20:",
                "tbz x3, #1, 21f",
                "ldrh w1, [x15], #2",
                "ldrh w2, [x16], #2",
                "cmp w1, w2",
                "b.ne 3f",
                "21:",
                "tbz x3, #0, 4f",
                "ldrb w1, [x15]",
                "ldrb w2, [x16]",
                "cmp w1, w2",
                "cset x0, ne",
                "ret",
                "22:",
                "mov x3, #1",
                "b {slow}",
                // Fast path 2: 2-tuple header, elem0/elem1 identity, or word-only
                // immediate mismatch.
                "6:",
                "cmp x15, #{tuple2}",
                "b.ne 5f",
                "cmp x16, #{tuple2}",
                "b.ne 3f",
                "ldur x15, [x1, #{first}]",
                "ldur x16, [x2, #{first}]",
                "cmp x15, x16",
                "b.ne 2f",
                "ldur x15, [x1, #{second}]",
                "ldur x16, [x2, #{second}]",
                "cmp x15, x16",
                "b.eq 4f",
                "2:",
                // ((w & 0xf) | 0x4) == 0xf iff (w & 0xb) == 0xb (atom/small/nil).
                "and w17, w15, #0xf",
                "orr w17, w17, #0x4",
                "cmp w17, #0xf",
                "b.eq 3f",
                "and w17, w16, #0xf",
                "orr w17, w17, #0x4",
                "cmp w17, #0xf",
                "b.eq 3f",
                "b {slow}",
                // Cold tail of Fast path 0: `a` is a 2-word local ref, `b` is not.
                "7:",
                "and x16, x16, #{subtag_mask}",
                "cmp x16, #{hdr_ref}",
                "b.eq 5f",
                "mov x0, #1",
                "ret",
                // Non-boxed exact mismatch: atom/small/nil never exact-equals a different word.
                "11:",
                "and w17, w1, #0xf",
                "orr w17, w17, #0x4",
                "cmp w17, #0xf",
                "b.eq 3f",
                "and w17, w2, #0xf",
                "orr w17, w17, #0x4",
                "cmp w17, #0xf",
                "b.ne 5f",
                "3:",
                "mov x0, #1",
                "ret",
                "4:",
                "mov x0, xzr",
                "ret",
                // Non-exact (`exact == 0`, `a != b`): small-integer and byte-aligned
                // HDR_HEAP_BIN ordering on process stack.
                "12:",
                "and w15, w1, w2",
                "and w15, w15, #{small_mask}",
                "cmp w15, #{tag_small}",
                "b.ne 120f",
                "mov x15, #1",
                "mov x16, #-1",
                "cmp x1, x2",
                "csel x0, x15, x16, gt",
                "ret",
                "120:",
                "sub x15, x1, #{boxed}",
                "sub x16, x2, #{boxed}",
                "orr x15, x15, x16",
                "tst x15, #{primary}",
                "b.ne 5f",
                "ldur x15, [x1, #-{boxed}]",
                "and x15, x15, #{subtag_mask}",
                "cmp x15, #{hdr_heap_bin}",
                "b.ne 126f",
                "ldur x16, [x2, #-{boxed}]",
                "and x16, x16, #{subtag_mask}",
                "cmp x16, #{hdr_heap_bin}",
                "b.ne 126f",
                "ldur x15, [x1, #{bin_bit_len}]",
                "ldur x16, [x2, #{bin_bit_len}]",
                "orr x17, x15, x16",
                "tst x17, #7",
                "b.ne 5f",
                // Point of no return: x3 = min(len_a, len_b), x0 = cmp(len_a, len_b) in {-1, 0, 1}.
                "cmp x15, x16",
                "csel x3, x15, x16, lo",
                "mov x17, #1",
                "mov x16, #-1",
                "csel x0, x17, xzr, hi",
                "csel x0, x16, x0, lo",
                "cbz x3, 125f",
                "add x1, x1, #{bin_data}",
                "add x2, x2, #{bin_data}",
                "121:",
                "cmp x3, #64",
                "b.lo 122f",
                "ldr x15, [x1], #8",
                "ldr x16, [x2], #8",
                "cmp x15, x16",
                "b.ne 123f",
                "subs x3, x3, #64",
                "b.ne 121b",
                "ret",
                "122:",
                "ldr x15, [x1]",
                "ldr x16, [x2]",
                "rev x15, x15",
                "rev x16, x16",
                "mov x17, #64",
                "sub x17, x17, x3",
                "lsr x15, x15, x17",
                "lsr x16, x16, x17",
                "cmp x15, x16",
                "b.eq 125f",
                "mov x15, #1",
                "mov x16, #-1",
                "csel x0, x15, x16, hi",
                "ret",
                "123:",
                "rev x15, x15",
                "rev x16, x16",
                "cmp x15, x16",
                "mov x15, #1",
                "mov x16, #-1",
                "csel x0, x15, x16, hi",
                "125:",
                "ret",
                // Non-exact (`exact == 0`) 1-level byte-aligned HDR_SUB_BIN / HDR_HEAP_BIN
                // ordering on process stack (page-safe 8/4/2/1 tail, zero OOB reads).
                "126:",
                "ldur x17, [x1, #-{boxed}]",
                "and x17, x17, #{subtag_mask}",
                "cmp x17, #{hdr_heap_bin}",
                "b.ne 1261f",
                "add x15, x1, #{bin_data}",
                "b 127f",
                "1261:",
                "cmp x17, #{hdr_sub_bin}",
                "b.ne 5f",
                "ldur x15, [x1, #{sub_off}]",
                "tst x15, #7",
                "b.ne 5f",
                "and x15, x15, #{match_ctx_clear}",
                "lsr x15, x15, #3",
                "ldur x17, [x1, #{sub_orig}]",
                "ldur x3, [x17, #-{boxed}]",
                "and x3, x3, #{subtag_mask}",
                "cmp x3, #{hdr_heap_bin}",
                "b.ne 1262f",
                "add x17, x17, #{bin_data}",
                "add x15, x15, x17",
                "b 127f",
                "1262:",
                "cmp x3, #{hdr_refc_bin}",
                "b.ne 1299f",
                "ldur x17, [x17, #{refc_blob}]",
                "ldr x17, [x17, #{rc_data}]",
                "add x15, x15, x17",
                "127:",
                "ldur x17, [x2, #-{boxed}]",
                "and x17, x17, #{subtag_mask}",
                "cmp x17, #{hdr_heap_bin}",
                "b.ne 1271f",
                "add x16, x2, #{bin_data}",
                "b 128f",
                "1271:",
                "cmp x17, #{hdr_sub_bin}",
                "b.ne 1299f",
                "ldur x16, [x2, #{sub_off}]",
                "tst x16, #7",
                "b.ne 1299f",
                "and x16, x16, #{match_ctx_clear}",
                "lsr x16, x16, #3",
                "ldur x17, [x2, #{sub_orig}]",
                "ldur x3, [x17, #-{boxed}]",
                "and x3, x3, #{subtag_mask}",
                "cmp x3, #{hdr_heap_bin}",
                "b.ne 1272f",
                "add x17, x17, #{bin_data}",
                "add x16, x16, x17",
                "b 128f",
                "1272:",
                "cmp x3, #{hdr_refc_bin}",
                "b.ne 1299f",
                "ldur x17, [x17, #{refc_blob}]",
                "ldr x17, [x17, #{rc_data}]",
                "add x16, x16, x17",
                "128:",
                "ldur x17, [x1, #{bin_bit_len}]",
                "ldur x3, [x2, #{bin_bit_len}]",
                "orr x17, x17, x3",
                "tst x17, #7",
                "b.ne 1299f",
                // Point of no return: x15 = ptr_a, x16 = ptr_b.
                "ldur x1, [x1, #{bin_bit_len}]",
                "lsr x1, x1, #3",
                "ldur x2, [x2, #{bin_bit_len}]",
                "lsr x2, x2, #3",
                "cmp x1, x2",
                "csel x3, x1, x2, lo",
                "mov x17, #1",
                "mov x1, #-1",
                "csel x0, x17, xzr, hi",
                "csel x0, x1, x0, lo",
                "cbz x3, 125b",
                "1281:",
                "cmp x3, #8",
                "b.lo 1282f",
                "ldr x1, [x15], #8",
                "ldr x2, [x16], #8",
                "cmp x1, x2",
                "b.ne 1285f",
                "subs x3, x3, #8",
                "b.ne 1281b",
                "ret",
                "1282:",
                "tbz x3, #2, 1283f",
                "ldr w1, [x15], #4",
                "ldr w2, [x16], #4",
                "cmp w1, w2",
                "b.ne 1286f",
                "1283:",
                "tbz x3, #1, 1284f",
                "ldrh w1, [x15], #2",
                "ldrh w2, [x16], #2",
                "cmp w1, w2",
                "b.ne 1287f",
                "1284:",
                "tbz x3, #0, 125b",
                "ldrb w1, [x15]",
                "ldrb w2, [x16]",
                "cmp w1, w2",
                "b.eq 125b",
                "mov x15, #1",
                "mov x16, #-1",
                "csel x0, x15, x16, hi",
                "ret",
                "1285:",
                "rev x1, x1",
                "rev x2, x2",
                "cmp x1, x2",
                "mov x15, #1",
                "mov x16, #-1",
                "csel x0, x15, x16, hi",
                "ret",
                "1286:",
                "rev w1, w1",
                "rev w2, w2",
                "cmp w1, w2",
                "mov x15, #1",
                "mov x16, #-1",
                "csel x0, x15, x16, hi",
                "ret",
                "1287:",
                "rev16 w1, w1",
                "rev16 w2, w2",
                "cmp w1, w2",
                "mov x15, #1",
                "mov x16, #-1",
                "csel x0, x15, x16, hi",
                "ret",
                "1299:",
                "mov x3, xzr",
                "5:",
                "b {slow}",
                primary = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                small_mask = const abi::TAG_SMALL_MASK,
                tag_small = const abi::TAG_SMALL,
                subtag_mask = const crate::term::cmp_fast_layout::SUBTAG_MASK,
                hdr_ref = const crate::term::cmp_fast_layout::REF_SUBTAG,
                hdr_refc_bin = const crate::term::cmp_fast_layout::REFC_BIN_SUBTAG,
                hdr_heap_bin = const crate::term::cmp_fast_layout::HEAP_BIN_SUBTAG,
                hdr_sub_bin = const crate::term::cmp_fast_layout::SUB_BIN_SUBTAG,
                heap_bin_off = const crate::term::cmp_fast_layout::HEAP_BIN_OFF,
                bin_span = const crate::term::cmp_fast_layout::BIN_SUBTAG_SPAN,
                ref2 = const crate::term::cmp_fast_layout::REF_2_HEADER,
                tuple2 = const crate::term::cmp_fast_layout::TUPLE_2_HEADER,
                first = const crate::term::cmp_fast_layout::FIRST_WORD,
                bin_bit_len = const crate::term::cmp_fast_layout::BIN_BIT_LEN_OFF,
                refc_byte_len = const crate::term::cmp_fast_layout::REFC_BIN_BYTE_LEN_OFF,
                second = const TUPLE_SECOND_WORD,
                bin_data = const crate::term::cmp_fast_layout::HEAP_BIN_DATA_OFF,
                refc_blob = const crate::term::cmp_fast_layout::REFC_BIN_BLOB_OFF,
                sub_off = const crate::term::cmp_fast_layout::SUB_BIN_OFFSET_OFF,
                sub_orig = const crate::term::cmp_fast_layout::SUB_BIN_ORIG_OFF,
                rc_data = const crate::term::cmp_fast_layout::RC_BINARY_DATA_OFF,
                max_inline_bin = const crate::term::HEAP_BIN_LIMIT,
                match_ctx_clear = const crate::term::cmp_fast_layout::MATCH_CTX_CLEAR_MASK,
                slow = sym cmp_on_os,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_make_fun) => {
        compiled_thunks!(@os_body [] make_fun_on_os, crate::exports::make_fun_impl);

        /// Process-stack young-gen bump-alloc fast path for `MakeFun`.
        ///
        /// Looks up the leaked `&'static FunEntry` in `exports::PUB_FUN_CACHE`,
        /// verifies `(xentry, arity, nfree)` and young-gen space (`nfree <= 16` and
        /// `heap_top + (2 + nfree) * 8 <= heap_limit`), and writes the `HDR_FUN`
        /// object directly on the process heap without switching to the OS stack.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers (`ctx`, `heap_top`) and valid `x_regs[0..nfree]`.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "cmp rcx, {max_inline}",
                "ja 9f",
                "lea r10, [r13 + rcx * 8 + 16]",
                "cmp r10, [r15 + {heap_limit}]",
                "ja 9f",
                // Direct-mapped index into `PUB_FUN_CACHE`.
                "mov r8, rsi",
                "shr r8, 3",
                "mov r9, rsi",
                "shr r9, 14",
                "xor r8, r9",
                "mov r9, rdx",
                "shl r9, 5",
                "xor r8, r9",
                "xor r8, rcx",
                "and r8d, {cache_mask}",
                "lea r9, [rip + {pub_cache}]",
                "mov r9, [r9 + r8 * 8]",
                "test r9, r9",
                "jz 9f",
                "cmp [r9 + {fe_code}], rsi",
                "jne 9f",
                "cmp dword ptr [r9 + {fe_arity}], edx",
                "jne 9f",
                "cmp dword ptr [r9 + {fe_nfree}], ecx",
                "jne 9f",
                // Committed: write `[header(HDR_FUN, 1 + nfree), fe, x_regs[0..nfree]]`.
                "lea r8, [rcx + 1]",
                "shl r8, 6",
                "or r8, {hdr_fun}",
                "mov [r13], r8",
                "mov [r13 + 8], r9",
                "test rcx, rcx",
                "jz 2f",
                "lea rdi, [r15 + {x_regs}]",
                "lea r8, [r13 + 16]",
                "xor r9d, r9d",
                "1:",
                "mov r11, [rdi + r9 * 8]",
                "mov [r8 + r9 * 8], r11",
                "add r9, 1",
                "cmp r9, rcx",
                "jb 1b",
                "2:",
                "lea rax, [r13 + {primary_boxed}]",
                "mov r13, r10",
                "ret",
                "9:",
                "jmp {slow}",
                max_inline = const abi::CTX_X_REG_COUNT,
                heap_limit = const abi::CTX_OFF_HEAP_LIMIT,
                cache_mask = const (crate::exports::PUB_FUN_CACHE_SIZE - 1) as i32,
                pub_cache = sym crate::exports::PUB_FUN_CACHE,
                fe_code = const core::mem::offset_of!(crate::term::FunEntry, code),
                fe_arity = const core::mem::offset_of!(crate::term::FunEntry, arity),
                fe_nfree = const core::mem::offset_of!(crate::term::FunEntry, num_free),
                hdr_fun = const beamc_core::abi_names::native_thunk::FUN_HDR_SUBTAG,
                x_regs = const abi::CTX_OFF_X_REGS,
                primary_boxed = const abi::TAG_PRIMARY_BOXED as i32,
                slow = sym make_fun_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "cmp x3, #{max_inline}",
                "b.hi 9f",
                "add x10, x26, x3, lsl #3",
                "add x10, x10, #16",
                "ldr x11, [x28, #{heap_limit}]",
                "cmp x10, x11",
                "b.hi 9f",
                // Direct-mapped index into `PUB_FUN_CACHE`.
                "lsr x9, x1, #3",
                "eor x9, x9, x1, lsr #14",
                "eor x9, x9, x2, lsl #5",
                "eor x9, x9, x3",
                "and x9, x9, #{cache_mask}",
                pub_fun_cache_address!(),
                "add x11, x11, x9, lsl #3",
                "ldar x11, [x11]",
                "cbz x11, 9f",
                "ldr x12, [x11, #{fe_code}]",
                "cmp x12, x1",
                "b.ne 9f",
                "ldr w12, [x11, #{fe_arity}]",
                "cmp w12, w2",
                "b.ne 9f",
                "ldr w12, [x11, #{fe_nfree}]",
                "cmp w12, w3",
                "b.ne 9f",
                // Committed: write `[header(HDR_FUN, 1 + nfree), fe, x_regs[0..nfree]]`.
                "add x12, x3, #1",
                "mov x13, #{hdr_fun}",
                "add x12, x13, x12, lsl #6",
                "str x12, [x26]",
                "str x11, [x26, #8]",
                "cbz x3, 2f",
                "add x12, x28, #{x_regs}",
                "add x13, x26, #16",
                "mov x14, #0",
                "1:",
                "ldr x9, [x12, x14, lsl #3]",
                "str x9, [x13, x14, lsl #3]",
                "add x14, x14, #1",
                "cmp x14, x3",
                "b.lo 1b",
                "2:",
                "add x0, x26, #{primary_boxed}",
                "mov x26, x10",
                "ret",
                "9:",
                "b {slow}",
                max_inline = const abi::CTX_X_REG_COUNT,
                heap_limit = const abi::CTX_OFF_HEAP_LIMIT,
                cache_mask = const (crate::exports::PUB_FUN_CACHE_SIZE - 1),
                pub_cache = sym crate::exports::PUB_FUN_CACHE,
                fe_code = const core::mem::offset_of!(crate::term::FunEntry, code),
                fe_arity = const core::mem::offset_of!(crate::term::FunEntry, arity),
                fe_nfree = const core::mem::offset_of!(crate::term::FunEntry, num_free),
                hdr_fun = const beamc_core::abi_names::native_thunk::FUN_HDR_SUBTAG,
                x_regs = const abi::CTX_OFF_X_REGS,
                primary_boxed = const abi::TAG_PRIMARY_BOXED,
                slow = sym make_fun_on_os,
            );
        }
    };
    (@callee $name:ident, bif_fast::call_direct) => {
        compiled_thunks!(@os_body [] call_direct_on_os, crate::bif_fast::call_direct);

        /// Direct BIF call thunk with process-stack fast paths for `erlang:self/0`,
        /// `erlang:hd/1`, short `erlang:length/1` (0..=15 elements), `erlang:=:=/2`,
        /// `erlang:=/=/2`, and 15 zero-allocation arity-1 leaf BIFs (`not/1`, `tl/1`,
        /// `tuple_size/1`, `map_size/1`, `byte_size/1`, and `is_*/1` predicates).
        ///
        /// Every fast path verifies `!gc_wanted` (`heap_top != heap_limit`) and
        /// `!nif_override(module)` and charges 1 reduction; all other BIFs or slow cases
        /// fall straight through to `call_direct_on_os` with argument registers intact.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers and the direct-BIF argument registers.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "mov eax, esi",
                "shr eax, 20",
                "cmp eax, 64",
                "jae 10f",
                "movabs r10, {fast_mask}",
                "bt r10, rax",
                "jc 1f",
                "jmp 9f",
                "10:",
                "lea r10d, [eax - {leaf_base}]",
                "cmp r10d, {leaf_span}",
                "jae 9f",
                "mov r11d, {leaf_mask}",
                "bt r11d, r10d",
                "jnc 9f",
                "1:",
                // Bail to OS stack if GC is pending (`heap_top == heap_limit`).
                "cmp r13, [r15 + {heap_limit}]",
                "je 9f",
                // Bail to OS stack if this module has a NIF override.
                "mov r10d, esi",
                "and r10d, {mod_mask}",
                "mov r11, [r15 + {nif_ptr}]",
                "mov r9d, r10d",
                "shr r9d, 6",
                "mov r11, [r11 + r9 * 8]",
                "bt r11, r10",
                "jc 9f",
                // Dispatch by direct BIF id (`eax`).
                "cmp eax, {id_self}",
                "jne 2f",
                "sub r14, 1",
                "mov rax, [r15 + {pid_off}]",
                "ret",
                "2:",
                "cmp eax, {id_length}",
                "jne 4f",
                "mov r9, rdx",
                "xor eax, eax",
                "3:",
                "mov r10d, r9d",
                "and r10d, {primary_mask}",
                "cmp r10d, {primary_list}",
                "jne 31f",
                "cmp eax, 15",
                "je 9f",
                "mov r9, [r9 + {cons_tail}]",
                "add eax, 1",
                "jmp 3b",
                "31:",
                "cmp r9, {term_nil}",
                "jne 9f",
                "sub r14, 1",
                "shl rax, {small_shift}",
                "or eax, {tag_small}",
                "ret",
                "4:",
                "cmp eax, {id_eqx}",
                "je 41f",
                "cmp eax, {id_nex}",
                "jne 7f",
                "41:",
                // `eax` is `DIRECT_ID_EQX` or `DIRECT_ID_NEX`.
                "cmp rdx, rcx",
                "je 5f",
                "mov r9d, edx",
                "and r9d, {word_immed}",
                "cmp r9d, {word_immed}",
                "je 6f",
                "mov r9d, ecx",
                "and r9d, {word_immed}",
                "cmp r9d, {word_immed}",
                "jne 9f",
                "6:",
                "sub r14, 1",
                "cmp eax, {id_eqx}",
                "mov eax, {term_false}",
                "mov r9d, {term_true}",
                "cmovne eax, r9d",
                "ret",
                "5:",
                "sub r14, 1",
                "cmp eax, {id_eqx}",
                "mov eax, {term_true}",
                "mov r9d, {term_false}",
                "cmovne eax, r9d",
                "ret",
                "7:",
                // `hd/1` writes nothing, not even below SP: certified code calls it, and a caller
                // without a stack probe leaves room for a return address only.
                "cmp eax, {id_hd}",
                "jne 71f",
                "mov r9d, edx",
                "and r9d, {primary_mask}",
                "cmp r9d, {primary_list}",
                "jne 9f",
                "sub r14, 1",
                "mov rax, [rdx + {cons_head}]",
                "ret",
                "71:",
                // Certified images enforce a zero-push stack floor (R-RT-STACK-LIMIT):
                // bail to the OS stack before writing anything below SP.
                "cmp byte ptr [rip + {certified}], 0",
                "jne 9f",
                // Zero-allocation leaf BIF on the process stack (3 pushes + ret = 32B, 16B aligned).
                "push rsi",
                "push rdx",
                "push rcx",
                "mov rdi, r15",
                "mov esi, eax",
                "call {leaf_fn}",
                "pop rcx",
                "pop rdx",
                "pop rsi",
                "test rax, rax",
                "jz 8f",
                "sub r14, 1",
                "ret",
                "8:",
                "mov rdi, r15",
                "9:",
                "jmp {slow}",
                fast_mask = const DIRECT_FAST_MASK,
                leaf_base = const DIRECT_LEAF_BASE as i32,
                leaf_span = const DIRECT_LEAF_SPAN as i32,
                leaf_mask = const DIRECT_LEAF_MASK as i32,
                heap_limit = const abi::CTX_OFF_HEAP_LIMIT,
                mod_mask = const (beamc_core::abi_names::direct_bif::MODULE_LIMIT - 1),
                nif_ptr = const beamc_core::abi_names::nif::NIF_MODULES_PTR,
                id_self = const DIRECT_ID_SELF,
                id_length = const DIRECT_ID_LENGTH,
                id_hd = const DIRECT_ID_HD,
                id_eqx = const DIRECT_ID_EQX,
                id_nex = const DIRECT_ID_NEX,
                pid_off = const abi::CTX_OFF_PID,
                primary_mask = const abi::TAG_PRIMARY_MASK as i32,
                primary_list = const abi::TAG_PRIMARY_LIST as i32,
                cons_head = const CONS_HEAD_OFF,
                cons_tail = const CONS_TAIL_OFF,
                term_nil = const abi::TERM_NIL as i32,
                small_shift = const abi::SMALL_SHIFT,
                tag_small = const abi::TAG_SMALL as i32,
                word_immed = const WORD_IMMED_MASK as i32,
                term_true = const DIRECT_TERM_TRUE as i32,
                term_false = const DIRECT_TERM_FALSE as i32,
                certified = sym crate::certified::ENABLED,
                leaf_fn = sym crate::bif_fast::fast_leaf_direct,
                slow = sym call_direct_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "lsr w9, w1, #20",
                "cmp w9, #64",
                "b.hs 10f",
                "mov x10, #{fast_mask_lo}",
                "movk x10, #{fast_mask_mid}, lsl #16",
                "movk x10, #{fast_mask_hi}, lsl #32",
                "lsr x10, x10, x9",
                "tbnz x10, #0, 1f",
                "b 9f",
                "10:",
                "sub w10, w9, #{leaf_base}",
                "cmp w10, #{leaf_span}",
                "b.hs 9f",
                "mov w11, #{leaf_mask_lo}",
                "movk w11, #{leaf_mask_hi}, lsl #16",
                "lsr w11, w11, w10",
                "tbz w11, #0, 9f",
                "1:",
                // Bail to OS stack if GC is pending (`heap_top == heap_limit`).
                "ldr x10, [x28, #{heap_limit}]",
                "cmp x26, x10",
                "b.eq 9f",
                // Bail to OS stack if this module has a NIF override.
                "and w10, w1, #{mod_mask}",
                "ldr x11, [x28, #{nif_ptr}]",
                "lsr w12, w10, #6",
                "ldr x11, [x11, x12, lsl #3]",
                "lsr x11, x11, x10",
                "tbnz x11, #0, 9f",
                // Dispatch by direct BIF id (`w9`).
                "cmp w9, #{id_self}",
                "b.ne 2f",
                "sub x27, x27, #1",
                "ldr x0, [x28, #{pid_off}]",
                "ret",
                "2:",
                "cmp w9, #{id_length}",
                "b.ne 4f",
                "mov x10, x2",
                "mov x11, #0",
                "3:",
                "and x12, x10, #{primary_mask}",
                "cmp x12, #{primary_list}",
                "b.ne 31f",
                "cmp x11, #15",
                "b.eq 9f",
                "ldur x10, [x10, #{cons_tail}]",
                "add x11, x11, #1",
                "b 3b",
                "31:",
                "cmp x10, #{term_nil}",
                "b.ne 9f",
                "sub x27, x27, #1",
                "mov x12, #{tag_small}",
                "add x0, x12, x11, lsl #{small_shift}",
                "ret",
                "4:",
                "cmp w9, #{id_eqx}",
                "b.eq 41f",
                "cmp w9, #{id_nex}",
                "b.ne 7f",
                "41:",
                // `w9` is `DIRECT_ID_EQX` or `DIRECT_ID_NEX`.
                "cmp x2, x3",
                "b.eq 5f",
                "mov w12, #{word_immed}",
                "and w10, w2, w12",
                "cmp w10, w12",
                "b.eq 6f",
                "and w10, w3, w12",
                "cmp w10, w12",
                "b.ne 9f",
                "6:",
                "sub x27, x27, #1",
                "mov x10, #{term_false}",
                "mov x11, #{term_true}",
                "cmp w9, #{id_eqx}",
                "csel x0, x10, x11, eq",
                "ret",
                "5:",
                "sub x27, x27, #1",
                "mov x10, #{term_true}",
                "mov x11, #{term_false}",
                "cmp w9, #{id_eqx}",
                "csel x0, x10, x11, eq",
                "ret",
                "7:",
                // `hd/1` writes nothing, not even below SP: certified code calls it, and a caller
                // without a stack probe leaves room for a return address only.
                "cmp w9, #{id_hd}",
                "b.ne 71f",
                "and x12, x2, #{primary_mask}",
                "cmp x12, #{primary_list}",
                "b.ne 9f",
                "sub x27, x27, #1",
                "ldur x0, [x2, #{cons_head}]",
                "ret",
                "71:",
                // Certified images enforce a zero-push stack floor (R-RT-STACK-LIMIT):
                // bail to the OS stack before writing anything below SP.
                certified_enabled_byte!(),
                "cbnz w10, 9f",
                // Zero-allocation leaf BIF on the process stack.
                "stp x30, x0, [sp, #-48]!",
                "stp x1, x2, [sp, #16]",
                "str x3, [sp, #32]",
                "mov x0, x28",
                "mov w1, w9",
                "bl {leaf_fn}",
                "mov x9, x0",
                "ldr x3, [sp, #32]",
                "ldp x1, x2, [sp, #16]",
                "ldp x30, x0, [sp], #48",
                "cbz x9, 9f",
                "mov x0, x9",
                "sub x27, x27, #1",
                "ret",
                "9:",
                "b {slow}",
                fast_mask_lo = const (DIRECT_FAST_MASK & 0xFFFF),
                fast_mask_mid = const ((DIRECT_FAST_MASK >> 16) & 0xFFFF),
                fast_mask_hi = const ((DIRECT_FAST_MASK >> 32) & 0xFFFF),
                leaf_base = const DIRECT_LEAF_BASE,
                leaf_span = const DIRECT_LEAF_SPAN,
                leaf_mask_lo = const (DIRECT_LEAF_MASK & 0xFFFF),
                leaf_mask_hi = const ((DIRECT_LEAF_MASK >> 16) & 0xFFFF),
                heap_limit = const abi::CTX_OFF_HEAP_LIMIT,
                mod_mask = const (beamc_core::abi_names::direct_bif::MODULE_LIMIT - 1),
                nif_ptr = const beamc_core::abi_names::nif::NIF_MODULES_PTR,
                id_self = const DIRECT_ID_SELF,
                id_length = const DIRECT_ID_LENGTH,
                id_hd = const DIRECT_ID_HD,
                id_eqx = const DIRECT_ID_EQX,
                id_nex = const DIRECT_ID_NEX,
                pid_off = const abi::CTX_OFF_PID,
                primary_mask = const abi::TAG_PRIMARY_MASK,
                primary_list = const abi::TAG_PRIMARY_LIST,
                cons_head = const CONS_HEAD_OFF,
                cons_tail = const CONS_TAIL_OFF,
                term_nil = const abi::TERM_NIL,
                small_shift = const abi::SMALL_SHIFT,
                tag_small = const abi::TAG_SMALL,
                word_immed = const WORD_IMMED_MASK,
                term_true = const DIRECT_TERM_TRUE,
                term_false = const DIRECT_TERM_FALSE,
                certified = sym crate::certified::ENABLED,
                leaf_fn = sym crate::bif_fast::fast_leaf_direct,
                slow = sym call_direct_on_os,
            );
        }
    };
    (@callee $name:ident, bif_fast::apply_mfa) => {
        compiled_thunks!(@os_body [] apply_mfa_on_os, crate::bif_fast::apply_mfa);
        compiled_thunks!(@os_body [] apply_mfa_by_name_on_os, crate::bif_fast::apply_mfa_by_name);
        compiled_thunks!(@os_body [] apply_cached_bif_on_os, crate::bif_fast::apply_cached_bif);
        compiled_thunks!(@os_body [] apply_cached_nif_on_os, crate::bif_fast::apply_cached_nif);

        // Compiled code's dynamic `M:F(Args)`: a certified image runs only builtins admitted by name.
        compiled_thunks!(@apply_mfa_body [#[no_mangle] pub] $name, apply_mfa_by_name_on_os);
        // An export fun, whose thunk jumps here (separate symbol so probes keep one entry per call):
        // also runs only builtins admitted by name.
        compiled_thunks!(@apply_mfa_body [] apply_mfa_by_name, apply_mfa_by_name_on_os);
        // The packed MFA, whose thunk jumps here: also the calls an argument row admits.
        compiled_thunks!(@apply_mfa_body [] apply_mfa_or_arg_row, apply_mfa_on_os);
    };
    (@apply_mfa_body [$($declaration:tt)*] $name:ident, $slow:ident) => {
        /// Resolve a linked export in place or dispatch a known BIF on the OS stack.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers and the native resolver arguments.
        #[unsafe(naked)]
        $($declaration)* unsafe extern "C" fn $name() {
            // A forced call-safepoint collection clamps heap_limit to heap_top.
            // The pinned top also catches a compiled heap that has just filled.
            // Option<Box<NifCall>> uses a null pointer for None.
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "cmp r13, [r15 + {limit}]",
                "jae 4f",
                "cmp qword ptr [r15 + {nif_call}], 0",
                "jne 4f",
                "cmp rcx, {max_args}",
                "jae 4f",
                "mov rax, rsi",
                "or rax, rdx",
                "jz 4f",
                "shr rax, {atom_bits}",
                "jnz 4f",
                "mov r8, [r15 + {cache_ptr}]",
                "test r8, r8",
                "jz 4f",
                "mov r9, rdx",
                "shl r9, {atom_bits}",
                "or r9, rsi",
                "mov r10, rcx",
                "shl r10, {arity_shift}",
                "or r9, r10",
                "movabs r10, {hash}",
                "imul r10, r9",
                "shr r10, {index_shift}",
                "mov r11, [rip + {generation}]",
                "cmp r11, [r8 + {cached_generation}]",
                "jne 4f",
                "shl r10, {entry_shift}",
                "lea rax, [r8 + r10 + {entries}]",
                "cmp [rax + {key}], r9",
                "jne 5f",
                "mov rax, [rax + {xentry}]",
                "mov r10, [r15 + {nif_modules}]",
                "mov r11, rsi",
                "shr r11, {atom_shift}",
                "bt qword ptr [r10], r11",
                "jc 4f",
                "ret",
                "4:",
                "jmp {slow}",
                "5:",
                "mov r10, r9",
                "bts r10, {bif_bit}",
                "cmp [rax + {key}], r10",
                "jne 6f",
                "mov r10, [r15 + {nif_modules}]",
                "mov r11, rsi",
                "shr r11, {atom_shift}",
                "bt qword ptr [r10], r11",
                "jc 4b",
                "mov r8, [rax + {xentry}]",
                "jmp {cached_bif}",
                "6:",
                "bts r9, {nif_bit}",
                "cmp [rax + {key}], r9",
                "jne 4b",
                "mov r8, [rax + {xentry}]",
                "jmp {cached_nif}",
                limit = const abi::CTX_OFF_HEAP_LIMIT,
                nif_call = const core::mem::offset_of!(crate::process::Process, nif_call),
                max_args = const abi::CTX_X_MAX_ARGS,
                atom_bits = const crate::exports::fast_mfa::ATOM_BITS,
                arity_shift = const 2 * crate::exports::fast_mfa::ATOM_BITS,
                hash = const crate::exports::fast_mfa::HASH,
                entries = const core::mem::offset_of!(crate::exports::fast_mfa::Cache, entries),
                cached_generation = const core::mem::offset_of!(crate::exports::fast_mfa::Cache, generation),
                cache_ptr = const core::mem::offset_of!(crate::process::Process, fast_mfa_cache),
                index_shift = const crate::exports::fast_mfa::INDEX_SHIFT,
                entry_shift = const core::mem::size_of::<crate::exports::fast_mfa::Entry>().trailing_zeros(),
                key = const core::mem::offset_of!(crate::exports::fast_mfa::Entry, key),
                xentry = const core::mem::offset_of!(crate::exports::fast_mfa::Entry, xentry),
                bif_bit = const crate::exports::fast_mfa::BIF_BIT,
                nif_bit = const crate::exports::fast_mfa::NIF_BIT,
                nif_modules = const core::mem::offset_of!(crate::process::Process, nif_modules),
                atom_shift = const abi::IMMED2_SHIFT,
                generation = sym crate::exports::EXPORT_GENERATION,
                slow = sym $slow,
                cached_bif = sym apply_cached_bif_on_os,
                cached_nif = sym apply_cached_nif_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "ldr x9, [x28, #{limit}]",
                "cmp x26, x9",
                "b.hs 4f",
                "ldr x9, [x28, #{nif_call}]",
                "cbnz x9, 4f",
                "cmp x3, #{max_args}",
                "b.hs 4f",
                "orr x9, x1, x2",
                "cbz x9, 4f",
                "lsr x9, x9, #{atom_bits}",
                "cbnz x9, 4f",
                "ldr x12, [x28, #{cache_ptr}]",
                "cbz x12, 4f",
                mfa_generation_address!(),
                "ldar x9, [x9]",
                "ldr x11, [x12, #{cached_generation}]",
                "cmp x11, x9",
                "b.ne 4f",
                "orr x10, x1, x2, lsl #{atom_bits}",
                "orr x10, x10, x3, lsl #{arity_shift}",
                "movz x11, #{hash0}",
                "movk x11, #{hash1}, lsl #16",
                "movk x11, #{hash2}, lsl #32",
                "movk x11, #{hash3}, lsl #48",
                "mul x11, x10, x11",
                "lsr x11, x11, #{index_shift}",
                "add x9, x12, #{entries}",
                "add x13, x9, x11, lsl #{entry_shift}",
                "ldr x14, [x13, #{key}]",
                "cmp x14, x10",
                "b.ne 5f",
                "ldr x10, [x28, #{nif_modules}]",
                "lsr x9, x1, #{word_shift}",
                "add x10, x10, x9, lsl #3",
                "ldar x10, [x10]",
                "lsr x9, x1, #{atom_shift}",
                "lsrv x10, x10, x9",
                "tbnz x10, #0, 4f",
                "ldr x0, [x13, #{xentry}]",
                "ret",
                "4:",
                "b {slow}",
                "5:",
                "orr x11, x10, #{bif_mask}",
                "cmp x14, x11",
                "b.ne 6f",
                "ldr x10, [x28, #{nif_modules}]",
                "lsr x9, x1, #{word_shift}",
                "add x10, x10, x9, lsl #3",
                "ldar x10, [x10]",
                "lsr x9, x1, #{atom_shift}",
                "lsrv x10, x10, x9",
                "tbnz x10, #0, 4b",
                "ldr x4, [x13, #{xentry}]",
                "b {cached_bif}",
                "6:",
                "orr x10, x10, #{nif_mask}",
                "cmp x14, x10",
                "b.ne 4b",
                "ldr x4, [x13, #{xentry}]",
                "b {cached_nif}",
                limit = const abi::CTX_OFF_HEAP_LIMIT,
                nif_call = const core::mem::offset_of!(crate::process::Process, nif_call),
                max_args = const abi::CTX_X_MAX_ARGS,
                atom_bits = const crate::exports::fast_mfa::ATOM_BITS,
                arity_shift = const 2 * crate::exports::fast_mfa::ATOM_BITS,
                hash0 = const crate::exports::fast_mfa::HASH as u16,
                hash1 = const (crate::exports::fast_mfa::HASH >> 16) as u16,
                hash2 = const (crate::exports::fast_mfa::HASH >> 32) as u16,
                hash3 = const (crate::exports::fast_mfa::HASH >> 48) as u16,
                entries = const core::mem::offset_of!(crate::exports::fast_mfa::Cache, entries),
                cached_generation = const core::mem::offset_of!(crate::exports::fast_mfa::Cache, generation),
                cache_ptr = const core::mem::offset_of!(crate::process::Process, fast_mfa_cache),
                index_shift = const crate::exports::fast_mfa::INDEX_SHIFT,
                entry_shift = const core::mem::size_of::<crate::exports::fast_mfa::Entry>().trailing_zeros(),
                key = const core::mem::offset_of!(crate::exports::fast_mfa::Entry, key),
                xentry = const core::mem::offset_of!(crate::exports::fast_mfa::Entry, xentry),
                bif_mask = const 1u64 << crate::exports::fast_mfa::BIF_BIT,
                nif_mask = const 1u64 << crate::exports::fast_mfa::NIF_BIT,
                nif_modules = const core::mem::offset_of!(crate::process::Process, nif_modules),
                atom_shift = const abi::IMMED2_SHIFT,
                word_shift = const abi::IMMED2_SHIFT + u64::BITS.trailing_zeros(),
                generation = sym crate::exports::EXPORT_GENERATION,
                slow = sym $slow,
                cached_bif = sym apply_cached_bif_on_os,
                cached_nif = sym apply_cached_nif_on_os,
            );
        }
    };
    (@callee $name:ident, bif_fast::apply_mfa_packed) => {
        /// Unpack a 48-bit `(mod_id: u16) | (fun_id: u16 << 16) | (arity: u16 << 32)`
        /// descriptor into tagged atom terms and tail-jump to `apply_mfa_or_arg_row`.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers and the packed MFA key in `rsi` / `x1`.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "mov rcx, rsi",
                "shr rcx, 32",
                "mov edx, esi",
                "shr edx, 16",
                "shl rdx, {shift}",
                "or rdx, {atom}",
                "movzx esi, si",
                "shl rsi, {shift}",
                "or rsi, {atom}",
                "jmp {target}",
                shift = const abi::IMMED2_SHIFT,
                atom = const abi::TAG_ATOM,
                target = sym apply_mfa_or_arg_row,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "lsr x3, x1, #32",
                "ubfx x2, x1, #16, #16",
                "and x1, x1, #0xFFFF",
                "mov x9, #{atom}",
                "add x2, x9, x2, lsl #{shift}",
                "add x1, x9, x1, lsl #{shift}",
                "b {target}",
                shift = const abi::IMMED2_SHIFT,
                atom = const abi::TAG_ATOM,
                target = sym apply_mfa_or_arg_row,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_apply_fun) => {
        compiled_thunks!(@os_body [] apply_fun_on_os, crate::exports::beamrt_apply_fun);

        /// Resolve a local closure or external export fun without leaving the process stack.
        /// Preserve the resolver arguments and the caller's return address on every slow edge.
        ///
        /// # Safety
        /// Requires the compiled BEAM ABI and a valid tagged term in the second
        /// platform argument register. The first and third hold `ctx` and arity.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            // HDR_FUN is [header, FunEntry pointer, captures...]. The header's
            // arity includes the descriptor word. Only copy into inline x slots.
            // HDR_EXPORT is [header(arity=3), module_atom, function_atom, arity_small];
            // after verifying its arity matches `call_arity`, tail-jump into
            // `apply_mfa_by_name`: the call is the dynamic `M:F(Args)` of its name.
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "mov eax, esi",
                "and eax, {primary_mask}",
                "cmp eax, {boxed}",
                "jne 4f",
                "mov r10, [rsi - {boxed}]",
                "mov eax, r10d",
                "and eax, {subtag_mask}",
                "cmp eax, {fun}",
                "jne 5f",
                "mov r11, [rsi + {entry}]",
                "mov eax, [r11 + {arity}]",
                "cmp rdx, rax",
                "jne 4f",
                "shr r10, {arity_shift}",
                "sub r10, 1",
                "cmp r10, {limit}",
                "ja 4f",
                "lea rcx, [rdx + r10]",
                "cmp rcx, {limit}",
                "ja 4f",
                // An ETF descriptor for unavailable remote code has a null entry.
                "mov rax, [r11 + {code}]",
                "test rax, rax",
                "je 4f",
                "test r10, r10",
                "je 3f",
                "lea r9, [r15 + rdx * 8 + {xregs}]",
                "lea r11, [rsi + {free}]",
                "2:",
                "mov rcx, [r11]",
                "mov [r9], rcx",
                "add r11, 8",
                "add r9, 8",
                "dec r10",
                "jne 2b",
                "3:",
                "ret",
                "4:",
                "jmp {slow}",
                "5:",
                "cmp eax, {export}",
                "jne 4b",
                "shr r10, {arity_shift}",
                "cmp r10, {export_hdr_arity}",
                "jne 4b",
                "mov rcx, [rsi + {export_arity}]",
                "mov eax, ecx",
                "and eax, {small_mask}",
                "cmp eax, {small_tag}",
                "jne 4b",
                "sar rcx, {small_shift}",
                "cmp rcx, rdx",
                "jne 4b",
                "mov rdx, [rsi + {export_fun}]",
                "mov rsi, [rsi + {export_mod}]",
                "jmp {apply_mfa}",
                primary_mask = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                subtag_mask = const local_fun_layout::SUBTAG_MASK,
                fun = const local_fun_layout::SUBTAG,
                export = const export_fun_layout::SUBTAG,
                export_hdr_arity = const export_fun_layout::ARITY,
                arity_shift = const local_fun_layout::ARITY_SHIFT,
                entry = const local_fun_layout::ENTRY,
                arity = const core::mem::offset_of!(crate::term::FunEntry, arity),
                code = const core::mem::offset_of!(crate::term::FunEntry, code),
                free = const local_fun_layout::CAPTURES,
                export_mod = const export_fun_layout::MODULE,
                export_fun = const export_fun_layout::FUNCTION,
                export_arity = const export_fun_layout::ARITY_TERM,
                small_mask = const abi::TAG_SMALL_MASK,
                small_tag = const abi::TAG_SMALL,
                small_shift = const abi::SMALL_SHIFT,
                xregs = const abi::CTX_OFF_X_REGS,
                limit = const abi::CTX_X_REG_COUNT,
                slow = sym apply_fun_on_os,
                apply_mfa = sym apply_mfa_by_name,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "and x9, x1, #{primary_mask}",
                "cmp x9, #{boxed}",
                "b.ne 4f",
                "ldur x9, [x1, #-{boxed}]",
                "and x10, x9, #{subtag_mask}",
                "cmp x10, #{fun}",
                "b.ne 5f",
                "ldur x11, [x1, #{entry}]",
                "ldr w10, [x11, #{arity}]",
                "cmp x2, x10",
                "b.ne 4f",
                "lsr x9, x9, #{arity_shift}",
                "sub x9, x9, #1",
                "cmp x9, #{limit}",
                "b.hi 4f",
                "add x10, x2, x9",
                "cmp x10, #{limit}",
                "b.hi 4f",
                "ldr x10, [x11, #{code}]",
                "cbz x10, 4f",
                "cbz x9, 3f",
                "add x11, x28, #{xregs}",
                "add x11, x11, x2, lsl #3",
                "add x12, x1, #{free}",
                "2:",
                "ldr x13, [x12], #8",
                "str x13, [x11], #8",
                "subs x9, x9, #1",
                "b.ne 2b",
                "3:",
                "mov x0, x10",
                "ret",
                "4:",
                "b {slow}",
                "5:",
                "cmp x10, #{export}",
                "b.ne 4b",
                "lsr x9, x9, #{arity_shift}",
                "cmp x9, #{export_hdr_arity}",
                "b.ne 4b",
                "ldur x11, [x1, #{export_arity}]",
                "and x10, x11, #{small_mask}",
                "cmp x10, #{small_tag}",
                "b.ne 4b",
                "asr x11, x11, #{small_shift}",
                "cmp x11, x2",
                "b.ne 4b",
                "mov x3, x2",
                "ldur x2, [x1, #{export_fun}]",
                "ldur x1, [x1, #{export_mod}]",
                "b {apply_mfa}",
                primary_mask = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                subtag_mask = const local_fun_layout::SUBTAG_MASK,
                fun = const local_fun_layout::SUBTAG,
                export = const export_fun_layout::SUBTAG,
                export_hdr_arity = const export_fun_layout::ARITY,
                arity_shift = const local_fun_layout::ARITY_SHIFT,
                entry = const local_fun_layout::ENTRY,
                free = const local_fun_layout::CAPTURES,
                arity = const core::mem::offset_of!(crate::term::FunEntry, arity),
                code = const core::mem::offset_of!(crate::term::FunEntry, code),
                export_mod = const export_fun_layout::MODULE,
                export_fun = const export_fun_layout::FUNCTION,
                export_arity = const export_fun_layout::ARITY_TERM,
                small_mask = const abi::TAG_SMALL_MASK,
                small_tag = const abi::TAG_SMALL,
                small_shift = const abi::SMALL_SHIFT,
                xregs = const abi::CTX_OFF_X_REGS,
                limit = const abi::CTX_X_REG_COUNT,
                slow = sym apply_fun_on_os,
                apply_mfa = sym apply_mfa_by_name,
            );
        }
    };
    (@callee $name:ident, $module:ident::$helper:ident) => {
        compiled_thunks!(@os $name, crate::$module::$helper);
    };
    (@os $name:ident, $helper:path) => {
        compiled_thunks!(@os_body [#[no_mangle] pub] $name, $helper);
    };
    (@os_body [$($declaration:tt)*] $name:ident, $helper:path) => {
        /// Machine-code entry for a helper called from the BEAM stack.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers and the helper's arguments
        /// in the platform registers. Call through the compiler ABI.
        #[unsafe(naked)]
        $($declaration)* unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "pop r11",
                "mov [r15 + {spc}], r11",
                "mov [r15 + {ssp}], rsp",
                "mov [r15 + {heap}], r13",
                "mov [r15 + {reds}], r14",
                "mov [r15 + {cs}], rbx",
                "mov [r15 + {cs} + 8], rbp",
                "mov [r15 + {cs} + 16], r12",
                "mov rsp, [r15 + {os_sp}]",
                "and rsp, -16",
                "mov rdi, r15",
                "call {helper}",
                "jmp {resume}",
                spc = const abi::CTX_OFF_SAVED_PC,
                ssp = const abi::CTX_OFF_SAVED_SP,
                heap = const abi::CTX_OFF_HEAP_TOP,
                reds = const abi::CTX_OFF_REDS_LEFT,
                cs = const OFF_CS_REGS,
                os_sp = const abi::CTX_OFF_SCHED_OS_SP,
                helper = sym $helper,
                resume = sym return_to_compiled,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                ".p2align 6",
                "str x30, [x28, #{spc}]",
                "mov x9, sp",
                "str x9, [x28, #{ssp}]",
                "str x26, [x28, #{heap}]",
                "str x27, [x28, #{reds}]",
                "add x9, x28, #{cs}",
                "stp x19, x20, [x9, #0]",
                "stp x21, x22, [x9, #16]",
                "stp x23, x24, [x9, #32]",
                "str x25, [x9, #48]",
                "ldr x9, [x28, #{os_sp}]",
                "mov sp, x9",
                "mov x0, x28",
                "bl {helper}",
                "b {resume}",
                spc = const abi::CTX_OFF_SAVED_PC,
                ssp = const abi::CTX_OFF_SAVED_SP,
                heap = const abi::CTX_OFF_HEAP_TOP,
                reds = const abi::CTX_OFF_REDS_LEFT,
                cs = const OFF_CS_REGS,
                os_sp = const abi::CTX_OFF_SCHED_OS_SP,
                helper = sym $helper,
                resume = sym return_to_compiled,
            );
        }
    };
    (@emit $grow_name:ident; $($name:ident, $module:ident::$helper:ident;)*) => {
        $(compiled_thunks!(@callee $name, $module::$helper);)*

        /// Stack growth runs before a frame exists. Keep the original return
        /// address and the function arguments across the call on the OS stack.
        ///
        /// # Safety
        /// Requires the pre-prologue compiler ABI, including the frame size
        /// and the incoming link register on AArch64.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $grow_name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "pop r11",
                "mov [r15 + {ssp}], rsp",
                "mov rsp, [r15 + {os_sp}]",
                "push rdi",
                "push rsi",
                "push rdx",
                "push rcx",
                "push r8",
                "push r9",
                "push r11",
                "mov rdi, r15",
                "mov rsi, r{frame}",
                "call {grow}",
                "pop r11",
                "pop r9",
                "pop r8",
                "pop rcx",
                "pop rdx",
                "pop rsi",
                "pop rdi",
                "mov rsp, [r15 + {ssp}]",
                "push r11",
                "ret",
                "ud2",
                ssp = const abi::CTX_OFF_SAVED_SP,
                os_sp = const abi::CTX_OFF_SCHED_OS_SP,
                frame = const beamc_core::abi_names::native_thunk::X86_GROW_FRAME,
                grow = sym grow_helper,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "mov x11, sp",
                "str x11, [x28, #{ssp}]",
                "ldr x11, [x28, #{os_sp}]",
                "mov sp, x11",
                "stp x0, x1, [sp, #-80]!",
                "stp x2, x3, [sp, #16]",
                "stp x4, x5, [sp, #32]",
                "stp x6, x7, [sp, #48]",
                "stp x30, x{link}, [sp, #64]",
                "mov x0, x28",
                "mov x1, x{frame}",
                "bl {grow}",
                "ldp x17, x30, [sp, #64]",
                "ldp x6, x7, [sp, #48]",
                "ldp x4, x5, [sp, #32]",
                "ldp x2, x3, [sp, #16]",
                "ldp x0, x1, [sp], #80",
                "ldr x11, [x28, #{ssp}]",
                "mov sp, x11",
                "br x17",
                "brk #0",
                ssp = const abi::CTX_OFF_SAVED_SP,
                os_sp = const abi::CTX_OFF_SCHED_OS_SP,
                frame = const beamc_core::abi_names::native_thunk::A64_GROW_FRAME,
                link = const beamc_core::abi_names::native_thunk::A64_GROW_LINK,
                grow = sym grow_helper,
            );
        }
    };
}
beamc_core::native_thunks!(compiled_thunks);

#[cfg(not(test))]
use crate::exports::beamrt_grow_stack as grow_helper;

/// `beamrt_grow_stack`, then garbage in every register a C function may change: the grow thunk has to
/// keep its arguments itself, whatever registers this build of the Rust function happens to use.
#[cfg(test)]
#[unsafe(naked)]
unsafe extern "C" fn grow_helper(ctx: *mut ProcessCtx, need: u64) -> u64 {
    #[cfg(target_arch = "x86_64")]
    core::arch::naked_asm!(
        "sub rsp, 8", "call {grow}", "add rsp, 8",
        "mov rax, -1", "mov rcx, rax", "mov rdx, rax", "mov rsi, rax", "mov rdi, rax",
        "mov r8, rax", "mov r9, rax", "mov r10, rax", "mov r11, rax",
        "ret",
        grow = sym crate::exports::beamrt_grow_stack,
    );
    #[cfg(target_arch = "aarch64")]
    core::arch::naked_asm!(
        "stp x29, x30, [sp, #-16]!", "bl {grow}", "ldp x29, x30, [sp], #16",
        "mov x0, #-1", "mov x1, x0", "mov x2, x0", "mov x3, x0", "mov x4, x0", "mov x5, x0",
        "mov x6, x0", "mov x7, x0", "mov x8, x0", "mov x9, x0", "mov x10, x0", "mov x11, x0",
        "mov x12, x0", "mov x13, x0", "mov x14, x0", "mov x15, x0", "mov x16, x0", "mov x17, x0",
        "ret",
        grow = sym crate::exports::beamrt_grow_stack,
    );
}

// A mark is reached by a BEAM return, before any result move or exception
// test. Save all ABI result words (mach::ret_loc also passes floats as bits)
// and canonical CSRs before calling Rust on the OS stack. The process stack
// now starts at the caller's CFA. Both paths finish via return_to_compiled.
const MARKS: usize = core::mem::offset_of!(crate::process::Process, return_marks);
const _: () = assert!(core::mem::offset_of!(crate::gc::marks::Marks, results) == 0);

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn beamrt_return_mark() {
    #[cfg(target_arch = "x86_64")]
    core::arch::naked_asm!(
        "mov r10, [r15 + {marks}]",
        "mov [r10], rax",
        "mov [r10 + 8], rdx",
        "mov [r10 + 16], rcx",
        "mov [r10 + 24], rsi",
        "mov [r10 + 32], rdi",
        "mov [r10 + 40], r8",
        "mov [r15 + {cs}], rbx",
        "mov [r15 + {cs} + 8], rbp",
        "mov [r15 + {cs} + 16], r12",
        "mov [r15 + {ssp}], rsp",
        "mov [r15 + {heap}], r13",
        "mov [r15 + {reds}], r14",
        "mov rsp, [r15 + {os_sp}]",
        "and rsp, -16",
        "mov rdi, r15",
        "call {hit}",
        "test al, al",
        "jz {resume}",
        "mov rdi, r15",
        "jmp {suspend}",
        marks = const MARKS,
        cs = const OFF_CS_REGS,
        ssp = const abi::CTX_OFF_SAVED_SP,
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        hit = sym crate::gc::marks::hit,
        resume = sym resume_return,
        suspend = sym beamrt_t2_suspend,
    );
    #[cfg(target_arch = "aarch64")]
    core::arch::naked_asm!(
        "ldr x9, [x28, #{marks}]",
        "stp x0, x1, [x9]",
        "stp x2, x3, [x9, #16]",
        "stp x4, x5, [x9, #32]",
        "stp x6, x7, [x9, #48]",
        "add x9, x28, #{cs}",
        "stp x19, x20, [x9]",
        "stp x21, x22, [x9, #16]",
        "stp x23, x24, [x9, #32]",
        "str x25, [x9, #48]",
        "mov x9, sp",
        "str x9, [x28, #{ssp}]",
        "str x26, [x28, #{heap}]",
        "str x27, [x28, #{reds}]",
        "ldr x9, [x28, #{os_sp}]",
        "mov sp, x9",
        "mov x0, x28",
        "bl {hit}",
        "cbnz w0, 2f",
        "b {resume}",
        "2:",
        "mov x0, x28",
        "b {suspend}",
        marks = const MARKS,
        cs = const OFF_CS_REGS,
        ssp = const abi::CTX_OFF_SAVED_SP,
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        hit = sym crate::gc::marks::hit,
        resume = sym resume_return,
        suspend = sym beamrt_t2_suspend,
    );
}

// Entered directly or as the nonzero helper of beamrt_t2_suspend. No Rust
// frames survive the suspension. return_to_compiled resets SP and uses ret.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn resume_return() -> ! {
    #[cfg(target_arch = "x86_64")]
    core::arch::naked_asm!(
        "endbr64",
        "mov qword ptr [r15 + {rf}], 0",
        "mov r10, [r15 + {marks}]",
        "mov rax, [r10]",
        "mov rdx, [r10 + 8]",
        "mov rcx, [r10 + 16]",
        "mov rsi, [r10 + 24]",
        "mov rdi, [r10 + 32]",
        "mov r8, [r10 + 40]",
        "jmp {back}",
        marks = const MARKS,
        rf = const OFF_RESUME_FN,
        back = sym return_to_compiled,
    );
    #[cfg(target_arch = "aarch64")]
    core::arch::naked_asm!(
        "hint #34",
        "str xzr, [x28, #{rf}]",
        "ldr x9, [x28, #{marks}]",
        "ldp x0, x1, [x9]",
        "ldp x2, x3, [x9, #16]",
        "ldp x4, x5, [x9, #32]",
        "ldp x6, x7, [x9, #48]",
        "b {back}",
        marks = const MARKS,
        rf = const OFF_RESUME_FN,
        back = sym return_to_compiled,
    );
}

/// Suspends the beamc-code process whose helper is running on the OS stack (`rdi`/`x0` =
/// ctx; `Process::yield_reason`, `resume_fn` and `resume_args` already set). Never returns
/// to the caller: control goes back to the scheduler inside [`beamrt_ctx_switch_in`].
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_t2_suspend(ctx: *mut ProcessCtx) -> ! {
    core::arch::naked_asm!(
        "mov rax, [rdi + {ssp}]",
        "sub rax, 56",
        "mov [rax], rdi",
        "xor ecx, ecx",
        "mov [rax + 8], rcx",
        "mov [rax + 16], rcx",
        "mov [rax + 24], rcx",
        "mov [rax + 32], rcx",
        "mov [rax + 40], rcx",
        "lea rcx, [rip + 5f]",
        "mov [rax + 48], rcx",
        "mov [rdi + {sw_sp}], rax",
        "mov rsp, [rdi + {os_sp}]",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        // Resume stub: r15 = ctx, rsp = saved_sp.
        "5:",
        "mov rdi, r15",
        "mov rsi, [r15 + {ra}]",
        "mov rdx, [r15 + {ra} + 8]",
        "mov rcx, [r15 + {ra} + 16]",
        "mov rax, [r15 + {rf}]",
        "test rax, rax",
        "jz 6f",
        "mov rsp, [r15 + {os_sp}]",
        // The saved scheduler frame has a return-address bias. The resumed
        // helper may be an ordinary C function, so align before calling it.
        "and rsp, -16",
        "call rax",
        "jmp {resume}",
        // `resume_fn == 0`: plain resumption (yield), the helper "returns" 0.
        "6:",
        "xor eax, eax",
        "jmp {resume}",
        ssp = const abi::CTX_OFF_SAVED_SP,
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        sw_sp = const OFF_SWITCH_SP,
        ra = const OFF_RESUME_ARGS,
        rf = const OFF_RESUME_FN,
        resume = sym return_to_compiled,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_t2_suspend(ctx: *mut ProcessCtx) -> ! {
    core::arch::naked_asm!(
        "ldr x9, [x0, #{ssp}]",
        "sub x9, x9, #160",
        "stp xzr, xzr, [x9, #0]",
        "stp xzr, xzr, [x9, #16]",
        "stp xzr, xzr, [x9, #32]",
        "stp xzr, xzr, [x9, #48]",
        "stp xzr, x0, [x9, #64]",
        "adr x10, 5f",
        "stp xzr, x10, [x9, #80]",
        "stp xzr, xzr, [x9, #96]",
        "stp xzr, xzr, [x9, #112]",
        "stp xzr, xzr, [x9, #128]",
        "stp xzr, xzr, [x9, #144]",
        "str x9, [x0, #{sw_sp}]",
        "ldr x9, [x0, #{os_sp}]",
        "mov sp, x9",
        a64_restore!(),
        // Resume stub: x28 = ctx, sp = saved_sp.
        "5:",
        "mov x0, x28",
        "ldr x1, [x28, #{ra}]",
        "ldr x2, [x28, #{ra} + 8]",
        "ldr x3, [x28, #{ra} + 16]",
        "ldr x9, [x28, #{rf}]",
        "cbz x9, 6f",
        "ldr x10, [x28, #{os_sp}]",
        "mov sp, x10",
        "blr x9",
        "b {resume}",
        // `resume_fn == 0`: plain resumption (yield), the helper "returns" 0.
        "6:",
        "mov x0, #0",
        "b {resume}",
        ssp = const abi::CTX_OFF_SAVED_SP,
        os_sp = const abi::CTX_OFF_SCHED_OS_SP,
        sw_sp = const OFF_SWITCH_SP,
        ra = const OFF_RESUME_ARGS,
        rf = const OFF_RESUME_FN,
        resume = sym return_to_compiled,
    )
}

/// Calls a beamc BEAM-ABI entry (`x-entry`: arguments in `ctx.x_regs`) from Rust running on
/// the process stack: installs the pinned registers from `ctx`, calls `entry`, writes
/// `heap_top`/`reds_left` back and returns the result (THE_NON_VALUE + pending exception on
/// failure). Every callee-saved register is preserved (BEAM code treats them as scratch).
#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_call_xentry(ctx: *mut ProcessCtx, entry: usize) -> u64 {
    core::arch::naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "sub rsp, 8",
        "mov r15, rdi",
        "mov r14, [r15 + {reds}]",
        "mov r13, [r15 + {htop}]",
        "call rsi",
        "mov [r15 + {reds}], r14",
        "mov [r15 + {htop}], r13",
        "add rsp, 8",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        reds = const abi::CTX_OFF_REDS_LEFT,
        htop = const abi::CTX_OFF_HEAP_TOP,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_call_xentry(ctx: *mut ProcessCtx, entry: usize) -> u64 {
    core::arch::naked_asm!(
        a64_save!(),
        "mov x28, x0",
        "ldr x27, [x28, #{reds}]",
        "ldr x26, [x28, #{htop}]",
        "blr x1",
        "str x27, [x28, #{reds}]",
        "str x26, [x28, #{htop}]",
        a64_restore!(),
        reds = const abi::CTX_OFF_REDS_LEFT,
        htop = const abi::CTX_OFF_HEAP_TOP,
    )
}

/// Runtime copy of beamc's `beamc_xret` (BEAM-ABI return of `ctx.x_regs[0]`), used when no
/// compiled program registered its own.
#[unsafe(naked)]
#[no_mangle]
pub unsafe extern "C" fn beamrt_xret() {
    #[cfg(target_arch = "x86_64")]
    core::arch::naked_asm!(
        "mov rax, [r15 + {x0}]",
        "ret",
        x0 = const abi::CTX_OFF_X_REGS,
    );
    #[cfg(target_arch = "aarch64")]
    core::arch::naked_asm!(
        "ldr x0, [x28, #{x0}]",
        "ret",
        x0 = const abi::CTX_OFF_X_REGS,
    );
}

/// Current stack pointer (approximate: address of a local).
#[inline(never)]
pub fn current_sp() -> usize {
    let x = 0u8;
    core::hint::black_box(&x) as *const u8 as usize
}

#[cfg(test)]
mod tests {
    /// Inspect the linked driver, including optimizer-introduced TLS reads.
    /// Both Linux CI architectures have native binutils.
    #[cfg(target_os = "linux")]
    #[test]
    fn driver_has_no_thread_local_access() {
        let out = std::process::Command::new("objdump")
            .arg("--disassemble=beamrt_drive")
            .arg(std::env::current_exe().unwrap())
            .output().unwrap();
        let body = String::from_utf8(out.stdout).unwrap().to_ascii_lowercase();
        assert!(out.status.success() && body.contains("<beamrt_drive>:"), "{body}");
        for access in ["tpidr_el0", "tpidrro_el0", "fs:", "gs:", "__tls_get_addr"] {
            assert!(!body.contains(access), "{access} in driver: {body}");
        }
    }

    use super::*;
    use std::sync::atomic::Ordering;

    #[test]
    fn stacks_start_above_the_lowest_supported_address() {
        assert!(!stack_lo_supported(0));
        assert!(!stack_lo_supported((1 << 31) + 63));
        assert!(stack_lo_supported((1 << 31) + 64));
        let stacks: Vec<Stack> = (0..40).map(|_| alloc_stack(64 * 1024)).collect();
        for s in &stacks {
            assert!(stack_lo_supported(s.lo), "stack at {:#x}", s.lo);
        }
        for s in stacks {
            free_stack(s);
        }
    }

    /// Words written at the top, middle and bottom pages of a stack while it is owned.
    fn pattern_slots(s: &Stack) -> [usize; 3] {
        [s.hi - 64, s.lo + (s.hi - s.lo) / 2, s.lo + 4096]
    }

    #[test]
    fn concurrent_alloc_free_never_zeroes_live_stacks() {
        // A private size class (128 KiB) so runtime tests do not share the pool.
        const RESERVE: usize = 128 * 1024;
        const THREADS: usize = 8;
        const HELD: usize = 160; // 8 x 160 = 1280 live stacks > HOT_STACKS
        const ROUNDS: usize = 40;
        let releases0 = SLAB_RELEASES.load(Ordering::Relaxed);
        // In the first round every thread holds its stacks before any frees them: 1280 live
        // stacks, so the frees push the free list past `HOT_STACKS` and the release path is
        // reached (usually while other threads' stacks are still live). Without this the threads
        // may run one after another (160 live at a time) and the release path is never reached.
        // A bounded wait, not a `Barrier`: a thread that panics before it holds its stacks must
        // fail the test, not hang the others.
        let holding = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let hs: Vec<_> = (0..THREADS)
            .map(|t| {
                let holding = holding.clone();
                std::thread::spawn(move || {
                    for round in 0..ROUNDS {
                        let mut held: Vec<(Stack, u64)> = Vec::with_capacity(HELD);
                        for i in 0..HELD {
                            let s = alloc_stack(RESERVE);
                            let tag = ((t as u64) << 48) | ((round as u64) << 24) | i as u64 | 1;
                            for a in pattern_slots(&s) {
                                unsafe { *(a as *mut u64) = tag };
                            }
                            held.push((s, tag));
                        }
                        if round == 0 {
                            holding.fetch_add(1, Ordering::SeqCst);
                            let deadline =
                                std::time::Instant::now() + std::time::Duration::from_secs(10);
                            while holding.load(Ordering::SeqCst) < THREADS
                                && std::time::Instant::now() < deadline
                            {
                                std::thread::yield_now();
                            }
                        } else {
                            std::thread::yield_now();
                        }
                        for (s, tag) in held {
                            for a in pattern_slots(&s) {
                                let v = unsafe { *(a as *const u64) };
                                assert_eq!(v, tag, "live stack page was released under its owner");
                            }
                            free_stack(s);
                        }
                    }
                })
            })
            .collect();
        for h in hs {
            h.join().unwrap();
        }
        assert!(
            SLAB_RELEASES.load(Ordering::Relaxed) > releases0,
            "the slab release path must have been exercised"
        );
    }

    #[test]
    fn bif_cmp_thunk_fastpath_handles_refs_heap_bins_and_tuple2_without_ctx() {
        use crate::term::{cmp_fast_layout as cmp_lay, Eterm};
        extern "C" {
            fn beamrt_bif_cmp_thunk(ctx: *mut ProcessCtx, a: u64, b: u64, exact: u64) -> u64;
        }
        // Passing a null ProcessCtx proves every assertion below resolves entirely
        // on the process stack without touching ctx or switching to the OS stack.
        let cmp_fast = |a: Eterm, b: Eterm| unsafe {
            beamrt_bif_cmp_thunk(core::ptr::null_mut(), a.0, b.0, 1)
        };

        // 1. Identical words / pointers.
        assert_eq!(cmp_fast(Eterm::small(42), Eterm::small(42)), 0);
        assert_eq!(cmp_fast(Eterm::OK, Eterm::OK), 0);

        // 2. 2-word local HDR_REF: equality depends only on word(0), ignoring alias word(1).
        let ref_a: [u64; 3] = [cmp_lay::REF_2_HEADER, 0x1234_5678_9abc_def0, 0];
        let ref_a_alias: [u64; 3] = [cmp_lay::REF_2_HEADER, 0x1234_5678_9abc_def0, 999];
        let ref_b: [u64; 3] = [cmp_lay::REF_2_HEADER, 0x1234_5678_9abc_def1, 0];
        let ta = Eterm::make_boxed(ref_a.as_ptr());
        let ta_alias = Eterm::make_boxed(ref_a_alias.as_ptr());
        let tb = Eterm::make_boxed(ref_b.as_ptr());
        assert_eq!(cmp_fast(ta, ta), 0);
        assert_eq!(cmp_fast(ta, ta_alias), 0);
        assert_eq!(cmp_fast(ta, tb), 1);

        // HDR_REF vs non-REF boxed subtags (including HDR_EXT_REF and HDR_TUPLE).
        let ext_ref: [u64; 4] = [cmp_lay::EXT_REF_3_HEADER, Eterm::OK.0, Eterm::small(1).0, Eterm::small(2).0];
        let tuple2: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, Eterm::small(1).0];
        let t_ext_ref = Eterm::make_boxed(ext_ref.as_ptr());
        let t_tup2 = Eterm::make_boxed(tuple2.as_ptr());
        assert_eq!(cmp_fast(ta, t_ext_ref), 1);
        assert_eq!(cmp_fast(ta, t_tup2), 1);

        // 3. Byte-aligned HDR_HEAP_BIN: empty, 1..=64 bytes, dirty tail padding,
        // single-byte flips, and mismatched bit sizes.
        let empty_a: [u64; 2] = [cmp_lay::heap_bin_header(0), 0];
        let empty_b: [u64; 2] = [cmp_lay::heap_bin_header(0), 0];
        assert_eq!(
            cmp_fast(Eterm::make_boxed(empty_a.as_ptr()), Eterm::make_boxed(empty_b.as_ptr())),
            0
        );

        for len in [1usize, 2, 7, 8, 9, 15, 16, 17, 24, 31, 32, 63, 64] {
            let words = len.div_ceil(8);
            let mut buf_a = vec![0u64; 2 + words];
            let mut buf_b = vec![u64::MAX; 2 + words]; // dirty padding in tail bytes!
            buf_a[0] = cmp_lay::heap_bin_header(words);
            buf_b[0] = cmp_lay::heap_bin_header(words);
            buf_a[1] = (len as u64) * 8;
            buf_b[1] = (len as u64) * 8;
            unsafe {
                let pa = buf_a.as_mut_ptr().add(2) as *mut u8;
                let pb = buf_b.as_mut_ptr().add(2) as *mut u8;
                for i in 0..len {
                    let byte = (i as u8).wrapping_mul(37).wrapping_add(11);
                    *pa.add(i) = byte;
                    *pb.add(i) = byte;
                }
            }
            let ba = Eterm::make_boxed(buf_a.as_ptr());
            let bb = Eterm::make_boxed(buf_b.as_ptr());
            assert_eq!(cmp_fast(ba, bb), 0, "equal heap_bin len={len} with dirty tail");

            // Flip first, middle, and last byte one at a time.
            for pos in [0, len / 2, len - 1] {
                unsafe {
                    let pb = buf_b.as_mut_ptr().add(2) as *mut u8;
                    *pb.add(pos) ^= 0x01;
                }
                assert_eq!(cmp_fast(ba, bb), 1, "diff heap_bin len={len} pos={pos}");
                unsafe {
                    let pb = buf_b.as_mut_ptr().add(2) as *mut u8;
                    *pb.add(pos) ^= 0x01;
                }
            }

            // Different bit_size (same or different arity) rejects immediately.
            buf_b[1] = ((len - 1) as u64) * 8;
            assert_eq!(cmp_fast(ba, bb), 1, "mismatched bit_size len={len}");
        }

        // 4. TUPLE_2_HEADER fast paths: elem0 mismatch, elem0==elem0 + elem1 equal/mismatch,
        //    and arity mismatch.
        let tuple2_same: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, Eterm::small(1).0];
        let tuple2_b: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::ERROR.0, Eterm::small(1).0];
        let tuple2_c: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, Eterm::small(2).0];
        let tuple2_nil: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, Eterm::NIL.0];
        let tuple3: [u64; 4] = [cmp_lay::TUPLE_3_HEADER, Eterm::OK.0, Eterm::small(1).0, Eterm::small(2).0];
        assert_eq!(cmp_fast(t_tup2, Eterm::make_boxed(tuple2_same.as_ptr())), 0);
        assert_eq!(cmp_fast(t_tup2, Eterm::make_boxed(tuple2_b.as_ptr())), 1);
        assert_eq!(cmp_fast(t_tup2, Eterm::make_boxed(tuple2_c.as_ptr())), 1);
        assert_eq!(cmp_fast(t_tup2, Eterm::make_boxed(tuple2_nil.as_ptr())), 1);
        assert_eq!(cmp_fast(t_tup2, Eterm::make_boxed(tuple3.as_ptr())), 1);

        // 5. Non-boxed word-only immediate mismatches (atom, small, nil vs each other or boxed).
        assert_eq!(cmp_fast(Eterm::small(1), Eterm::small(2)), 1);
        assert_eq!(cmp_fast(Eterm::OK, Eterm::ERROR), 1);
        assert_eq!(cmp_fast(Eterm::OK, Eterm::NIL), 1);
        assert_eq!(cmp_fast(Eterm::OK, t_tup2), 1);
        assert_eq!(cmp_fast(t_tup2, Eterm::OK), 1);
        assert_eq!(cmp_fast(Eterm::small(1), t_tup2), 1);
        assert_eq!(cmp_fast(t_tup2, Eterm::NIL), 1);

        // 6. exact == 0: identical terms and small-integer ordering on process stack.
        let cmp_order = |a: Eterm, b: Eterm| unsafe {
            beamrt_bif_cmp_thunk(core::ptr::null_mut(), a.0, b.0, 0) as i64
        };
        assert_eq!(cmp_order(Eterm::small(42), Eterm::small(42)), 0);
        assert_eq!(cmp_order(t_tup2, t_tup2), 0);
        assert_eq!(cmp_order(Eterm::small(-5), Eterm::small(3)), -1);
        assert_eq!(cmp_order(Eterm::small(3), Eterm::small(-5)), 1);
        assert_eq!(cmp_order(Eterm::small(100), Eterm::small(101)), -1);
        assert_eq!(cmp_order(Eterm::small(101), Eterm::small(100)), 1);

        // 7. Cross-representation byte-aligned binaries constructed via real `heap::make_*`
        //    constructors, cross-checked against `term::eq_exact` (null_mut ProcessCtx proves
        //    every case resolves on the process stack without OS-stack switch).
        let assert_fast_eq = |a: Eterm, b: Eterm, msg: &str| {
            let expected = if crate::term::eq_exact(a, b) { 0u64 } else { 1u64 };
            assert_eq!(cmp_fast(a, b), expected, "{msg}");
            assert_eq!(cmp_fast(b, a), expected, "{msg} (reversed)");
        };

        let mut p = crate::process::Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            alloc_stack(64 * 1024),
        );

        // 6b. exact == 0: byte-aligned HDR_HEAP_BIN ordering on process stack (null_mut ctx
        //     proves zero OS-stack switch across empty, <8B, 8B, >8B, prefix, and equal bins).
        let hb_empty = crate::heap::make_binary(&mut p, b"");
        let hb_a = crate::heap::make_binary(&mut p, b"a");
        let hb_ab = crate::heap::make_binary(&mut p, b"ab");
        let hb_ac = crate::heap::make_binary(&mut p, b"ac");
        let hb_ab2 = crate::heap::make_binary(&mut p, b"ab");
        let hb_hi = crate::heap::make_binary(&mut p, &[0xff, 0x00]);
        let hb_lo = crate::heap::make_binary(&mut p, &[0x7f, 0xff]);
        let hb_long1 = crate::heap::make_binary(&mut p, b"0123456789abcdef");
        let hb_long2 = crate::heap::make_binary(&mut p, b"0123456789abcdeg");
        let hb_long3 = crate::heap::make_binary(&mut p, b"0123456789abcdef0");
        let hb_long1_dup = crate::heap::make_binary(&mut p, b"0123456789abcdef");
        for &(x, y, exp) in &[
            (hb_empty, hb_a, -1i64),
            (hb_a, hb_empty, 1),
            (hb_a, hb_ab, -1),
            (hb_ab, hb_a, 1),
            (hb_ab, hb_ac, -1),
            (hb_ac, hb_ab, 1),
            (hb_ab, hb_ab2, 0),
            (hb_lo, hb_hi, -1),
            (hb_hi, hb_lo, 1),
            (hb_long1, hb_long2, -1),
            (hb_long2, hb_long1, 1),
            (hb_long1, hb_long3, -1),
            (hb_long3, hb_long1, 1),
            (hb_long1, hb_long1_dup, 0),
        ] {
            assert_eq!(cmp_order(x, y), exp);
            let want = match crate::term::cmp(x, y) {
                core::cmp::Ordering::Less => -1i64,
                core::cmp::Ordering::Equal => 0,
                core::cmp::Ordering::Greater => 1,
            };
            assert_eq!(exp, want);
        }
        // Dirty tail padding in word-padded HDR_HEAP_BIN must not affect exact == 0 ordering.
        for len in [1usize, 3, 7, 9, 15] {
            let words = len.div_ceil(8);
            let mut buf_a = vec![0u64; 2 + words];
            let mut buf_b = vec![u64::MAX; 2 + words];
            buf_a[0] = cmp_lay::heap_bin_header(words);
            buf_b[0] = cmp_lay::heap_bin_header(words);
            buf_a[1] = (len as u64) * 8;
            buf_b[1] = (len as u64) * 8;
            unsafe {
                let pa = buf_a.as_mut_ptr().add(2) as *mut u8;
                let pb = buf_b.as_mut_ptr().add(2) as *mut u8;
                for i in 0..len {
                    let b = b'a' + (i as u8);
                    *pa.add(i) = b;
                    *pb.add(i) = b;
                }
            }
            let ba = Eterm::make_boxed(buf_a.as_ptr());
            let bb = Eterm::make_boxed(buf_b.as_ptr());
            assert_eq!(cmp_order(ba, bb), 0, "dirty tail len={len} must compare equal");
            assert_eq!(cmp_order(bb, ba), 0, "dirty tail len={len} reversed");
        }

        // 6c. exact == 0: 1-level byte-aligned HDR_SUB_BIN (orig = REFC_BIN or HEAP_BIN)
        //     mixed with HDR_HEAP_BIN and HDR_SUB_BIN on process stack (null_mut ctx proves
        //     zero OS-stack switch and page-safe 8/4/2/1 tail).
        let refc_src = crate::binary::RcBinary::from_vec(
            b"__0123456789abcdef0_0123456789abcdeg_\xff\x00_\x7f\xff_ab_ac_a_".to_vec(),
        );
        let t_refc_src = crate::heap::make_refc_binary(&mut p, refc_src, 56);
        let t_heap_src = crate::heap::make_binary(&mut p, b"__0123456789abcdef0_ab_ac_");
        let sub_empty = crate::heap::make_sub_binary(&mut p, t_refc_src, 16, 0);
        let sub_a = crate::heap::make_sub_binary(&mut p, t_refc_src, 52 * 8, 8);
        let sub_ab_r = crate::heap::make_sub_binary(&mut p, t_refc_src, 46 * 8, 16);
        let sub_ac_r = crate::heap::make_sub_binary(&mut p, t_refc_src, 49 * 8, 16);
        let sub_ab_h = crate::heap::make_sub_binary(&mut p, t_heap_src, 20 * 8, 16);
        let sub_hi = crate::heap::make_sub_binary(&mut p, t_refc_src, 37 * 8, 16);
        let sub_lo = crate::heap::make_sub_binary(&mut p, t_refc_src, 40 * 8, 16);
        let sub_l1 = crate::heap::make_sub_binary(&mut p, t_refc_src, 2 * 8, 16 * 8);
        let sub_l2 = crate::heap::make_sub_binary(&mut p, t_refc_src, 20 * 8, 16 * 8);
        let sub_l3 = crate::heap::make_sub_binary(&mut p, t_refc_src, 2 * 8, 17 * 8);
        let sub_l1_h = crate::heap::make_sub_binary(&mut p, t_heap_src, 2 * 8, 16 * 8);
        let sub_3a = crate::heap::make_sub_binary(&mut p, t_refc_src, 2 * 8, 3 * 8);
        let sub_5a = crate::heap::make_sub_binary(&mut p, t_refc_src, 2 * 8, 5 * 8);
        let sub_7a = crate::heap::make_sub_binary(&mut p, t_refc_src, 2 * 8, 7 * 8);
        // Sub-binaries with MATCH_CTX_FLAG (bit 62) set in the offset word (orig = REFC and HEAP):
        // the process-stack exact==0 fast path must mask MATCH_CTX_FLAG before shifting bit_off >> 3.
        let sub_mc_r = crate::heap::make_sub_binary(
            &mut p,
            t_refc_src,
            (46 * 8) | beamc_core::abi_names::term_layout::MATCH_CTX_FLAG,
            16,
        );
        let sub_mc_h = crate::heap::make_sub_binary(
            &mut p,
            t_heap_src,
            (20 * 8) | beamc_core::abi_names::term_layout::MATCH_CTX_FLAG,
            16,
        );
        let sub_items = [
            sub_empty, sub_a, sub_ab_r, sub_ac_r, sub_ab_h, sub_hi, sub_lo, sub_l1, sub_l2, sub_l3,
            sub_l1_h, sub_3a, sub_5a, sub_7a, sub_mc_r, sub_mc_h, hb_empty, hb_a, hb_ab, hb_ac,
            hb_long1, hb_long2, hb_long3,
        ];
        for &x in &sub_items {
            for &y in &sub_items {
                let want = match crate::term::cmp(x, y) {
                    core::cmp::Ordering::Less => -1i64,
                    core::cmp::Ordering::Equal => 0,
                    core::cmp::Ordering::Greater => 1,
                };
                assert_eq!(cmp_order(x, y), want, "sub_bin exact==0 mismatch");
            }
        }
        let backing: Vec<u8> = (0..180u8).map(|i| i.wrapping_mul(53).wrapping_add(7)).collect();
        let rc_a = crate::binary::RcBinary::from_vec(backing[..160].to_vec());
        let rc_b = crate::binary::RcBinary::from_vec(backing[..160].to_vec());
        let t_refc_a = crate::heap::make_refc_binary(&mut p, rc_a, 160);
        let t_refc_b = crate::heap::make_refc_binary(&mut p, rc_b, 160);
        // Unequal-length >64B REFC_BIN and REFC_BIN vs non-bitstring still reject on process stack.
        let rc_100 = crate::binary::RcBinary::from_vec(backing[..100].to_vec());
        let t_refc_100 = crate::heap::make_refc_binary(&mut p, rc_100, 100);
        assert_fast_eq(t_refc_100, t_refc_a, "100B vs 160B refc bins");
        assert_fast_eq(t_refc_a, t_tup2, "refc bin vs tuple2");

        // Regression for REFC_BIN byte_len vs bit_len truncation on process stack (<= 64B):
        // 59B (non-multiple-of-8) and 64B REFC_BINs, flipping bytes well past len/8.
        let rc_59a = crate::binary::RcBinary::from_vec(backing[..59].to_vec());
        let rc_59b = crate::binary::RcBinary::from_vec(backing[..59].to_vec());
        let t_refc_59a = crate::heap::make_refc_binary(&mut p, rc_59a, 59);
        let t_refc_59b = crate::heap::make_refc_binary(&mut p, rc_59b, 59);
        assert_fast_eq(t_refc_59a, t_refc_59b, "equal 59B refc bins");
        for pos in [0usize, 7, 8, 19, 20, 58] {
            unsafe { *(*rc_59b).data.add(pos) ^= 0x01; }
            assert_fast_eq(t_refc_59a, t_refc_59b, "59B refc flip");
            unsafe { *(*rc_59b).data.add(pos) ^= 0x01; }
        }

        // REFC_BIN (64B) vs HEAP_BIN (64B), REFC_BIN (64B) vs SUB_BIN (64B), and empty 0B.
        let rc_64a = crate::binary::RcBinary::from_vec(backing[..64].to_vec());
        let rc_64b = crate::binary::RcBinary::from_vec(backing[..64].to_vec());
        let t_refc_64a = crate::heap::make_refc_binary(&mut p, rc_64a, 64);
        let t_refc_64b = crate::heap::make_refc_binary(&mut p, rc_64b, 64);
        let t_heap_64 = crate::heap::make_binary(&mut p, &backing[..64]);
        let t_sub_64 = crate::heap::make_sub_binary(&mut p, t_refc_a, 0, 64 * 8);
        assert_fast_eq(t_refc_64a, t_refc_64b, "equal 64B refc vs refc");
        assert_fast_eq(t_refc_64a, t_heap_64, "equal 64B refc vs heap");
        assert_fast_eq(t_refc_64a, t_sub_64, "equal 64B refc vs sub");
        for pos in [0usize, 7, 8, 19, 20, 31, 63] {
            unsafe { *(*rc_64a).data.add(pos) ^= 0x80; }
            assert_fast_eq(t_refc_64a, t_refc_64b, "diff 64B refc vs refc");
            assert_fast_eq(t_refc_64a, t_heap_64, "diff 64B refc vs heap");
            assert_fast_eq(t_refc_64a, t_sub_64, "diff 64B refc vs sub");
            unsafe { *(*rc_64a).data.add(pos) ^= 0x80; }
        }
        let rc_0 = crate::binary::RcBinary::from_vec(Vec::new());
        let t_refc_0 = crate::heap::make_refc_binary(&mut p, rc_0, 0);
        let t_heap_0 = crate::heap::make_binary(&mut p, &[]);
        assert_fast_eq(t_refc_0, t_heap_0, "empty refc vs heap");

        // SUB_BIN whose orig is a HDR_HEAP_BIN (exercises orig == HDR_HEAP_BIN path).
        let t_orig_heap = crate::heap::make_binary(&mut p, &backing[..48]);
        let t_sub_from_heap_a = crate::heap::make_sub_binary(&mut p, t_orig_heap, 5 * 8, 24 * 8);
        let t_sub_from_heap_b = crate::heap::make_sub_binary(&mut p, t_orig_heap, 5 * 8, 24 * 8);
        let t_heap_24 = crate::heap::make_binary(&mut p, &backing[5..29]);
        let t_heap_24_diff = {
            let mut v = backing[5..29].to_vec();
            v[23] ^= 0x01;
            crate::heap::make_binary(&mut p, &v)
        };
        assert_fast_eq(t_sub_from_heap_a, t_sub_from_heap_b, "sub(heap) vs sub(heap)");
        assert_fast_eq(t_sub_from_heap_a, t_heap_24, "sub(heap) vs heap");
        assert_fast_eq(t_sub_from_heap_a, t_heap_24_diff, "sub(heap) vs diff heap");

        // SUB_BIN (with MATCH_CTX_FLAG) vs SUB_BIN & HEAP_BIN across lengths 0..=64.
        let match_ctx_flag = beamc_core::abi_names::term_layout::MATCH_CTX_FLAG;
        for len in [0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 24, 31, 32, 63, 64] {
            let off = 5usize;
            let t_sub_a = crate::heap::make_sub_binary(&mut p, t_refc_a, (off * 8) as u64, (len * 8) as u64);
            let t_sub_b = crate::heap::make_sub_binary(
                &mut p,
                t_refc_b,
                ((off * 8) as u64) | match_ctx_flag,
                (len * 8) as u64,
            );
            assert_fast_eq(t_sub_a, t_sub_b, "sub(refc) vs sub(refc)+match_ctx");
            assert_fast_eq(t_sub_a, t_tup2, "sub(refc) vs tuple2");

            if len <= 64 {
                let t_heap = crate::heap::make_binary(&mut p, &backing[off..off + len]);
                assert_fast_eq(t_sub_a, t_heap, "sub(refc) vs heap");
                if len > 0 {
                    for pos in [0, len / 2, len - 1] {
                        unsafe { *(*rc_b).data.add(off + pos) ^= 0x80; }
                        assert_fast_eq(t_sub_b, t_heap, "diff sub(refc) vs heap");
                        unsafe { *(*rc_b).data.add(off + pos) ^= 0x80; }
                    }
                }
            }

            if len > 0 {
                for pos in [0, len / 2, len - 1] {
                    unsafe { *(*rc_b).data.add(off + pos) ^= 0x01; }
                    assert_fast_eq(t_sub_a, t_sub_b, "diff sub(refc) vs sub(refc)");
                    unsafe { *(*rc_b).data.add(off + pos) ^= 0x01; }
                }
            }
        }
    }

    #[test]
    fn bif_cmp_thunk_slow_fallbacks_match_term_cmp_and_eq_exact() {
        use crate::term::Eterm;
        extern "C" {
            fn beamrt_bif_cmp_thunk(ctx: *mut ProcessCtx, a: u64, b: u64, exact: u64) -> u64;
        }
        let mut os_stack = vec![0u128; 4096];
        let os_top = unsafe { os_stack.as_mut_ptr().add(os_stack.len()) as *mut u8 };
        let mut p = crate::process::Process::new(
            2,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            alloc_stack(64 * 1024),
        );
        let data: Vec<u8> = (0..128u8).collect();
        let refc_a = crate::heap::make_binary(&mut p, &data);
        let refc_b = crate::heap::make_binary(&mut p, &data);
        // 1. Nested 2-level SUB_BIN -> SUB_BIN -> REFC_BIN (exercises label `22:` rcx/x3 restore!).
        let sub1 = crate::heap::make_sub_binary(&mut p, refc_a, 8 * 8, 32 * 8);
        let sub2 = crate::heap::make_sub_binary(&mut p, sub1, 4 * 8, 16 * 8);
        let heap_eq = crate::heap::make_binary(&mut p, &data[12..28]);
        let heap_ne = crate::heap::make_binary(&mut p, &data[13..29]);
        // 2. Non-byte-aligned SUB_BIN offset and non-byte-aligned bit_size fallback.
        let unaligned_off = crate::heap::make_sub_binary(&mut p, refc_a, 3, 16 * 8);
        let unaligned_len = crate::heap::make_sub_binary(&mut p, refc_b, 8, 13);
        let unaligned_len2 = crate::heap::make_sub_binary(&mut p, refc_a, 8, 13);
        // 3. >64B equal-length REFC_BIN / SUB_BIN fall back to SIMD memcmp via cmp_on_os.
        let data160: Vec<u8> = (0..180u8).map(|i| i.wrapping_mul(53).wrapping_add(7)).collect();
        let rc160_a = crate::binary::RcBinary::from_vec(data160[..160].to_vec());
        let rc160_b = crate::binary::RcBinary::from_vec(data160[..160].to_vec());
        let refc160_a = crate::heap::make_refc_binary(&mut p, rc160_a, 160);
        let refc160_b = crate::heap::make_refc_binary(&mut p, rc160_b, 160);
        let refc180 = crate::heap::make_binary(&mut p, &data160);
        let sub160 = crate::heap::make_sub_binary(&mut p, refc180, 0, 160 * 8);
        // 4. exact == 0 non-small fallbacks (atoms, small vs float, binaries).
        let f_one = crate::heap::make_float(&mut p, 1.0);

        p.ctx.sched_os_sp = os_top;
        let ctx = &mut p.ctx as *mut ProcessCtx;
        let heap_top = p.ctx.heap_top;
        let reds_left = p.ctx.reds_left;

        let call_thunk = |a: Eterm, b: Eterm, exact: u64| -> u64 {
            #[cfg(target_arch = "x86_64")]
            unsafe {
                let mut ret: u64;
                core::arch::asm!(
                    "call {thunk}",
                    thunk = sym beamrt_bif_cmp_thunk,
                    in("r13") heap_top,
                    in("r14") reds_left,
                    in("r15") ctx,
                    in("rdi") ctx,
                    in("rsi") a.0,
                    in("rdx") b.0,
                    in("rcx") exact,
                    lateout("rax") ret,
                    out("r10") _,
                    out("r11") _,
                    clobber_abi("C"),
                );
                ret
            }
            #[cfg(target_arch = "aarch64")]
            unsafe {
                let mut ret: u64;
                core::arch::asm!(
                    "bl {thunk}",
                    thunk = sym beamrt_bif_cmp_thunk,
                    in("x26") heap_top,
                    in("x27") reds_left,
                    in("x28") ctx,
                    in("x0") ctx,
                    in("x1") a.0,
                    in("x2") b.0,
                    in("x3") exact,
                    lateout("x0") ret,
                    clobber_abi("C"),
                );
                ret
            }
        };

        for (a, b) in [
            (heap_eq, sub2),
            (sub2, heap_eq),
            (heap_ne, sub2),
            (sub2, heap_ne),
        ] {
            let exp = if crate::term::eq_exact(a, b) { 0 } else { 1 };
            assert_eq!(call_thunk(a, b, 1), exp, "nested 2-level sub_bin exact");
        }

        for (a, b) in [
            (unaligned_off, heap_eq),
            (heap_eq, unaligned_off),
            (unaligned_len, unaligned_len2),
            (unaligned_len, refc_a),
            (refc_a, unaligned_len),
        ] {
            let exp = if crate::term::eq_exact(a, b) { 0 } else { 1 };
            assert_eq!(call_thunk(a, b, 1), exp, "unaligned bitstring fallback");
        }

        assert_eq!(call_thunk(refc160_a, refc160_b, 1), 0, "equal 160B refc via SIMD fallback");
        assert_eq!(call_thunk(refc160_a, sub160, 1), 0, "equal 160B refc vs sub via SIMD fallback");

        // exact == 0 slow-path fallbacks: 2-level sub-bin, non-byte-aligned offset/len, and direct
        // HDR_REFC_BIN must restore exact=0 at label 1299: and match term::cmp ordering.
        for (a, b) in [
            (sub2, heap_eq),
            (heap_eq, sub2),
            (sub2, heap_ne),
            (heap_ne, sub2),
            (unaligned_off, heap_eq),
            (heap_eq, unaligned_off),
            (unaligned_len, heap_eq),
            (heap_eq, unaligned_len),
            (refc_a, heap_eq),
            (heap_eq, refc_a),
            (sub1, refc_a),
            (refc_a, sub1),
        ] {
            let exp = match crate::term::cmp(a, b) {
                core::cmp::Ordering::Less => (-1i64) as u64,
                core::cmp::Ordering::Equal => 0u64,
                core::cmp::Ordering::Greater => 1u64,
            };
            assert_eq!(call_thunk(a, b, 0), exp, "exact==0 slow-path fallback ordering");
        }
        assert_eq!(call_thunk(sub160, refc160_a, 1), 0, "equal 160B sub vs refc via SIMD fallback");
        for pos in [0usize, 19, 20, 80, 159] {
            unsafe { *(*rc160_b).data.add(pos) ^= 0x01; }
            assert_eq!(call_thunk(refc160_a, refc160_b, 1), 1, "160B refc flip at {pos}");
            assert_eq!(call_thunk(refc160_b, sub160, 1), 1, "160B refc vs sub flip at {pos}");
            unsafe { *(*rc160_b).data.add(pos) ^= 0x01; }
        }

        for (a, b) in [
            (Eterm::OK, Eterm::ERROR),
            (Eterm::ERROR, Eterm::OK),
            (Eterm::small(1), f_one),
            (f_one, Eterm::small(1)),
            (heap_eq, heap_ne),
            (refc_a, refc_b),
        ] {
            let exp = crate::term::cmp(a, b) as i64 as u64;
            assert_eq!(call_thunk(a, b, 0), exp, "exact==0 non-small fallback");
        }
    }

    #[test]
    fn bif_cmp_thunk_preserves_gp_and_fp_sentinels_across_fast_and_slow_paths() {
        use crate::term::{cmp_fast_layout as cmp_lay, Eterm};
        extern "C" {
            fn beamrt_bif_cmp_thunk(ctx: *mut ProcessCtx, a: u64, b: u64, exact: u64) -> u64;
        }

        // Dedicated OS stack + minimal ProcessCtx for slow-path OS-stack switching.
        let mut os_stack = vec![0u128; 4096]; // 64 KiB, 16-byte aligned
        let os_top = unsafe { os_stack.as_mut_ptr().add(os_stack.len()) as *mut u8 };
        let mut ctx: ProcessCtx = unsafe { core::mem::zeroed() };
        ctx.sched_os_sp = os_top;
        ctx.heap_top = 0x0000_cafe_babe_0000usize as *mut u64;
        ctx.reds_left = 1234;

        // Construct terms covering both process-stack fast paths and OS-stack slow paths.
        let ref_a: [u64; 3] = [cmp_lay::REF_2_HEADER, 0xaaaa_bbbb_cccc_dddd, 0];
        let ref_b: [u64; 3] = [cmp_lay::REF_2_HEADER, 0xaaaa_bbbb_cccc_ddde, 0];
        let t_ref_a = Eterm::make_boxed(ref_a.as_ptr());
        let t_ref_b = Eterm::make_boxed(ref_b.as_ptr());

        let mut bin_a: [u64; 5] = [cmp_lay::heap_bin_header(3), 17 * 8, 0x0102_0304_0506_0708, 0x1112_1314_1516_1718, 0x0000_0000_0000_0099];
        let mut bin_b: [u64; 5] = [cmp_lay::heap_bin_header(3), 17 * 8, 0x0102_0304_0506_0708, 0x1112_1314_1516_1718, 0xffff_ffff_ffff_ff99];
        let t_bin_a = Eterm::make_boxed(bin_a.as_ptr());
        let t_bin_b = Eterm::make_boxed(bin_b.as_ptr());

        let tup2_a: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, Eterm::small(1).0];
        let tup2_a2: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, Eterm::small(1).0];
        let tup2_b: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::ERROR.0, Eterm::small(1).0];
        let tup2_c: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, Eterm::small(2).0];
        let tup2_ref_a: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, t_ref_a.0];
        let tup2_ref_b: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::OK.0, t_ref_b.0];
        let t_tup2_a = Eterm::make_boxed(tup2_a.as_ptr());
        let t_tup2_a2 = Eterm::make_boxed(tup2_a2.as_ptr());
        let t_tup2_b = Eterm::make_boxed(tup2_b.as_ptr());
        let t_tup2_c = Eterm::make_boxed(tup2_c.as_ptr());
        let t_tup2_ref_a = Eterm::make_boxed(tup2_ref_a.as_ptr());
        let t_tup2_ref_b = Eterm::make_boxed(tup2_ref_b.as_ptr());

        let mut frag = crate::heap::HeapFrag::new();
        let t_flt_1 = crate::heap::make_float(&mut frag, 1.0);
        let t_big_a = crate::heap::make_bignum(&mut frag, false, &[0xffff_ffff_ffff_ffff, 1]);
        let t_big_b = crate::heap::make_bignum(&mut frag, false, &[0xffff_ffff_ffff_ffff, 2]);
        let t_pid_a = Eterm::from_pid(7);
        let t_pid_b = Eterm::from_pid(8);
        let t_port_a = Eterm::from_port(7);

        // (a, b, exact, expected_result)
        let cases: &[(Eterm, Eterm, u64, u64)] = &[
            // Fast paths (process stack)
            (t_ref_a, t_ref_a, 1, 0),
            (t_ref_a, t_ref_b, 1, 1),
            (t_bin_a, t_bin_b, 1, 0),
            (t_tup2_a, t_tup2_a2, 1, 0),                     // 2-tuple equal on process stack
            (t_tup2_a, t_tup2_b, 1, 1),                      // 2-tuple elem0 mismatch
            (t_tup2_a, t_tup2_c, 1, 1),                      // 2-tuple elem1 small mismatch
            (t_flt_1, Eterm::small(1), 1, 1),                // 1.0 =/= 1 (word-only small fast path)
            (Eterm::OK, Eterm::ERROR, 1, 1),                 // atom =/= atom
            // Slow paths (OS stack -> cmp_impl)
            (t_tup2_ref_a, t_tup2_ref_b, 1, 1),              // 2-tuple elem1 boxed -> slow exact
            (t_pid_a, t_pid_b, 1, 1),                        // local pid -> slow exact
            (t_pid_a, t_port_a, 1, 1),                       // local pid vs port -> slow exact
            (t_tup2_a, t_tup2_c, 0, (-1i64) as u64),         // total order <
            (t_flt_1, Eterm::small(1), 0, 0),                // 1.0 == 1
            (t_big_a, t_big_b, 0, (-1i64) as u64),           // bignum <
            (t_big_a, t_big_b, 1, 1),                        // bignum =/=
            (t_bin_a, t_tup2_a, 0, 1),                       // binary > tuple
        ];

        // Keep bin_a/bin_b mutable-free warning away.
        let _ = (&mut bin_a, &mut bin_b);

        #[repr(C)]
        struct CallArgs {
            ctx: u64,
            a: u64,
            b: u64,
            exact: u64,
            exp: u64,
            obs: u64,
        }

        #[cfg(target_arch = "x86_64")]
        {
            #[repr(C, align(16))]
            struct Sentinels {
                gp: [u64; 2],      // r8, r9
                xmm: [u128; 14],   // xmm0..xmm13
            }
            let expected = Sentinels {
                gp: [0x1122_3344_5566_7788, 0x99aa_bbcc_ddee_ff00],
                xmm: core::array::from_fn(|i| {
                    let lo = 0xdead_beef_0000_0000u64 | (i as u64);
                    let hi = 0xcafe_babe_0000_0000u64 | ((i as u64) << 8);
                    u128::from(lo) | (u128::from(hi) << 64)
                }),
            };
            for &(a, b, exact, want) in cases {
                let mut observed = Sentinels { gp: [0; 2], xmm: [0; 14] };
                let args = CallArgs {
                    ctx: &mut ctx as *mut ProcessCtx as u64,
                    a: a.0,
                    b: b.0,
                    exact,
                    exp: &expected as *const Sentinels as u64,
                    obs: &mut observed as *mut Sentinels as u64,
                };
                let ret: u64;
                unsafe {
                    core::arch::asm!(
                        "push r13",
                        "push r14",
                        "push r15",
                        "push {args}",
                        "mov r10, [rsp]",
                        "mov r15, [r10 + 0]",
                        "mov r13, [r15 + {heap}]",
                        "mov r14, [r15 + {reds}]",
                        "mov r11, [r10 + 32]",
                        "mov r8,  [r11 + 0]",
                        "mov r9,  [r11 + 8]",
                        "movaps xmm0,  [r11 + 16]",
                        "movaps xmm1,  [r11 + 32]",
                        "movaps xmm2,  [r11 + 48]",
                        "movaps xmm3,  [r11 + 64]",
                        "movaps xmm4,  [r11 + 80]",
                        "movaps xmm5,  [r11 + 96]",
                        "movaps xmm6,  [r11 + 112]",
                        "movaps xmm7,  [r11 + 128]",
                        "movaps xmm8,  [r11 + 144]",
                        "movaps xmm9,  [r11 + 160]",
                        "movaps xmm10, [r11 + 176]",
                        "movaps xmm11, [r11 + 192]",
                        "movaps xmm12, [r11 + 208]",
                        "movaps xmm13, [r11 + 224]",
                        "mov rdi, r15",
                        "mov rsi, [r10 + 8]",
                        "mov rdx, [r10 + 16]",
                        "mov rcx, [r10 + 24]",
                        "call {thunk}",
                        "pop r10",
                        "mov r11, [r10 + 40]",
                        "mov [r11 + 0], r8",
                        "mov [r11 + 8], r9",
                        "movaps [r11 + 16],  xmm0",
                        "movaps [r11 + 32],  xmm1",
                        "movaps [r11 + 48],  xmm2",
                        "movaps [r11 + 64],  xmm3",
                        "movaps [r11 + 80],  xmm4",
                        "movaps [r11 + 96],  xmm5",
                        "movaps [r11 + 112], xmm6",
                        "movaps [r11 + 128], xmm7",
                        "movaps [r11 + 144], xmm8",
                        "movaps [r11 + 160], xmm9",
                        "movaps [r11 + 176], xmm10",
                        "movaps [r11 + 192], xmm11",
                        "movaps [r11 + 208], xmm12",
                        "movaps [r11 + 224], xmm13",
                        "pop r15",
                        "pop r14",
                        "pop r13",
                        args = in(reg) (&args as *const CallArgs),
                        heap = const abi::CTX_OFF_HEAP_TOP,
                        reds = const abi::CTX_OFF_REDS_LEFT,
                        thunk = sym beamrt_bif_cmp_thunk,
                        lateout("rax") ret,
                        out("rdi") _,
                        out("rsi") _,
                        out("rdx") _,
                        out("rcx") _,
                        out("r8") _,
                        out("r9") _,
                        out("r10") _,
                        out("r11") _,
                        out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _,
                        out("xmm4") _, out("xmm5") _, out("xmm6") _, out("xmm7") _,
                        out("xmm8") _, out("xmm9") _, out("xmm10") _, out("xmm11") _,
                        out("xmm12") _, out("xmm13") _,
                    );
                }
                assert_eq!(ret, want, "wrong cmp result for exact={exact}");
                assert_eq!(observed.gp, expected.gp, "GP sentinels (r8, r9) clobbered");
                assert_eq!(observed.xmm, expected.xmm, "FP sentinels (xmm0..xmm13) clobbered");
            }
        }

        #[cfg(target_arch = "aarch64")]
        {
            #[repr(C, align(16))]
            struct Sentinels {
                gp: [u64; 11], // x4..x14
                fp: [u64; 22], // d0..d7, d16..d29
            }
            let expected = Sentinels {
                gp: core::array::from_fn(|i| 0x1020_3040_5060_7000u64 | (i as u64)),
                fp: core::array::from_fn(|i| 0x4009_21fb_5444_2d00u64 | (i as u64)),
            };
            for &(a, b, exact, want) in cases {
                let mut observed = Sentinels { gp: [0; 11], fp: [0; 22] };
                let args = CallArgs {
                    ctx: &mut ctx as *mut ProcessCtx as u64,
                    a: a.0,
                    b: b.0,
                    exact,
                    exp: &expected as *const Sentinels as u64,
                    obs: &mut observed as *mut Sentinels as u64,
                };
                let ret: u64;
                unsafe {
                    core::arch::asm!(
                        "stp x26, x27, [sp, #-32]!",
                        "stp x28, {args}, [sp, #16]",
                        "ldr x15, [sp, #24]",
                        "ldr x28, [x15, #0]",
                        "ldr x26, [x28, #{heap}]",
                        "ldr x27, [x28, #{reds}]",
                        "ldr x16, [x15, #32]",
                        "ldp x4,  x5,  [x16, #0]",
                        "ldp x6,  x7,  [x16, #16]",
                        "ldp x8,  x9,  [x16, #32]",
                        "ldp x10, x11, [x16, #48]",
                        "ldp x12, x13, [x16, #64]",
                        "ldr x14,      [x16, #80]",
                        "ldp d0,  d1,  [x16, #88]",
                        "ldp d2,  d3,  [x16, #104]",
                        "ldp d4,  d5,  [x16, #120]",
                        "ldp d6,  d7,  [x16, #136]",
                        "ldp d16, d17, [x16, #152]",
                        "ldp d18, d19, [x16, #168]",
                        "ldp d20, d21, [x16, #184]",
                        "ldp d22, d23, [x16, #200]",
                        "ldp d24, d25, [x16, #216]",
                        "ldp d26, d27, [x16, #232]",
                        "ldp d28, d29, [x16, #248]",
                        "mov x0, x28",
                        "ldr x1, [x15, #8]",
                        "ldr x2, [x15, #16]",
                        "ldr x3, [x15, #24]",
                        "bl {thunk}",
                        "ldr x15, [sp, #24]",
                        "ldr x16, [x15, #40]",
                        "stp x4,  x5,  [x16, #0]",
                        "stp x6,  x7,  [x16, #16]",
                        "stp x8,  x9,  [x16, #32]",
                        "stp x10, x11, [x16, #48]",
                        "stp x12, x13, [x16, #64]",
                        "str x14,      [x16, #80]",
                        "stp d0,  d1,  [x16, #88]",
                        "stp d2,  d3,  [x16, #104]",
                        "stp d4,  d5,  [x16, #120]",
                        "stp d6,  d7,  [x16, #136]",
                        "stp d16, d17, [x16, #152]",
                        "stp d18, d19, [x16, #168]",
                        "stp d20, d21, [x16, #184]",
                        "stp d22, d23, [x16, #200]",
                        "stp d24, d25, [x16, #216]",
                        "stp d26, d27, [x16, #232]",
                        "stp d28, d29, [x16, #248]",
                        "ldr x28, [sp, #16]",
                        "ldp x26, x27, [sp], #32",
                        args = in(reg) (&args as *const CallArgs),
                        heap = const abi::CTX_OFF_HEAP_TOP,
                        reds = const abi::CTX_OFF_REDS_LEFT,
                        thunk = sym beamrt_bif_cmp_thunk,
                        lateout("x0") ret,
                        out("x1") _, out("x2") _, out("x3") _,
                        out("x4") _, out("x5") _, out("x6") _, out("x7") _,
                        out("x8") _, out("x9") _, out("x10") _, out("x11") _,
                        out("x12") _, out("x13") _, out("x14") _,
                        out("x15") _, out("x16") _, out("x17") _, out("x30") _,
                        clobber_abi("C"),
                        out("d0") _, out("d1") _, out("d2") _, out("d3") _,
                        out("d4") _, out("d5") _, out("d6") _, out("d7") _,
                        out("d16") _, out("d17") _, out("d18") _, out("d19") _,
                        out("d20") _, out("d21") _, out("d22") _, out("d23") _,
                        out("d24") _, out("d25") _, out("d26") _, out("d27") _,
                        out("d28") _, out("d29") _,
                    );
                }
                assert_eq!(ret, want, "wrong cmp result for exact={exact}");
                assert_eq!(observed.gp, expected.gp, "GP sentinels (x4..x14) clobbered");
                assert_eq!(observed.fp, expected.fp, "FP sentinels (d0..d7, d16..d29) clobbered");
            }
        }
    }

    #[test]
    fn flatmap_thunks_preserve_registers_and_semantics() {
        use crate::term::Eterm;
        use beamc_core::abi_names::native_thunk::{FLATMAP_GET_MISS, FLATMAP_SLOW};

        let mut frag = crate::heap::HeapFrag::new();
        let k1 = Eterm::small(1);
        let k2 = Eterm::small(2);
        let k_miss = Eterm::small(99);
        let v1 = Eterm::small(10);
        let v2 = Eterm::small(20);
        let v_new = Eterm::small(777);
        let map_term = crate::map::from_pairs(&mut frag, &[(k1, v1), (k2, v2)]).0;
        let empty_map = crate::map::from_pairs(&mut frag, &[]).0;
        let (k1, k2, k_miss, v1, v2, v_new) = (k1.0, k2.0, k_miss.0, v1.0, v2.0, v_new.0);
        let mut young = [0u64; 128];
        let mut ctx: ProcessCtx = unsafe { core::mem::zeroed() };
        ctx.heap_top = young.as_mut_ptr();
        ctx.heap_limit = unsafe { young.as_mut_ptr().add(young.len()) };

        #[repr(C)]
        struct PutArgs {
            ctx: u64,
            map: u64,
            key: u64,
            val: u64,
            out_regs: u64,
            out_heap: u64,
        }

        let run_put = |ctx: &mut ProcessCtx, map: u64, key: u64, val: u64| -> (u64, *mut u64) {
            let mut saved = [0u64; 5]; // rsi, rdx, rcx, r8, r9 (x86) or x1, x2, x3, x4, x5 (a64)
            let mut out_heap = 0u64;
            let args = PutArgs {
                ctx: ctx as *mut ProcessCtx as u64,
                map,
                key,
                val,
                out_regs: saved.as_mut_ptr() as u64,
                out_heap: &mut out_heap as *mut u64 as u64,
            };
            let ret: u64;
            #[cfg(target_arch = "x86_64")]
            unsafe {
                core::arch::asm!(
                    "push r13",
                    "push r14",
                    "push r15",
                    "mov r15, [rax + 0]",
                    "mov r13, [r15 + {heap}]",
                    "mov r14, 0x1122334455667788",
                    "mov rsi, [rax + 8]",
                    "mov rdx, [rax + 16]",
                    "mov rcx, [rax + 24]",
                    "mov r8,  0x0102030405060708",
                    "mov r9,  0x1112131415161718",
                    "push rax",
                    "call {thunk}",
                    "pop r11",
                    "mov r10, [r11 + 32]",
                    "mov [r10 + 0], rsi",
                    "mov [r10 + 8], rdx",
                    "mov [r10 + 16], rcx",
                    "mov [r10 + 24], r8",
                    "mov [r10 + 32], r9",
                    "mov r10, [r11 + 40]",
                    "mov [r10], r13",
                    "pop r15",
                    "pop r14",
                    "pop r13",
                    in("rax") (&args as *const PutArgs),
                    heap = const abi::CTX_OFF_HEAP_TOP,
                    thunk = sym beamrt_flatmap_put1_thunk,
                    lateout("rax") ret,
                    out("rdi") _, out("rsi") _, out("rdx") _, out("rcx") _,
                    out("r8") _, out("r9") _, out("r10") _, out("r11") _,
                );
            }
            #[cfg(target_arch = "aarch64")]
            unsafe {
                core::arch::asm!(
                    "stp x26, x27, [sp, #-32]!",
                    "stp x28, x19, [sp, #16]",
                    "mov x19, x0",
                    "ldr x28, [x19, #0]",
                    "ldr x26, [x28, #{heap}]",
                    "ldr x1, [x19, #8]",
                    "ldr x2, [x19, #16]",
                    "ldr x3, [x19, #24]",
                    "mov x4, #0x1234",
                    "mov x5, #0x5678",
                    "bl {thunk}",
                    "ldr x15, [x19, #32]",
                    "str x1, [x15, #0]",
                    "str x2, [x15, #8]",
                    "str x3, [x15, #16]",
                    "str x4, [x15, #24]",
                    "str x5, [x15, #32]",
                    "ldr x15, [x19, #40]",
                    "str x26, [x15]",
                    "ldp x28, x19, [sp, #16]",
                    "ldp x26, x27, [sp], #32",
                    in("x0") (&args as *const PutArgs),
                    heap = const abi::CTX_OFF_HEAP_TOP,
                    thunk = sym beamrt_flatmap_put1_thunk,
                    lateout("x0") ret,
                    out("x1") _, out("x2") _, out("x3") _, out("x4") _, out("x5") _,
                    out("x15") _, out("x16") _, out("x17") _, out("x30") _,
                    clobber_abi("C"),
                );
            }
            assert_eq!(saved[0], map, "map arg register clobbered");
            assert_eq!(saved[1], key, "key arg register clobbered");
            assert_eq!(saved[2], val, "val arg register clobbered");
            #[cfg(target_arch = "x86_64")]
            {
                assert_eq!(saved[3], 0x0102030405060708, "r8 clobbered");
                assert_eq!(saved[4], 0x1112131415161718, "r9 clobbered");
            }
            #[cfg(target_arch = "aarch64")]
            {
                assert_eq!(saved[3], 0x1234, "x4 clobbered");
                assert_eq!(saved[4], 0x5678, "x5 clobbered");
            }
            (ret, out_heap as *mut u64)
        };

        let run_get = |ctx: &mut ProcessCtx, map: u64, key: u64| -> u64 {
            let mut saved = [0u64; 2];
            let ret: u64;
            let ctx_ptr = ctx as *mut ProcessCtx;
            #[cfg(target_arch = "x86_64")]
            unsafe {
                core::arch::asm!(
                    "push r15",
                    "mov r15, rdi",
                    "call {thunk}",
                    "pop r15",
                    in("rdi") ctx_ptr,
                    in("rsi") map,
                    in("rdx") key,
                    thunk = sym beamrt_flatmap_get1_thunk,
                    lateout("rax") ret,
                    lateout("rsi") saved[0],
                    lateout("rdx") saved[1],
                    out("r10") _, out("r11") _,
                );
            }
            #[cfg(target_arch = "aarch64")]
            unsafe {
                core::arch::asm!(
                    "str x28, [sp, #-16]!",
                    "mov x28, x0",
                    "bl {thunk}",
                    "ldr x28, [sp], #16",
                    in("x0") ctx_ptr,
                    in("x1") map,
                    in("x2") key,
                    thunk = sym beamrt_flatmap_get1_thunk,
                    lateout("x0") ret,
                    lateout("x1") saved[0],
                    lateout("x2") saved[1],
                    out("x15") _, out("x16") _, out("x17") _, out("x30") _,
                    clobber_abi("C"),
                );
            }
            assert_eq!(saved[0], map, "get1 map arg clobbered");
            assert_eq!(saved[1], key, "get1 key arg clobbered");
            ret
        };

        // 1. FlatMapGet1: hit, definite miss, empty map, pid miss -> slow, non-map -> slow
        assert_eq!(run_get(&mut ctx, map_term, k1), v1);
        assert_eq!(run_get(&mut ctx, map_term, k2), v2);
        assert_eq!(run_get(&mut ctx, map_term, k_miss), FLATMAP_GET_MISS);
        assert_eq!(run_get(&mut ctx, empty_map, k1), FLATMAP_GET_MISS);
        assert_eq!(run_get(&mut ctx, map_term, abi::TAG_PID), FLATMAP_SLOW);
        assert_eq!(ctx.x_regs[0], map_term);
        assert_eq!(ctx.x_regs[1], abi::TAG_PID);
        assert_eq!(run_get(&mut ctx, k1, k1), FLATMAP_SLOW);
        assert_eq!(ctx.x_regs[0], k1);
        assert_eq!(ctx.x_regs[1], k1);

        // 2. FlatMapPut1: hit updates value and advances heap_top by 6 words
        let before_heap = ctx.heap_top;
        let (new_map, after_heap) = run_put(&mut ctx, map_term, k2, v_new);
        assert_eq!(new_map, Eterm::make_boxed(before_heap).0);
        assert_eq!(after_heap, unsafe { before_heap.add(6) });
        assert_eq!(run_get(&mut ctx, new_map, k1), v1);
        assert_eq!(run_get(&mut ctx, new_map, k2), v_new);
        assert_eq!(run_get(&mut ctx, map_term, k2), v2); // original map untouched

        // 3. FlatMapPut1: miss / empty / non-map / heap-full return FLATMAP_SLOW, stage x_regs[0..3], and leave heap_top untouched
        ctx.heap_top = after_heap;
        let (r_miss, h_miss) = run_put(&mut ctx, map_term, k_miss, v_new);
        assert_eq!(r_miss, FLATMAP_SLOW);
        assert_eq!(h_miss, after_heap);
        assert_eq!([ctx.x_regs[0], ctx.x_regs[1], ctx.x_regs[2]], [map_term, k_miss, v_new]);
        let (r_empty, h_empty) = run_put(&mut ctx, empty_map, k1, v_new);
        assert_eq!(r_empty, FLATMAP_SLOW);
        assert_eq!(h_empty, after_heap);
        ctx.heap_limit = unsafe { after_heap.add(4) }; // < 6 words needed
        let (r_full, h_full) = run_put(&mut ctx, map_term, k1, v_new);
        assert_eq!(r_full, FLATMAP_SLOW);
        assert_eq!(h_full, after_heap);
        assert_eq!([ctx.x_regs[0], ctx.x_regs[1], ctx.x_regs[2]], [map_term, k1, v_new]);
    }

    #[test]
    fn implicit_ctx_recv_next_ignores_poisoned_arg0() {
        let mut buf = vec![0u8; MAILBOX_OFFSET + 256];
        let base = buf.as_mut_ptr();
        unsafe {
            *(base.add(MAILBOX_OFFSET + scan::PEEKED) as *mut u32) = scan::ORDINARY;
            *(base.add(MAILBOX_OFFSET + scan::NEXT) as *mut u32) = 42;
            *(base.add(MAILBOX_OFFSET + scan::ORD) as *mut u32) = 7;
        }
        let ret: u64;
        let poison: u64 = 0xDEAD_BEEF_CAFE_BABEu64;
        #[cfg(target_arch = "x86_64")]
        unsafe {
            core::arch::asm!(
                "push r15",
                "mov r15, rax",
                "call {thunk}",
                "pop r15",
                in("rax") base,
                in("rdi") poison,
                thunk = sym beamrt_recv_next_thunk,
                lateout("rax") ret,
                out("rcx") _, out("r10") _, out("r11") _,
            );
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            core::arch::asm!(
                "str x28, [sp, #-16]!",
                "mov x28, x1",
                "bl {thunk}",
                "ldr x28, [sp], #16",
                in("x0") poison,
                in("x1") base,
                thunk = sym beamrt_recv_next_thunk,
                lateout("x0") ret,
                out("x9") _, out("x10") _, out("x11") _, out("x30") _,
            );
        }
        assert_eq!(ret, 0);
        unsafe {
            assert_eq!(*(base.add(MAILBOX_OFFSET + scan::ORD) as *const u32), 42);
            assert_eq!(*(base.add(MAILBOX_OFFSET + scan::PEEKED) as *const u32), scan::NONE);
        }
    }

    #[test]
    fn recv_next_thunk_advances_priority_lane() {
        let mut buf = vec![0u8; MAILBOX_OFFSET + 256];
        let base = buf.as_mut_ptr();
        unsafe {
            // Peeked::Priority == 2
            *(base.add(MAILBOX_OFFSET + scan::PEEKED) as *mut u32) = 2;
            *(base.add(MAILBOX_OFFSET + scan::NEXT) as *mut u32) = 99;
            *(base.add(MAILBOX_OFFSET + scan::PRIO) as *mut u32) = 5;
            *(base.add(MAILBOX_OFFSET + scan::ORD) as *mut u32) = 7;
        }
        let ret: u64;
        #[cfg(target_arch = "x86_64")]
        unsafe {
            core::arch::asm!(
                "push r15",
                "mov r15, rax",
                "call {thunk}",
                "pop r15",
                in("rax") base,
                thunk = sym beamrt_recv_next_thunk,
                lateout("rax") ret,
                out("rcx") _, out("r10") _, out("r11") _,
            );
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            core::arch::asm!(
                "str x28, [sp, #-16]!",
                "mov x28, x1",
                "bl {thunk}",
                "ldr x28, [sp], #16",
                in("x1") base,
                thunk = sym beamrt_recv_next_thunk,
                lateout("x0") ret,
                out("x9") _, out("x10") _, out("x11") _, out("x30") _,
            );
        }
        assert_eq!(ret, 0);
        unsafe {
            assert_eq!(*(base.add(MAILBOX_OFFSET + scan::PRIO) as *const u32), 99);
            assert_eq!(*(base.add(MAILBOX_OFFSET + scan::ORD) as *const u32), 7);
            assert_eq!(*(base.add(MAILBOX_OFFSET + scan::PEEKED) as *const u32), scan::NONE);
        }
    }

    #[test]
    fn call_direct_fast_paths_stay_on_process_stack() {
        let stack = alloc_stack(64 * 1024);
        let mut p = crate::process::Process::new(
            77,
            crate::process::Entry::Compiled(0),
            4096,
            stack,
        );
        // Null out `sched_os_sp` so any accidental OS-stack switch would fault immediately.
        p.ctx.sched_os_sp = core::ptr::null_mut();
        let erlang_mod = crate::atom::atom("erlang").atom_id();
        let make_key = |id: u32| (id << 20) | erlang_mod;
        let run = |p: &mut crate::process::Process, key: u32, a0: u64, a1: u64| -> (u64, i64) {
            assert!(
                p.ctx.heap_top < p.ctx.heap_limit,
                "test setup must leave young-heap headroom so gc_wanted is false"
            );
            let ctx = &mut p.ctx as *mut ProcessCtx;
            let heap = p.ctx.heap_top;
            let reds_in: i64 = 100;
            let ret: u64;
            let reds_out: i64;
            #[cfg(target_arch = "x86_64")]
            unsafe {
                core::arch::asm!(
                    "push r15", "push r14", "push r13", "sub rsp, 8",
                    "mov r15, rdi",
                    "mov r14, r8",
                    "mov r13, r9",
                    "call {thunk}",
                    "mov r8, r14",
                    "add rsp, 8", "pop r13", "pop r14", "pop r15",
                    in("rdi") ctx,
                    in("rsi") key as u64,
                    in("rdx") a0,
                    in("rcx") a1,
                    inout("r8") reds_in => reds_out,
                    in("r9") heap,
                    thunk = sym beamrt_call_bif_direct,
                    lateout("rax") ret,
                    clobber_abi("C"),
                );
            }
            #[cfg(target_arch = "aarch64")]
            unsafe {
                core::arch::asm!(
                    "stp x26, x27, [sp, #-32]!",
                    "str x28, [sp, #16]",
                    "mov x28, x0",
                    "mov x27, x4",
                    "mov x26, x5",
                    "bl {thunk}",
                    "mov x4, x27",
                    "ldr x28, [sp, #16]",
                    "ldp x26, x27, [sp], #32",
                    inout("x0") ctx => ret,
                    in("x1") key as u64,
                    in("x2") a0,
                    in("x3") a1,
                    inout("x4") reds_in => reds_out,
                    in("x5") heap,
                    thunk = sym beamrt_call_bif_direct,
                    clobber_abi("C"),
                );
            }
            (ret, reds_out)
        };

        // 1. erlang:self/0
        assert_eq!(run(&mut p, make_key(DIRECT_ID_SELF), 0, 0), (p.pid().0, 99));

        // 2. erlang:length/1 for 0, 1, and 15 elements
        assert_eq!(
            run(&mut p, make_key(DIRECT_ID_LENGTH), crate::term::Eterm::NIL.0, 0),
            (crate::term::Eterm::small(0).0, 99)
        );
        let list15 = crate::heap::make_list(&mut p, &[crate::term::Eterm::small(1); 15]);
        assert_eq!(
            run(&mut p, make_key(DIRECT_ID_LENGTH), list15.0, 0),
            (crate::term::Eterm::small(15).0, 99)
        );

        // 3. erlang:=:=/2 and erlang:=/=/2
        let s1 = crate::term::Eterm::small(42).0;
        let s2 = crate::term::Eterm::small(43).0;
        assert_eq!(run(&mut p, make_key(DIRECT_ID_EQX), s1, s1), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_EQX), s1, s2), (DIRECT_TERM_FALSE, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_NEX), s1, s1), (DIRECT_TERM_FALSE, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_NEX), s1, s2), (DIRECT_TERM_TRUE, 99));

        // 4. `hd/1` and the 15 zero-alloc arity-1 leaf BIFs stay on the process stack.
        let tup = crate::heap::make_tuple(&mut p, &[crate::term::Eterm::small(1), crate::term::Eterm::small(2)]);
        let bin = crate::heap::make_binary(&mut p, b"hello");
        let sub_aligned = crate::heap::make_sub_binary(&mut p, bin, 8, 24);
        let sub_bits = crate::heap::make_sub_binary(&mut p, bin, 3, 13);
        let bignum = crate::heap::make_int_i128(&mut p, (1i128 << 70) + 5);
        let flt = crate::heap::make_float(&mut p, 3.5);
        let rref = crate::heap::make_ref(&mut p, 99, 0);
        let mut mp = crate::map::empty(&mut p);
        for i in 1..=40 {
            mp = crate::map::put(&mut p, mp, crate::term::Eterm::small(i), crate::term::Eterm::small(i));
        }
        let cons = crate::heap::make_cons(&mut p, crate::term::Eterm::small(7), crate::term::Eterm::small(8));

        assert_eq!(run(&mut p, make_key(DIRECT_ID_NOT), DIRECT_TERM_TRUE, 0), (DIRECT_TERM_FALSE, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_NOT), DIRECT_TERM_FALSE, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(157), bin.0, 0), (crate::term::Eterm::small(5).0, 99));
        assert_eq!(run(&mut p, make_key(157), sub_bits.0, 0), (crate::term::Eterm::small(2).0, 99));
        assert_eq!(run(&mut p, make_key(159), tup.0, 0), (crate::term::Eterm::small(2).0, 99));
        assert_eq!(run(&mut p, make_key(160), mp.0, 0), (crate::term::Eterm::small(40).0, 99));
        assert_eq!(run(&mut p, make_key(161), cons.0, 0), (crate::term::Eterm::small(7).0, 99));
        assert_eq!(run(&mut p, make_key(162), cons.0, 0), (crate::term::Eterm::small(8).0, 99));
        assert_eq!(run(&mut p, make_key(165), DIRECT_TERM_TRUE, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(166), sub_aligned.0, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(166), sub_bits.0, 0), (DIRECT_TERM_FALSE, 99));
        assert_eq!(run(&mut p, make_key(168), DIRECT_TERM_FALSE, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(172), bignum.0, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(174), cons.0, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(175), mp.0, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(176), flt.0, 0), (DIRECT_TERM_TRUE, 99));
        let pid_w = p.pid().0;
        assert_eq!(run(&mut p, make_key(177), pid_w, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(179), rref.0, 0), (DIRECT_TERM_TRUE, 99));
        assert_eq!(run(&mut p, make_key(180), tup.0, 0), (DIRECT_TERM_TRUE, 99));

        // 5. erlang:get/1, put/2, erase/1 on immediate keys stay on the process stack
        //    when no table growth or shrink is needed, and bail (0) on boundaries/complex keys/tracing.
        let k1 = crate::term::Eterm::small(101).0;
        let v1 = crate::term::Eterm::small(201).0;
        let v2 = crate::term::Eterm::small(202).0;
        let undef = crate::term::Eterm::UNDEFINED.0;
        // Empty dict (0 slots): get/erase stay on process stack; first put bails to allocate.
        assert_eq!(run(&mut p, make_key(DIRECT_ID_GET1), k1, 0), (undef, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_ERASE1), k1, 0), (undef, 99));
        let ctx_ptr = &mut p.ctx as *mut ProcessCtx;
        assert_eq!(
            crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_PUT2, k1, v1),
            0,
            "first put on empty ProcDict must bail to allocate initial slots"
        );
        // Seed initial 4-slot Small table via OS-path `put`, then verify on-stack get/put/erase.
        p.dict.put(crate::term::Eterm::small(101), crate::term::Eterm::small(201));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_GET1), k1, 0), (v1, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_PUT2), k1, v2), (v1, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_ERASE1), k1, 0), (v2, 99));
        assert_eq!(run(&mut p, make_key(DIRECT_ID_GET1), k1, 0), (undef, 99));

        // Fill 4-slot Small table to capacity: existing update stays on stack; 5th key bails.
        for i in 0..4i64 {
            let k = crate::term::Eterm::small(i).0;
            assert_eq!(run(&mut p, make_key(DIRECT_ID_PUT2), k, k), (undef, 99));
        }
        assert_eq!(
            run(&mut p, make_key(DIRECT_ID_PUT2), crate::term::Eterm::small(0).0, v2),
            (crate::term::Eterm::small(0).0, 99)
        );
        let ctx_ptr = &mut p.ctx as *mut ProcessCtx;
        assert_eq!(
            crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_PUT2, crate::term::Eterm::small(4).0, v1),
            0,
            "5th distinct key must bail to grow Small 4 -> 8"
        );
        // Grow to 8-slot Small table, fill to 8, verify 9th bails to promote Small -> Hash.
        p.dict.put(crate::term::Eterm::small(4), crate::term::Eterm::small(4));
        for i in 5..8i64 {
            let k = crate::term::Eterm::small(i).0;
            assert_eq!(run(&mut p, make_key(DIRECT_ID_PUT2), k, k), (undef, 99));
        }
        let ctx_ptr = &mut p.ctx as *mut ProcessCtx;
        assert_eq!(
            crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_PUT2, crate::term::Eterm::small(8).0, v1),
            0,
            "9th distinct key must bail to promote Small -> Hash"
        );
        // Complex (non-immediate) keys must bail without touching heap or deep recursion on process stack.
        assert_eq!(crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_GET1, tup.0, 0), 0);
        assert_eq!(crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_PUT2, tup.0, v1), 0);
        assert_eq!(crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_ERASE1, tup.0, 0), 0);

        // Promote to Hash (capacity 16, 3/4 grow threshold = 12, shrink threshold len - 1 <= 4).
        p.dict.put(crate::term::Eterm::small(8), crate::term::Eterm::small(8));
        for i in 9..12i64 {
            let k = crate::term::Eterm::small(i).0;
            assert_eq!(run(&mut p, make_key(DIRECT_ID_PUT2), k, k), (undef, 99));
        }
        // len == 12 == 16 - 16/4 -> next insert must bail to grow Hash.
        let ctx_ptr = &mut p.ctx as *mut ProcessCtx;
        assert_eq!(
            crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_PUT2, crate::term::Eterm::small(12).0, v1),
            0,
            "Hash 3/4 load threshold must bail"
        );
        // Erase down to 5 entries stays on stack; erasing the 5th (len - 1 == 4 <= 16/4) bails.
        for i in 5..12i64 {
            let k = crate::term::Eterm::small(i).0;
            assert_eq!(run(&mut p, make_key(DIRECT_ID_ERASE1), k, 0), (k, 99));
        }
        let ctx_ptr = &mut p.ctx as *mut ProcessCtx;
        assert_eq!(
            crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_ERASE1, crate::term::Eterm::small(4).0, 0),
            0,
            "Hash shrink boundary must bail"
        );
        // Per-process call history (tracing) must bail.
        p.call_history = Some(Box::new(crate::process::CallHistory {
            size: 4,
            calls: Default::default(),
        }));
        let ctx_ptr = &mut p.ctx as *mut ProcessCtx;
        assert_eq!(crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_GET1, crate::term::Eterm::small(0).0, 0), 0);
        assert_eq!(crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_PUT2, crate::term::Eterm::small(0).0, v1), 0);
        assert_eq!(crate::bif_fast::fast_leaf_direct(ctx_ptr, DIRECT_ID_ERASE1, crate::term::Eterm::small(0).0, 0), 0);
        p.call_history = None;

        free_stack(p.stack.take().unwrap());
    }

    /// In a certified image, `beamrt_call_bif_direct` for `get/1`, `put/2`, `erase/1` must
    /// bail to `call_direct_on_os` before writing a single byte below SP (R-RT-STACK-LIMIT).
    /// Placing a `PROT_NONE` guard page immediately below the call's SP makes any push SIGSEGV.
    #[test]
    fn direct_proc_dict_certified_bails_before_touching_process_stack() {
        if let Ok(which) = std::env::var("BEAMRT_CERT_DIRECT_CHILD") {
            let id: u32 = which.parse().unwrap();
            crate::bif::link_all_bif_families();
            crate::certified::enable();
            let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
            let mem = unsafe {
                libc::mmap(
                    core::ptr::null_mut(),
                    2 * page,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            assert_ne!(mem, libc::MAP_FAILED);
            assert_eq!(unsafe { libc::mprotect(mem, page, libc::PROT_NONE) }, 0);
            let floor = unsafe { (mem as *mut u8).add(page) };

            let os_stack = alloc_stack(64 * 1024);
            let proc_stack = alloc_stack(64 * 1024);
            let mut p = crate::process::Process::new(
                79,
                crate::process::Entry::Compiled(0),
                crate::process::MIN_HEAP_SIZE,
                proc_stack,
            );
            p.ctx.sched_os_sp = os_stack.hi as *mut u8;
            let ctx = &mut p.ctx as *mut ProcessCtx;
            let erlang_atom = crate::atom::atom("erlang").atom_id();
            let key = (id << 20) | erlang_atom;
            let k = crate::term::Eterm::small(1).0;
            let v = crate::term::Eterm::small(2).0;
            let heap = p.ctx.heap_top;
            let reds_in: i64 = 100;
            let ret: u64;
            // Switch SP to right at the PROT_NONE boundary: on x86-64, `call` writes the
            // 8-byte return address at `floor`, so inside the thunk `rsp == floor`; on
            // aarch64, `bl` uses `x30` without touching SP, so inside the thunk `sp == floor`.
            // Any byte written below SP inside the thunk immediately faults on the guard page.
            #[cfg(target_arch = "x86_64")]
            unsafe {
                let call_sp = floor.add(8);
                core::arch::asm!(
                    "push r15", "push r14", "push r13", "push r12", "sub rsp, 8",
                    "mov r12, rsp",
                    "mov r15, rdi",
                    "mov r14, r8",
                    "mov r13, r9",
                    "mov rsp, r10",
                    "call {thunk}",
                    "mov rsp, r12",
                    "add rsp, 8", "pop r12", "pop r13", "pop r14", "pop r15",
                    in("rdi") ctx,
                    in("rsi") key as u64,
                    in("rdx") k,
                    in("rcx") v,
                    in("r8") reds_in,
                    in("r9") heap,
                    in("r10") call_sp,
                    thunk = sym beamrt_call_bif_direct,
                    lateout("rax") ret,
                    clobber_abi("C"),
                );
            }
            #[cfg(target_arch = "aarch64")]
            unsafe {
                core::arch::asm!(
                    "stp x26, x27, [sp, #-32]!",
                    "stp x28, x19, [sp, #16]",
                    "mov x19, sp",
                    "mov x28, x0",
                    "mov x27, x4",
                    "mov x26, x5",
                    "mov sp, x6",
                    "bl {thunk}",
                    "mov sp, x19",
                    "ldp x28, x19, [sp, #16]",
                    "ldp x26, x27, [sp], #32",
                    inout("x0") ctx => ret,
                    in("x1") key as u64,
                    in("x2") k,
                    in("x3") v,
                    in("x4") reds_in,
                    in("x5") heap,
                    in("x6") floor,
                    thunk = sym beamrt_call_bif_direct,
                    clobber_abi("C"),
                );
            }
            // If this BIF is admitted in a future certified table, it ran on the OS stack and returned cleanly.
            assert_eq!(ret, crate::term::Eterm::UNDEFINED.0);
            eprintln!("CERT_DIRECT_OK:{id}");
            std::process::exit(0);
        }

        let exe = std::env::current_exe().unwrap();
        for id in [DIRECT_ID_GET1, DIRECT_ID_PUT2, DIRECT_ID_ERASE1] {
            let out = std::process::Command::new(&exe)
                .args([
                    "--exact",
                    "asm_ctx::tests::direct_proc_dict_certified_bails_before_touching_process_stack",
                    "--nocapture",
                    "--test-threads=1",
                ])
                .env("BEAMRT_CERT_DIRECT_CHILD", id.to_string())
                .output()
                .unwrap();
            let code = out.status.code();
            let stderr = String::from_utf8_lossy(&out.stderr);
            let marker = format!("CERT_DIRECT_OK:{id}");
            assert!(
                code == Some(crate::fatal::EXIT_GATED)
                    || (code == Some(0) && stderr.contains(&marker)),
                "id={id} exited with {:?} (must not SIGSEGV or silently skip): {stderr}",
                out.status
            );
        }
    }

    #[test]
    fn make_fun_fast_path_stays_on_process_stack_and_survives_gc() {
        let stack = alloc_stack(64 * 1024);
        let mut p = crate::process::Process::new(
            78,
            crate::process::Entry::Compiled(0),
            crate::process::MIN_HEAP_SIZE,
            stack,
        );
        let fake_code = 0x0000_0000_1234_5678usize;
        let arity = 2u32;
        let nfree = 3u32;
        // Warm PUB_FUN_CACHE once (as the first slow-path call does in production).
        let expected_fe = crate::exports::fun_entry(fake_code, arity, nfree);

        let cap0 = crate::heap::make_tuple(&mut p, &[crate::term::Eterm::small(11), crate::term::Eterm::small(22)]);
        let cap1 = crate::heap::make_binary(&mut p, b"captured_bin");
        let cap2 = crate::term::Eterm::small(999);
        p.set_x(0, cap0);
        p.set_x(1, cap1);
        p.set_x(2, cap2);

        // Null out `sched_os_sp` so any accidental OS-stack switch would fault immediately.
        let saved_os_sp = p.ctx.sched_os_sp;
        p.ctx.sched_os_sp = core::ptr::null_mut();
        let ctx = &mut p.ctx as *mut ProcessCtx;
        let heap_in = p.ctx.heap_top;
        let fun_word: u64;
        let heap_out: *mut u64;
        #[cfg(target_arch = "x86_64")]
        unsafe {
            core::arch::asm!(
                "push r15", "push r13",
                "mov r15, rdi",
                "mov r13, r8",
                "call {thunk}",
                "mov r8, r13",
                "pop r13", "pop r15",
                in("rdi") ctx,
                in("rsi") fake_code as u64,
                in("rdx") arity as u64,
                in("rcx") nfree as u64,
                inout("r8") heap_in => heap_out,
                thunk = sym beamrt_make_fun_thunk,
                lateout("rax") fun_word,
                clobber_abi("C"),
            );
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            core::arch::asm!(
                "stp x26, x28, [sp, #-16]!",
                "mov x28, x0",
                "mov x26, x4",
                "bl {thunk}",
                "mov x4, x26",
                "ldp x26, x28, [sp], #16",
                inout("x0") ctx => fun_word,
                in("x1") fake_code as u64,
                in("x2") arity as u64,
                in("x3") nfree as u64,
                inout("x4") heap_in => heap_out,
                thunk = sym beamrt_make_fun_thunk,
                clobber_abi("C"),
            );
        }
        p.ctx.heap_top = heap_out;
        p.ctx.sched_os_sp = saved_os_sp;

        assert_eq!(heap_out, unsafe { heap_in.add(2 + nfree as usize) });
        let fun = crate::term::Eterm(fun_word);
        assert!(fun.is_fun());
        assert_eq!(fun.word(0) as *const crate::term::FunEntry, expected_fe as *const _);

        // Trigger a full GC and verify all captured free variables survive intact.
        p.set_x(0, fun);
        p.live_x = 1;
        crate::gc::collect(&mut p, 0, true);
        let survived = p.x(0);
        assert!(survived.is_fun());
        assert_eq!(survived.word(0) as *const crate::term::FunEntry, expected_fe as *const _);
        assert_eq!(survived.word_term(1).tuple_elems(), &[crate::term::Eterm::small(11), crate::term::Eterm::small(22)]);
        assert_eq!(crate::binary::as_bytes(survived.word_term(2)), Some(&b"captured_bin"[..]));
        assert_eq!(survived.word_term(3), crate::term::Eterm::small(999));

        free_stack(p.stack.take().unwrap());
    }

    #[test]
    fn recv_peek_thunk_matches_slow_impl_on_real_process_and_markers() {
        use crate::heap::OwnedTerm;
        use crate::mailbox::Signal;
        use crate::term::Eterm;

        let mut os_stack_buf = vec![0u64; 8192];
        let os_sp = unsafe { os_stack_buf.as_mut_ptr().add(os_stack_buf.len() - 16) as *mut u8 };

        let call_thunk = |p: &mut crate::process::Process| -> u64 {
            let saved_os_sp = p.ctx.sched_os_sp;
            p.ctx.sched_os_sp = os_sp;
            let ctx_ptr = p.ctx_ptr();
            let heap_in = p.ctx.heap_top;
            let reds_in = p.ctx.reds_left;
            let ret: u64;
            #[cfg(target_arch = "x86_64")]
            unsafe {
                core::arch::asm!(
                    "push r15",
                    "push r14",
                    "push r13",
                    "sub rsp, 8",
                    "mov r15, rdi",
                    "mov r14, rsi",
                    "mov r13, rdx",
                    "call {thunk}",
                    "add rsp, 8",
                    "pop r13",
                    "pop r14",
                    "pop r15",
                    in("rdi") ctx_ptr,
                    in("rsi") reds_in,
                    in("rdx") heap_in,
                    thunk = sym beamrt_recv_peek_thunk,
                    lateout("rax") ret,
                    clobber_abi("C"),
                );
            }
            #[cfg(target_arch = "aarch64")]
            unsafe {
                core::arch::asm!(
                    "str x28, [sp, #-16]!",
                    "str x27, [sp, #-16]!",
                    "str x26, [sp, #-16]!",
                    "mov x28, x3",
                    "mov x27, x1",
                    "mov x26, x2",
                    "bl {thunk}",
                    "ldr x26, [sp], #16",
                    "ldr x27, [sp], #16",
                    "ldr x28, [sp], #16",
                    in("x3") ctx_ptr,
                    in("x1") reds_in,
                    in("x2") heap_in,
                    thunk = sym beamrt_recv_peek_thunk,
                    lateout("x0") ret,
                    clobber_abi("C"),
                );
            }
            p.ctx.sched_os_sp = saved_os_sp;
            ret
        };

        let g_fast = crate::scheduler::TestProcGuard::register(990_201);
        let g_slow = crate::scheduler::TestProcGuard::register(990_202);
        let pf = unsafe { g_fast.cell.proc_mut() };
        let ps = unsafe { g_slow.cell.proc_mut() };

        // 1. Empty mailbox + empty inbound -> fast NON_VALUE without OS switch.
        assert_eq!(call_thunk(pf), crate::exports::recv_peek_impl(ps.ctx_ptr()));
        assert_eq!(call_thunk(pf), abi::TERM_THE_NON_VALUE);

        // 2. Empty mailbox + non-empty inbound -> falls back to slow path & drains inbound.
        for p in [&mut *pf, &mut *ps] {
            p.shared()
                .inbound
                .push(Signal::Msg(OwnedTerm::immediate(Eterm::small(77))));
        }
        let r_f = call_thunk(pf);
        let r_s = crate::exports::recv_peek_impl(ps.ctx_ptr());
        assert_eq!(r_f, r_s);
        assert_eq!(r_f, Eterm::small(77).0);
        assert_eq!(pf.mbox.remove().map(|m| m.term), ps.mbox.remove().map(|m| m.term));

        // 3. Two consecutive recv_markers followed by a real message -> skips markers on process stack.
        for p in [&mut *pf, &mut *ps] {
            let m1 = p.mbox.marker_reserve();
            p.mbox.marker_bind(m1, 1001);
            let m2 = p.mbox.marker_reserve();
            p.mbox.marker_bind(m2, 1002);
            p.mbox.push(OwnedTerm::immediate(Eterm::small(88)), false);
            p.mbox.marker_use(1001);
        }
        let r_f = call_thunk(pf);
        let r_s = crate::exports::recv_peek_impl(ps.ctx_ptr());
        assert_eq!(r_f, r_s);
        assert_eq!(r_f, Eterm::small(88).0);
        assert_eq!(pf.mbox.remove().map(|m| m.term), ps.mbox.remove().map(|m| m.term));

        // 4. Trailing markers only + empty inbound -> skips markers and returns NON_VALUE on process stack.
        for p in [&mut *pf, &mut *ps] {
            let m3 = p.mbox.marker_reserve();
            p.mbox.marker_bind(m3, 1003);
            p.mbox.marker_use(1003);
        }
        assert_eq!(call_thunk(pf), crate::exports::recv_peek_impl(ps.ctx_ptr()));
        assert_eq!(call_thunk(pf), abi::TERM_THE_NON_VALUE);

        // 5. Trailing marker + non-empty inbound -> skips marker, falls back to drain inbound.
        for p in [&mut *pf, &mut *ps] {
            let m4 = p.mbox.marker_reserve();
            p.mbox.marker_bind(m4, 1004);
            p.mbox.marker_use(1004);
            p.shared()
                .inbound
                .push(Signal::Msg(OwnedTerm::immediate(Eterm::small(99))));
        }
        let r_f = call_thunk(pf);
        let r_s = crate::exports::recv_peek_impl(ps.ctx_ptr());
        assert_eq!(r_f, r_s);
        assert_eq!(r_f, Eterm::small(99).0);
        assert_eq!(pf.mbox.remove().map(|m| m.term), ps.mbox.remove().map(|m| m.term));

        // 6. Priority message present -> falls back to slow path and returns priority message first.
        for p in [&mut *pf, &mut *ps] {
            p.mbox.push(OwnedTerm::immediate(Eterm::small(10)), false);
            p.mbox.push(OwnedTerm::immediate(Eterm::small(999)), true);
        }
        let r_f = call_thunk(pf);
        let r_s = crate::exports::recv_peek_impl(ps.ctx_ptr());
        assert_eq!(r_f, r_s);
        assert_eq!(r_f, Eterm::small(999).0);
    }

    #[test]
    fn recv_peek_thunk_fused_store_observed_by_rust_advance() {
        use crate::heap::OwnedTerm;
        use crate::term::Eterm;

        let g = crate::scheduler::TestProcGuard::register(990_203);
        let p = unsafe { g.cell.proc_mut() };
        p.mbox.push(OwnedTerm::immediate(Eterm::small(101)), false);
        p.mbox.push(OwnedTerm::immediate(Eterm::small(202)), false);
        // Null sched_os_sp guarantees the fast path executes without OS switch.
        p.ctx.sched_os_sp = core::ptr::null_mut();
        let ctx_ptr = p.ctx_ptr();
        let ret: u64;
        #[cfg(target_arch = "x86_64")]
        unsafe {
            core::arch::asm!(
                "push r15",
                "mov r15, rdi",
                "call {thunk}",
                "pop r15",
                in("rdi") ctx_ptr,
                thunk = sym beamrt_recv_peek_thunk,
                lateout("rax") ret,
                clobber_abi("C"),
            );
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            core::arch::asm!(
                "str x28, [sp, #-16]!",
                "mov x28, x3",
                "bl {thunk}",
                "ldr x28, [sp], #16",
                in("x3") ctx_ptr,
                thunk = sym beamrt_recv_peek_thunk,
                lateout("x0") ret,
                clobber_abi("C"),
            );
        }
        assert_eq!(ret, Eterm::small(101).0);
        // Rust `advance()` must observe `Peeked::Ordinary` and `peeked_next` written
        // by the single 64-bit fused store in `beamrt_recv_peek_thunk`.
        p.mbox.advance();
        assert_eq!(p.mbox.peek(), Some(Eterm::small(202)));
    }

    #[test]
    fn recv_peek_thunk_defers_pending_exit_until_queue_empty() {
        use crate::heap::OwnedTerm;
        use crate::process::{PendingExit, Y_EXIT};
        use crate::term::Eterm;

        // Branch 1: non-empty ordinary queue + pending_exit set -> fast path returns
        // the queued message without switching to the OS stack or triggering die_now.
        let g = crate::scheduler::TestProcGuard::register(990_204);
        let p = unsafe { g.cell.proc_mut() };
        p.mbox.push(OwnedTerm::immediate(Eterm::small(55)), false);
        p.pending_exit = PendingExit::Some(OwnedTerm::immediate(crate::atom::atom("killed")));
        p.ctx.sched_os_sp = core::ptr::null_mut();
        let ctx_ptr = p.ctx_ptr();
        let ret: u64;
        #[cfg(target_arch = "x86_64")]
        unsafe {
            core::arch::asm!(
                "push r15",
                "mov r15, rdi",
                "call {thunk}",
                "pop r15",
                in("rdi") ctx_ptr,
                thunk = sym beamrt_recv_peek_thunk,
                lateout("rax") ret,
                clobber_abi("C"),
            );
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            core::arch::asm!(
                "str x28, [sp, #-16]!",
                "mov x28, x3",
                "bl {thunk}",
                "ldr x28, [sp], #16",
                in("x3") ctx_ptr,
                thunk = sym beamrt_recv_peek_thunk,
                lateout("x0") ret,
                clobber_abi("C"),
            );
        }
        assert_eq!(ret, Eterm::small(55).0);
        assert!(p.pending_exit.is_some());
        assert_eq!(p.mbox.remove().map(|m| m.term), Some(Eterm::small(55)));

        // Branch 2: empty queue + pending_exit set -> label `30:` sees pending_exit
        // and enters the slow path (`recv_peek_on_os` -> `die_now` -> `Y_EXIT`).
        #[unsafe(naked)]
        unsafe extern "C" fn peek_entry_trampoline() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "call {thunk}",
                "ud2",
                thunk = sym beamrt_recv_peek_thunk,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "bl {thunk}",
                "brk #0",
                thunk = sym beamrt_recv_peek_thunk,
            );
        }

        let stack = alloc_stack(64 * 1024);
        let ctx_ptr = p.ctx_ptr();
        p.switch_sp = unsafe {
            init_stack(&stack, ctx_ptr, peek_entry_trampoline as *const () as usize)
        };
        unsafe { beamrt_ctx_switch_in(ctx_ptr) };
        assert_eq!(p.yield_reason, Y_EXIT);
        assert!(p.pending_exit.is_none());
        assert_eq!(
            p.exit_reason.as_ref().map(|r| r.term),
            Some(crate::atom::atom("killed"))
        );
        free_stack(stack);
    }

    /// What `call_grow_thunk` loads and stores: the general registers by number (`sp` is entry
    /// `SP`), the frame the return address is checked in, and the caller's `sp`.
    #[repr(C)]
    #[derive(Clone)]
    struct GrowRegs {
        before: [u64; 32],
        after: [u64; 32],
        host_sp: u64,
        /// The return address given to the thunk, and 1 once it has returned there.
        link: u64,
        returned: u64,
    }

    #[cfg(target_arch = "x86_64")]
    const SP: usize = 4;
    #[cfg(target_arch = "aarch64")]
    const SP: usize = 31;

    /// Enters the grow thunk as a compiled prologue's stub does, with every register of
    /// `regs.before`, and stores every register it returns with in `regs.after`. The process's stack
    /// holds, from `before[SP]` up, the return address (x86-64 only) and `regs`.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    unsafe extern "C" fn call_grow_thunk(regs: *mut GrowRegs) {
        core::arch::naked_asm!(
            "push rbx", "push rbp", "push r12", "push r13", "push r14", "push r15",
            "mov [rdi + {host}], rsp",
            "mov rsp, [rdi + 8*4]",
            "mov [rsp + 8], rdi",
            "lea rax, [rip + 2f]",
            "mov [rsp], rax",
            "mov [rdi + {link}], rax",
            "mov rax, [rdi + 8*0]", "mov rcx, [rdi + 8*1]", "mov rdx, [rdi + 8*2]", "mov rbx, [rdi + 8*3]",
            "mov rbp, [rdi + 8*5]", "mov rsi, [rdi + 8*6]",
            "mov r8, [rdi + 8*8]", "mov r9, [rdi + 8*9]", "mov r10, [rdi + 8*10]", "mov r11, [rdi + 8*11]",
            "mov r12, [rdi + 8*12]", "mov r13, [rdi + 8*13]", "mov r14, [rdi + 8*14]", "mov r15, [rdi + 8*15]",
            "mov rdi, [rdi + 8*7]",
            "jmp {thunk}",
            // Elsewhere is not here: only the address on top of the stack leads to the store.
            "ud2",
            "2:",
            "mov r11, [rsp]",
            "mov [r11 + {after} + 8*0], rax", "mov [r11 + {after} + 8*1], rcx", "mov [r11 + {after} + 8*2], rdx",
            "mov [r11 + {after} + 8*3], rbx", "mov [r11 + {after} + 8*4], rsp", "mov [r11 + {after} + 8*5], rbp",
            "mov [r11 + {after} + 8*6], rsi", "mov [r11 + {after} + 8*7], rdi", "mov [r11 + {after} + 8*8], r8",
            "mov [r11 + {after} + 8*9], r9", "mov [r11 + {after} + 8*12], r12", "mov [r11 + {after} + 8*13], r13",
            "mov [r11 + {after} + 8*14], r14", "mov [r11 + {after} + 8*15], r15",
            "mov qword ptr [r11 + {returned}], 1",
            "mov rsp, [r11 + {host}]",
            "pop r15", "pop r14", "pop r13", "pop r12", "pop rbp", "pop rbx",
            "ret",
            thunk = sym beamrt_grow_stack_thunk,
            after = const core::mem::offset_of!(GrowRegs, after),
            host = const core::mem::offset_of!(GrowRegs, host_sp),
            link = const core::mem::offset_of!(GrowRegs, link),
            returned = const core::mem::offset_of!(GrowRegs, returned),
        )
    }

    /// See the x86-64 form. `x18` belongs to the platform and is left alone.
    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    unsafe extern "C" fn call_grow_thunk(regs: *mut GrowRegs) {
        core::arch::naked_asm!(
            "stp x19, x20, [sp, #-96]!", "stp x21, x22, [sp, #16]", "stp x23, x24, [sp, #32]",
            "stp x25, x26, [sp, #48]", "stp x27, x28, [sp, #64]", "stp x29, x30, [sp, #80]",
            "mov x16, sp",
            "str x16, [x0, #{host}]",
            "ldr x16, [x0, #8*31]",
            "mov sp, x16",
            "str x0, [sp]",
            "mov x16, x0",
            "ldp x0, x1, [x16]", "ldp x2, x3, [x16, #8*2]", "ldp x4, x5, [x16, #8*4]", "ldp x6, x7, [x16, #8*6]",
            "ldp x8, x9, [x16, #8*8]", "ldp x10, x11, [x16, #8*10]", "ldp x12, x13, [x16, #8*12]", "ldp x14, x15, [x16, #8*14]",
            "ldp x19, x20, [x16, #8*19]", "ldp x21, x22, [x16, #8*21]", "ldp x23, x24, [x16, #8*23]",
            "ldp x25, x26, [x16, #8*25]", "ldp x27, x28, [x16, #8*27]", "ldr x29, [x16, #8*29]",
            "adr x30, 2f",
            "str x30, [x16, #{link}]",
            "b {thunk}",
            // Elsewhere is not here: only the link leads to the store.
            "brk #1",
            "2:",
            "ldr x16, [sp]",
            "add x17, x16, #{after}",
            "stp x0, x1, [x17]", "stp x2, x3, [x17, #8*2]", "stp x4, x5, [x17, #8*4]", "stp x6, x7, [x17, #8*6]",
            "stp x19, x20, [x17, #8*19]", "stp x21, x22, [x17, #8*21]", "stp x23, x24, [x17, #8*23]",
            "stp x25, x26, [x17, #8*25]", "stp x27, x28, [x17, #8*27]", "stp x29, x30, [x17, #8*29]",
            "mov x0, sp",
            "str x0, [x17, #8*31]",
            "mov x0, #1",
            "str x0, [x16, #{returned}]",
            "ldr x0, [x16, #{host}]",
            "mov sp, x0",
            "ldp x21, x22, [sp, #16]", "ldp x23, x24, [sp, #32]", "ldp x25, x26, [sp, #48]",
            "ldp x27, x28, [sp, #64]", "ldp x29, x30, [sp, #80]", "ldp x19, x20, [sp], #96",
            "ret",
            thunk = sym beamrt_grow_stack_thunk,
            after = const core::mem::offset_of!(GrowRegs, after),
            host = const core::mem::offset_of!(GrowRegs, host_sp),
            link = const core::mem::offset_of!(GrowRegs, link),
            returned = const core::mem::offset_of!(GrowRegs, returned),
        )
    }

    /// The list `def <name> : List Nat := [..]` of a Lean file of the contract.
    fn lean_list(file: &str, name: &str) -> Vec<usize> {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(file);
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let line = format!("def {name} : List Nat := [");
        let (_, rest) = text.split_once(&line).unwrap_or_else(|| panic!("{file} has no `{line}`"));
        rest.split_once(']').unwrap().0.split(',').map(|n| n.trim().parse().unwrap()).collect()
    }

    /// One call of the thunk: what `X86GrowThunk` / `A64GrowThunk` speak of, before and after.
    #[derive(Clone)]
    struct GrowCall {
        regs: GrowRegs,
        frame: u64,
        /// `stack_lo + STACK_GUARD`.
        lowest: u64,
        /// `ProcessCtx`, the stack and the young heap: `(name, address, words)`.
        before: Vec<(&'static str, usize, Vec<u64>)>,
        after: Vec<(&'static str, usize, Vec<u64>)>,
    }

    /// The fields of the contract that do not hold of `call`, under their Lean names. `ret` needs no
    /// test of its own: `call_grow_thunk` stores `returned` only at the return address it gave.
    fn grow_violations(call: &GrowCall, kept: &[usize]) -> Vec<&'static str> {
        let (before, after) = (&call.regs.before, &call.regs.after);
        let limit = |memory: &[(&str, usize, Vec<u64>)]| memory[0].2[abi::CTX_OFF_STACK_LIMIT as usize / 8];
        let mut wrong = Vec::new();
        let mut field = |name, holds: bool| {
            if !holds {
                wrong.push(name)
            }
        };
        field("ret", call.regs.returned == 1);
        #[cfg(target_arch = "x86_64")]
        field("sp", after[SP] == before[SP] + 8);
        #[cfg(target_arch = "aarch64")]
        {
            field("sp", after[SP] == before[SP]);
            field("lr", after[30] == before[beamc_core::abi_names::native_thunk::A64_GROW_LINK as usize]);
        }
        field("keep", kept.iter().all(|&r| after[r] == before[r]));
        let words = [abi::CTX_OFF_STACK_LIMIT as usize / 8, abi::CTX_OFF_SAVED_SP as usize / 8];
        let same = call.before.iter().zip(&call.after).all(|((name, _, a), (_, _, b))| {
            a.len() == b.len() && (a == b || *name == "ctx" && (0..a.len()).all(|i| a[i] == b[i] || words.contains(&i)))
        });
        field("mem", same);
        let (old, new) = (limit(&call.before), limit(&call.after));
        field("lower", u128::from(new) + u128::from(call.frame).div_ceil(16) * 16 <= u128::from(old));
        field("guard", call.lowest <= new);
        wrong
    }

    /// R-GROW (`TCB_UNTESTED` `U-RT-CALLS`): the real grow thunk, called as compiled code calls it, does
    /// what `X86GrowThunk` / `A64GrowThunk` (`X86GrowSite.lean`, `A64GrowMachEv.lean`) assume, field by
    /// field, for every frame size the reservation can still give, up to the exact fit, from several
    /// states of the stack. Without room the process ends instead (`STACK-EXIT`, `exports::stack_exhausted`).
    #[test]
    fn grow_thunk_meets_the_lean_contract() {
        #[cfg(target_arch = "x86_64")]
        let kept = lean_list("proofs/BeamcProofs/Sim/MachToIsa/X86GrowSite.lean", "x86GrowKept");
        #[cfg(target_arch = "aarch64")]
        let kept = lean_list("proofs/BeamcProofs/Sim/MachToIsa/A64GrowMachEv.lean", "a64GrowKept");
        assert!(kept.len() >= 12);
        let mut os_stack = vec![0u128; 4096];
        let os_top = unsafe { os_stack.as_mut_ptr().add(os_stack.len()) as *mut u8 };
        // As the scheduler leaves it: `call`'s return address is the only thing above the thunk's frame.
        #[cfg(target_arch = "x86_64")]
        let os_top = unsafe { os_top.sub(8) };
        let reserve = 64 * 1024;
        let mut p = crate::process::Process::new(
            79,
            crate::process::Entry::Compiled(0),
            crate::process::MIN_HEAP_SIZE,
            alloc_stack(reserve),
        );
        p.ctx.sched_os_sp = os_top;
        let ctx = &mut p.ctx as *mut ProcessCtx;
        let (lo, hi) = (p.stack_lo(), p.stack_hi() & !15);
        // Words no call may change: a different one everywhere.
        for (i, at) in (lo..hi).step_by(8).enumerate() {
            unsafe { *(at as *mut u64) = 0x5aa5_0000_0000_0000 | i as u64 };
        }
        let lowest = lo + crate::exports::STACK_GUARD;
        let heap = (p.ctx.heap_top as usize, p.ctx.heap_limit as usize);
        assert!(heap.0 < heap.1);
        let memory = || -> Vec<(&'static str, usize, Vec<u64>)> {
            [("ctx", ctx as usize, core::mem::size_of::<ProcessCtx>() / 8), ("stack", lo, (hi - lo) / 8), ("heap", heap.0, (heap.1 - heap.0) / 8)]
                .into_iter()
                .map(|(name, at, words)| (name, at, unsafe { core::slice::from_raw_parts(at as *const u64, words) }.to_vec()))
                .collect()
        };
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut calls = 0;
        let mut exact = 0;
        let mut last = None;
        for limit in [hi - 2048, hi - 8192, ((hi + lowest) / 2) & !15, lowest + 4096, lowest + 32, lowest + 16, lowest] {
            let room = limit - lowest;
            let frames = (0..=room).filter(|f| f % 8 == 0 || f % 16 == 1 || f % 16 == 15 || f + 24 >= room);
            for frame in frames.filter(|f| f % 64 < 24 || f + 64 >= room) {
                // A leaf's frame below the limit, a caller's above it: the thunk is entered with either.
                let sp = if frame % 32 == 0 { limit + 64 } else { limit - 64 };
                let mut regs = GrowRegs { before: [0; 32], after: [0; 32], host_sp: 0, link: 0, returned: 0 };
                for r in &mut regs.before {
                    seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
                    *r = seed;
                }
                regs.before[SP] = sp as u64;
                #[cfg(target_arch = "x86_64")]
                {
                    regs.before[beamc_core::abi_names::native_thunk::X86_GROW_FRAME as usize] = frame as u64;
                    regs.before[15] = ctx as u64;
                }
                #[cfg(target_arch = "aarch64")]
                {
                    regs.before[beamc_core::abi_names::native_thunk::A64_GROW_FRAME as usize] = frame as u64;
                    regs.before[28] = ctx as u64;
                }
                unsafe { (*ctx).set_stack_limit(limit as *mut u64) };
                let at = &mut regs as *mut GrowRegs;
                let mut before = memory();
                unsafe { call_grow_thunk(at) };
                let after = memory();
                // What `call_grow_thunk` itself puts on the stack before it enters the thunk.
                #[cfg(target_arch = "x86_64")]
                let put = [regs.link, at as u64];
                #[cfg(target_arch = "aarch64")]
                let put = [at as u64];
                for (k, word) in put.into_iter().enumerate() {
                    let i = (sp - lo) / 8 + k;
                    before[1].2[i] = word;
                    unsafe { *((sp + 8 * k) as *mut u64) = 0x5aa5_0000_0000_0000 | i as u64 };
                }
                let call = GrowCall { regs: regs.clone(), frame: frame as u64, lowest: lowest as u64, before, after };
                assert_eq!(grow_violations(&call, &kept), [""; 0], "frame {frame}, limit {limit:#x} of {lo:#x}..{hi:#x}");
                calls += 1;
                exact += usize::from(frame == room);
                if frame == 64 {
                    last = Some(call);
                }
            }
        }
        assert_eq!(exact, 7, "an exact fit in every state");
        assert!(calls > 3000, "{calls} calls");

        // One wrong thing at a time: that field, and no other, is reported.
        let good = last.unwrap();
        let reported = |change: &dyn Fn(&mut GrowCall)| {
            let mut call = good.clone();
            change(&mut call);
            grow_violations(&call, &kept)
        };
        let limit_word = abi::CTX_OFF_STACK_LIMIT as usize / 8;
        assert_eq!(reported(&|c| c.regs.returned = 0), ["ret"]);
        assert_eq!(reported(&|c| c.regs.after[SP] += 8), ["sp"]);
        #[cfg(target_arch = "aarch64")]
        assert_eq!(reported(&|c| c.regs.after[30] ^= 4), ["lr"]);
        for &r in &kept {
            assert_eq!(reported(&|c| c.regs.after[r] ^= 1), ["keep"], "register {r}");
        }
        for (region, word) in [(0, abi::CTX_OFF_HEAP_TOP as usize / 8), (1, 0), (1, (hi - lo) / 8 - 1), (2, 0)] {
            assert_eq!(reported(&|c| c.after[region].2[word] ^= 1), ["mem"], "word {word} of {}", good.after[region].0);
        }
        assert_eq!(reported(&|c| c.after[0].2[limit_word] = c.before[0].2[limit_word] - 32), ["lower"]);
        assert_eq!(reported(&|c| c.after[0].2[limit_word] = c.lowest - 16), ["guard"]);
        println!("grow thunk: {calls} calls, {exact} exact fits, {} registers kept", kept.len());
        p.ctx.sched_os_sp = core::ptr::null_mut();
        free_stack(p.stack.take().unwrap());
    }

    #[test]
    fn apply_fun_thunk_resolves_cached_export_inline_without_os_switch() {
        use crate::exports::{fast_mfa, EXPORT_GENERATION};
        use crate::heap;
        use core::sync::atomic::Ordering;

        let g = crate::scheduler::TestProcGuard::register(990_205);
        let p = unsafe { g.cell.proc_mut() };
        let m = crate::atom::atom("asm_ctx_export_fast_mod");
        let fns = [
            (crate::atom::atom("exp0"), 0u32, 0x1000usize),
            (crate::atom::atom("exp1"), 1u32, 0x2000usize),
            (crate::atom::atom("exp2"), 2u32, 0x3000usize),
            (crate::atom::atom("exp3"), 3u32, 0x4000usize),
        ];

        let mut cache = Box::new(fast_mfa::Cache::new());
        cache.generation = EXPORT_GENERATION.load(Ordering::Acquire);
        for &(f, arity, xentry) in &fns {
            let packed = m.0 | (f.0 << fast_mfa::ATOM_BITS) | ((arity as u64) << (2 * fast_mfa::ATOM_BITS));
            let index = (packed.wrapping_mul(fast_mfa::HASH) >> fast_mfa::INDEX_SHIFT) as usize;
            cache.entries[index] = fast_mfa::Entry { key: packed, xentry };
        }
        p.fast_mfa_cache = &mut *cache as *mut fast_mfa::Cache;
        // Null sched_os_sp ensures any accidental slow-path OS-stack switch would crash.
        p.ctx.sched_os_sp = core::ptr::null_mut();

        for &(f, arity, expected) in &fns {
            let export_fun = heap::make_export(p, m, f, arity);
            p.ctx.saved_pc = 0;
            let ctx_ptr = p.ctx_ptr();
            let heap_top = p.ctx.heap_top;
            let ret: u64;
            #[cfg(target_arch = "x86_64")]
            unsafe {
                core::arch::asm!(
                    "push r15",
                    "push r13",
                    "mov r15, rdi",
                    "mov r13, r8",
                    "call {thunk}",
                    "pop r13",
                    "pop r15",
                    in("rdi") ctx_ptr,
                    in("rsi") export_fun.0,
                    in("rdx") arity as u64,
                    in("r8") heap_top,
                    thunk = sym beamrt_apply_fun_thunk,
                    lateout("rax") ret,
                    clobber_abi("C"),
                );
            }
            #[cfg(target_arch = "aarch64")]
            unsafe {
                core::arch::asm!(
                    "stp x26, x28, [sp, #-16]!",
                    "mov x28, x0",
                    "mov x26, x4",
                    "bl {thunk}",
                    "ldp x26, x28, [sp], #16",
                    in("x0") ctx_ptr,
                    in("x1") export_fun.0,
                    in("x2") arity as u64,
                    in("x4") heap_top,
                    thunk = sym beamrt_apply_fun_thunk,
                    lateout("x0") ret,
                    clobber_abi("C"),
                );
            }
            assert_eq!(ret as usize, expected, "cached export arity {arity}");
            assert_eq!(p.ctx.saved_pc, 0, "cached export arity {arity} must stay on BEAM stack");
        }
        p.fast_mfa_cache = core::ptr::null_mut();
    }
}
