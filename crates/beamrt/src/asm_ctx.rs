//! Dual-stack execution: per-process native stacks, the process <-> scheduler context
//! switch, the process entry trampoline and the OS-stack call thunks used by every
//! C-ABI runtime helper. Hand-written for x86-64 (System V) and AArch64 (AAPCS64 on
//! Linux and Darwin; `x18` is never touched).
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
    ProcessCtx, OFF_RESUME_ARGS, OFF_RESUME_FN, OFF_RET_VAL, OFF_SWITCH_SP, OFF_YIELD_REASON,
    Y_EXIT,
};
use crate::term::local_fun_layout;
use beamc_core::abi;
use std::sync::Mutex;

/// Sentinel returned by a blocking helper body: "suspend the process, then call me again".
/// It is a boxed-tagged pointer to an impossible address, so never a valid term.
pub const BLOCK: u64 = u64::MAX - 1;

/// Initial logical stack size for compiled BEAM code.
pub const STACK_INITIAL: usize = 2048;
/// Default per-process virtual stack reservation (committed lazily by the kernel).
pub const STACK_RESERVE_DEFAULT: usize = 1 << 20;
/// Rust-native bodies switching out closer than this to the reservation bottom abort
/// (compiled code is bounded by `ctx.stack_limit` checks instead).
const STACK_LOW_WATER: usize = 16 * 1024;
const MAILBOX_OFFSET: usize = core::mem::offset_of!(crate::process::Process, mbox);

// ------------------------------------------------------------------------------------------
// Minimal libc bindings (no external crates).
// ------------------------------------------------------------------------------------------

mod sys {
    use core::ffi::c_void;
    extern "C" {
        pub fn mmap(
            addr: *mut c_void,
            len: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            off: i64,
        ) -> *mut c_void;
        pub fn madvise(addr: *mut c_void, len: usize, advice: i32) -> i32;
    }
    pub const PROT_RW: i32 = 0x1 | 0x2;
    #[cfg(target_os = "linux")]
    pub const MAP_FLAGS: i32 = 0x02 | 0x20 | 0x4000; // PRIVATE | ANONYMOUS | NORESERVE
    #[cfg(target_os = "macos")]
    pub const MAP_FLAGS: i32 = 0x0002 | 0x1000; // PRIVATE | ANON
    #[cfg(target_os = "linux")]
    pub const MADV_RELEASE: i32 = 4; // MADV_DONTNEED
    #[cfg(target_os = "macos")]
    pub const MADV_RELEASE: i32 = 5; // MADV_FREE
    /// Linux `MADV_NOHUGEPAGE`: a 2 MiB THP would commit two whole stack reservations.
    #[cfg(target_os = "linux")]
    pub const MADV_NOHUGEPAGE: i32 = 15;
}

/// Pages of `[lo, hi)` currently resident (Linux `mincore`; diagnostics and tests).
#[cfg(target_os = "linux")]
pub fn resident_pages(lo: usize, hi: usize) -> usize {
    extern "C" {
        fn mincore(addr: *mut core::ffi::c_void, len: usize, vec: *mut u8) -> i32;
    }
    let n = (hi - lo).div_ceil(4096);
    let mut v = vec![0u8; n];
    if unsafe { mincore(lo as *mut core::ffi::c_void, hi - lo, v.as_mut_ptr()) } != 0 {
        return 0;
    }
    v.iter().filter(|b| **b & 1 != 0).count()
}

/// A process stack: a fixed virtual reservation `[lo, hi)` inside a slab.
pub struct Stack {
    pub lo: usize,
    pub hi: usize,
    class: usize,
    slab: usize,
}

unsafe impl Send for Stack {}

/// Stacks per slab mapping. Slabs (not single stacks) are the unit of mmap and of page
/// release, so 1M processes need ~62k mappings and teardown costs one `madvise` per slab.
const SLAB_STACKS: usize = 16;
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

/// Allocates a process stack with at least `reserve` bytes of virtual space.
pub fn alloc_stack(reserve: usize) -> Stack {
    let reserve = reserve.max(64 * 1024).next_power_of_two();
    let mut pools = POOLS.lock().unwrap_or_else(|e| e.into_inner());
    let class = match pools.iter().position(|p| p.reserve == reserve) {
        Some(i) => i,
        None => {
            pools.push(Pool {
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
            let len = reserve * SLAB_STACKS;
            let base = unsafe {
                sys::mmap(
                    core::ptr::null_mut(),
                    len,
                    sys::PROT_RW,
                    sys::MAP_FLAGS,
                    -1,
                    0,
                )
            };
            if base as isize == -1 || base.is_null() {
                panic!("beamrt: mmap of process stack slab failed");
            }
            let base = base as usize;
            #[cfg(target_os = "linux")]
            unsafe {
                sys::madvise(base as *mut core::ffi::c_void, len, sys::MADV_NOHUGEPAGE)
            };
            let slab = pool.slabs.len();
            pool.slabs.push(Slab {
                base,
                free: SLAB_STACKS,
                touched: false,
            });
            for i in (1..SLAB_STACKS).rev() {
                let lo = base + i * reserve;
                pool.free.push(Stack {
                    lo,
                    hi: lo + reserve,
                    class,
                    slab,
                });
            }
            Stack {
                lo: base,
                hi: base + reserve,
                class,
                slab,
            }
        }
    };
    let slab = &mut pool.slabs[s.slab];
    slab.free -= 1;
    slab.touched = true;
    s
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
    pool.free.push(s);
    let hot = pool.free.len();
    let slab = &mut pool.slabs[slab_idx];
    slab.free += 1;
    if slab.free == SLAB_STACKS && slab.touched && hot > HOT_STACKS {
        slab.touched = false;
        let base = slab.base;
        // `pools` stays locked until the pages are released (see above).
        SLAB_RELEASES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        unsafe {
            sys::madvise(
                base as *mut core::ffi::c_void,
                reserve * SLAB_STACKS,
                sys::MADV_RELEASE,
            )
        };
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
pub unsafe extern "C" fn beamrt_ctx_switch_out(ctx: *mut ProcessCtx) {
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
pub unsafe extern "C" fn beamrt_ctx_switch_out(ctx: *mut ProcessCtx) {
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
                "call {out}",
                "jmp 3b",
                "4:",
                "pop r14",
                "pop r13",
                "pop r12",
                "pop rbx",
                "pop rbp",
                "ret",
                spc = const beamc_core::abi::CTX_OFF_SAVED_PC,
                ssp = const beamc_core::abi::CTX_OFF_SAVED_SP,
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
                out = sym $crate::asm_ctx::beamrt_ctx_switch_out,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "str x30, [x0, #{spc}]",
                "mov x9, sp",
                "str x9, [x0, #{ssp}]",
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
                "bl {out}",
                "b 3b",
                "4:",
                "ldp x19, x20, [sp, #16]",
                "ldp x21, x22, [sp, #32]",
                "ldp x29, x30, [sp], #48",
                "ret",
                spc = const beamc_core::abi::CTX_OFF_SAVED_PC,
                ssp = const beamc_core::abi::CTX_OFF_SAVED_SP,
                lo = const $crate::process::OFF_STACK_LO,
                hi = const $crate::process::OFF_STACK_HI,
                os_sp = const beamc_core::abi::CTX_OFF_SCHED_OS_SP,
                imp = sym $imp,
                out = sym $crate::asm_ctx::beamrt_ctx_switch_out,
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
        "push qword ptr [r15 + {spc}]",
        "ret",
        "ud2",
        ssp = const abi::CTX_OFF_SAVED_SP,
        spc = const abi::CTX_OFF_SAVED_PC,
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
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
        "ldr x30, [x28, #{spc}]",
        "ret",
        "brk #0",
        ssp = const abi::CTX_OFF_SAVED_SP,
        spc = const abi::CTX_OFF_SAVED_PC,
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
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

macro_rules! compiled_thunks {
    ($grow:ident => $grow_name:ident; $($rt:ident => $name:ident, $module:ident::$helper:ident;)*
        @native $($native:ident => $native_name:ident, $native_module:ident::$native_helper:ident;)*) => {
        compiled_thunks!(@emit $grow_name; $($name, $module::$helper;)* $($native_name, $native_module::$native_helper;)*);
    };
    // These helpers are called after the compiled thunk has switched to the
    // OS stack. The exported C ABI entry points still support either stack.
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
            // defer ordinary signals until the scan runs out of messages.
            // The acquire read of the hint pairs with the producer's store
            // after it enqueues a priority signal.
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "cmp qword ptr [rdi + {hint}], 0",
                "jne 2f",
                "cmp byte ptr [rdi + {exit}], {no_exit}",
                "jne 2f",
                "cmp qword ptr [rdi + {prio_len}], 0",
                "jne 2f",
                "mov r10d, [rdi + {ord}]",
                "cmp r10d, {nil}",
                "je 2f",
                "imul r10, {size}",
                "add r10, [rdi + {nodes}]",
                "mov rax, [r10 + {term}]",
                "cmp rax, {non_value}",
                "je 2f",
                "mov r10d, [r10 + {node_next}]",
                "mov [rdi + {next}], r10d",
                "mov byte ptr [rdi + {peeked}], {ordinary}",
                "inc qword ptr [rdi + {examined}]",
                "ret",
                "2:",
                "jmp {slow}",
                hint = const core::mem::offset_of!(crate::process::ProcCell, sh)
                    + core::mem::offset_of!(crate::process::Shared, prio_hint),
                exit = const core::mem::offset_of!(crate::process::Process, pending_exit),
                no_exit = const crate::process::NO_PENDING_EXIT,
                prio_len = const MAILBOX_OFFSET + scan::PRIO_LEN,
                ord = const MAILBOX_OFFSET + scan::ORD,
                nil = const scan::NIL,
                size = const scan::NODE_SIZE,
                nodes = const MAILBOX_OFFSET + scan::NODES,
                term = const scan::NODE_TERM,
                non_value = const abi::TERM_THE_NON_VALUE,
                node_next = const scan::NODE_NEXT,
                next = const MAILBOX_OFFSET + scan::NEXT,
                peeked = const MAILBOX_OFFSET + scan::PEEKED,
                ordinary = const scan::ORDINARY,
                examined = const MAILBOX_OFFSET + scan::EXAMINED,
                slow = sym recv_peek_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "add x9, x0, #{hint}",
                "ldar x9, [x9]",
                "cbnz x9, 2f",
                "ldrb w9, [x0, #{exit}]",
                "cmp w9, #{no_exit}",
                "b.ne 2f",
                "add x9, x0, #{mailbox}",
                "ldr x10, [x9, #{prio_len}]",
                "cbnz x10, 2f",
                "ldr w10, [x9, #{ord}]",
                "mov w12, #{nil}",
                "cmp w10, w12",
                "b.eq 2f",
                "ldr x11, [x9, #{nodes}]",
                "mov x12, #{size}",
                "madd x10, x10, x12, x11",
                "ldr x11, [x10, #{term}]",
                "cmp x11, #{non_value}",
                "b.eq 2f",
                "ldr w10, [x10, #{node_next}]",
                "str w10, [x9, #{next}]",
                "mov w10, #{ordinary}",
                "strb w10, [x9, #{peeked}]",
                "ldr x10, [x9, #{examined}]",
                "add x10, x10, #1",
                "str x10, [x9, #{examined}]",
                "mov x0, x11",
                "ret",
                "2:",
                "b {slow}",
                hint = const core::mem::offset_of!(crate::process::ProcCell, sh)
                    + core::mem::offset_of!(crate::process::Shared, prio_hint),
                exit = const core::mem::offset_of!(crate::process::Process, pending_exit),
                no_exit = const crate::process::NO_PENDING_EXIT,
                mailbox = const MAILBOX_OFFSET,
                prio_len = const scan::PRIO_LEN,
                ord = const scan::ORD,
                nil = const scan::NIL,
                size = const scan::NODE_SIZE,
                nodes = const scan::NODES,
                term = const scan::NODE_TERM,
                non_value = const abi::TERM_THE_NON_VALUE,
                node_next = const scan::NODE_NEXT,
                next = const scan::NEXT,
                peeked = const scan::PEEKED,
                ordinary = const scan::ORDINARY,
                examined = const scan::EXAMINED,
                slow = sym recv_peek_on_os,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_recv_next) => {
        /// Advance the selected mailbox cursor from the cached successor.
        ///
        /// # Safety
        /// Requires the compiled BEAM ABI with the current process in the
        /// first argument register.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "movzx eax, byte ptr [rdi + {peeked}]",
                "cmp eax, {none}",
                "je 3f",
                "mov r10d, [rdi + {next}]",
                "cmp eax, {ordinary}",
                "jne 2f",
                "mov [rdi + {ord}], r10d",
                "jmp 4f",
                "2:",
                "mov [rdi + {prio}], r10d",
                "4:",
                "mov byte ptr [rdi + {peeked}], {none}",
                "3:",
                "xor eax, eax",
                "ret",
                peeked = const MAILBOX_OFFSET + scan::PEEKED,
                next = const MAILBOX_OFFSET + scan::NEXT,
                ord = const MAILBOX_OFFSET + scan::ORD,
                prio = const MAILBOX_OFFSET + scan::PRIO,
                none = const scan::NONE,
                ordinary = const scan::ORDINARY,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "mov x9, #{mailbox}",
                "add x9, x0, x9",
                "ldrb w10, [x9, #{peeked}]",
                "cmp w10, #{none}",
                "b.eq 3f",
                "ldr w11, [x9, #{next}]",
                "cmp w10, #{ordinary}",
                "b.ne 2f",
                "str w11, [x9, #{ord}]",
                "b 4f",
                "2:",
                "str w11, [x9, #{prio}]",
                "4:",
                "mov w10, #{none}",
                "strb w10, [x9, #{peeked}]",
                "3:",
                "mov x0, xzr",
                "ret",
                mailbox = const MAILBOX_OFFSET,
                peeked = const scan::PEEKED,
                next = const scan::NEXT,
                ord = const scan::ORD,
                prio = const scan::PRIO,
                none = const scan::NONE,
                ordinary = const scan::ORDINARY,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_bif_cmp) => {
        compiled_thunks!(@os_body [] cmp_on_os, crate::exports::cmp_impl);

        /// Resolve common exact boxed comparisons (local refs, byte-aligned heap binaries,
        /// and short tuple mismatches) on the process stack without switching to the OS stack.
        ///
        /// # Safety
        /// Requires the compiled BEAM ABI and valid tagged comparison operands.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "test rcx, rcx",
                "jz 5f",
                "cmp rsi, rdx",
                "je 4f",
                "mov eax, esi",
                "and eax, {primary}",
                "cmp eax, {boxed}",
                "jne 5f",
                "mov eax, edx",
                "and eax, {primary}",
                "cmp eax, {boxed}",
                "jne 5f",
                "mov r8, [rsi - {boxed}]",
                "mov r9, [rdx - {boxed}]",
                // Fast path 1: 2-word local HDR_REF (word 0 is unique identity;
                // word 1 is alias routing state, ignored by exact equality).
                "cmp r8, {ref2}",
                "jne 6f",
                "cmp r9, {ref2}",
                "jne 7f",
                "mov r10, [rsi + {first}]",
                "xor eax, eax",
                "cmp r10, [rdx + {first}]",
                "setne al",
                "ret",
                "7:",
                "and r9d, {subtag_mask}",
                "cmp r9d, {hdr_ref}",
                "je 5f",
                "mov eax, 1",
                "ret",
                // Fast path 2: byte-aligned HDR_HEAP_BIN vs HDR_HEAP_BIN.
                "6:",
                "mov eax, r8d",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_heap_bin}",
                "jne 8f",
                "mov eax, r9d",
                "and eax, {subtag_mask}",
                "cmp eax, {hdr_heap_bin}",
                "jne 5f",
                "mov r10, [rsi + {first}]",
                "cmp r10, [rdx + {first}]",
                "jne 3f",
                "test r10, r10",
                "jz 4f",
                "test r10b, 7",
                "jnz 5f",
                "cmp r8, r9",
                "jne 5f",
                "lea r8, [rsi + {bin_data}]",
                "lea r9, [rdx + {bin_data}]",
                "9:",
                "cmp r10, 64",
                "jbe 10f",
                "mov r11, [r8]",
                "cmp r11, [r9]",
                "jne 3f",
                "add r8, 8",
                "add r9, 8",
                "sub r10, 64",
                "jmp 9b",
                "10:",
                "mov r11, [r8]",
                "xor r11, [r9]",
                "mov ecx, 64",
                "sub ecx, r10d",
                "shl r11, cl",
                "xor eax, eax",
                "test r11, r11",
                "setnz al",
                "ret",
                // Fast path 3: 2-tuple header or word-only immediate element 0 mismatch.
                "8:",
                "cmp r8, {tuple2}",
                "jne 5f",
                "cmp r9, {tuple2}",
                "jne 3f",
                "mov r8, [rsi + {first}]",
                "mov r9, [rdx + {first}]",
                "cmp r8, r9",
                "je 5f",
                "mov eax, r8d",
                "and eax, {primary}",
                "cmp eax, {immed}",
                "je 2f",
                "mov r8, r9",
                "mov eax, r8d",
                "and eax, {primary}",
                "cmp eax, {immed}",
                "jne 5f",
                "2:",
                // Only exclude word-only immediates. The resolver handles the
                // equivalent external encodings of local pids and ports.
                "and r8d, {immed2}",
                "cmp r8d, {pid}",
                "je 5f",
                "cmp r8d, {port}",
                "je 5f",
                "3:",
                "mov eax, 1",
                "ret",
                "4:",
                "xor eax, eax",
                "ret",
                "5:",
                "jmp {slow}",
                primary = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                immed = const abi::TAG_PRIMARY_IMMED,
                immed2 = const abi::TAG_IMMED2_MASK,
                pid = const abi::TAG_PID,
                port = const abi::TAG_PORT,
                subtag_mask = const crate::term::cmp_fast_layout::SUBTAG_MASK,
                hdr_ref = const crate::term::cmp_fast_layout::REF_SUBTAG,
                hdr_heap_bin = const crate::term::cmp_fast_layout::HEAP_BIN_SUBTAG,
                ref2 = const crate::term::cmp_fast_layout::REF_2_HEADER,
                tuple2 = const crate::term::cmp_fast_layout::TUPLE_2_HEADER,
                first = const crate::term::cmp_fast_layout::FIRST_WORD,
                bin_data = const crate::term::cmp_fast_layout::HEAP_BIN_DATA_OFF,
                slow = sym cmp_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "cbz x3, 5f",
                "cmp x1, x2",
                "b.eq 4f",
                "and x9, x1, #{primary}",
                "cmp x9, #{boxed}",
                "b.ne 5f",
                "and x10, x2, #{primary}",
                "cmp x10, #{boxed}",
                "b.ne 5f",
                "ldur x9, [x1, #-{boxed}]",
                "ldur x10, [x2, #-{boxed}]",
                // Fast path 1: 2-word local HDR_REF.
                "cmp x9, #{ref2}",
                "b.ne 6f",
                "cmp x10, #{ref2}",
                "b.ne 7f",
                "ldur x11, [x1, #{first}]",
                "ldur x12, [x2, #{first}]",
                "cmp x11, x12",
                "cset x0, ne",
                "ret",
                "7:",
                "and x10, x10, #{subtag_mask}",
                "cmp x10, #{hdr_ref}",
                "b.eq 5f",
                "mov x0, #1",
                "ret",
                // Fast path 2: byte-aligned HDR_HEAP_BIN vs HDR_HEAP_BIN.
                "6:",
                "and x11, x9, #{subtag_mask}",
                "cmp x11, #{hdr_heap_bin}",
                "b.ne 8f",
                "and x12, x10, #{subtag_mask}",
                "cmp x12, #{hdr_heap_bin}",
                "b.ne 5f",
                "ldur x11, [x1, #{first}]",
                "ldur x12, [x2, #{first}]",
                "cmp x11, x12",
                "b.ne 3f",
                "cbz x11, 4f",
                "tst x11, #7",
                "b.ne 5f",
                "cmp x9, x10",
                "b.ne 5f",
                "add x13, x1, #{bin_data}",
                "add x14, x2, #{bin_data}",
                "9:",
                "cmp x11, #64",
                "b.ls 10f",
                "ldr x9, [x13], #8",
                "ldr x10, [x14], #8",
                "cmp x9, x10",
                "b.ne 3f",
                "sub x11, x11, #64",
                "b 9b",
                "10:",
                "ldr x9, [x13]",
                "ldr x10, [x14]",
                "eor x9, x9, x10",
                "mov x12, #64",
                "sub x12, x12, x11",
                "lsl x9, x9, x12",
                "cmp x9, #0",
                "cset x0, ne",
                "ret",
                // Fast path 3: 2-tuple header or word-only immediate element 0 mismatch.
                "8:",
                "cmp x9, #{tuple2}",
                "b.ne 5f",
                "cmp x10, #{tuple2}",
                "b.ne 3f",
                "ldur x9, [x1, #{first}]",
                "ldur x10, [x2, #{first}]",
                "cmp x9, x10",
                "b.eq 5f",
                "and x11, x9, #{primary}",
                "cmp x11, #{immed}",
                "b.eq 2f",
                "mov x9, x10",
                "and x11, x9, #{primary}",
                "cmp x11, #{immed}",
                "b.ne 5f",
                "2:",
                "and x9, x9, #{immed2}",
                "cmp x9, #{pid}",
                "b.eq 5f",
                "cmp x9, #{port}",
                "b.eq 5f",
                "3:",
                "mov x0, #1",
                "ret",
                "4:",
                "mov x0, xzr",
                "ret",
                "5:",
                "b {slow}",
                primary = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                immed = const abi::TAG_PRIMARY_IMMED,
                immed2 = const abi::TAG_IMMED2_MASK,
                pid = const abi::TAG_PID,
                port = const abi::TAG_PORT,
                subtag_mask = const crate::term::cmp_fast_layout::SUBTAG_MASK,
                hdr_ref = const crate::term::cmp_fast_layout::REF_SUBTAG,
                hdr_heap_bin = const crate::term::cmp_fast_layout::HEAP_BIN_SUBTAG,
                ref2 = const crate::term::cmp_fast_layout::REF_2_HEADER,
                tuple2 = const crate::term::cmp_fast_layout::TUPLE_2_HEADER,
                first = const crate::term::cmp_fast_layout::FIRST_WORD,
                bin_data = const crate::term::cmp_fast_layout::HEAP_BIN_DATA_OFF,
                slow = sym cmp_on_os,
            );
        }
    };
    (@callee $name:ident, bif_fast::apply_mfa) => {
        compiled_thunks!(@os_body [] apply_mfa_on_os, crate::bif_fast::apply_mfa);
        compiled_thunks!(@os_body [] apply_cached_bif_on_os, crate::bif_fast::apply_cached_bif);

        /// Resolve a linked export in place or dispatch a known BIF on the OS stack.
        ///
        /// # Safety
        /// Requires the pinned BEAM registers and the native resolver arguments.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            // A forced call-safepoint collection clamps heap_limit to heap_top.
            // The pinned top also catches a compiled heap that has just filled.
            // Option<Box<NifCall>> uses a null pointer for None.
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "cmp r13, [rdi + {limit}]",
                "jae 4f",
                "cmp qword ptr [rdi + {nif_call}], 0",
                "jne 4f",
                "cmp rcx, {max_args}",
                "jae 4f",
                "mov rax, rsi",
                "or rax, rdx",
                "jz 4f",
                "shr rax, {atom_bits}",
                "jnz 4f",
                "mov r8, [rdi + {cache_ptr}]",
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
                "mov r10, [rdi + {nif_modules}]",
                "mov r11, rsi",
                "shr r11, {atom_shift}",
                "bt qword ptr [r10], r11",
                "jc 4f",
                "ret",
                "4:",
                "jmp {slow}",
                "5:",
                "bts r9, {bif_bit}",
                "cmp [rax + {key}], r9",
                "jne 4b",
                "mov r10, [rdi + {nif_modules}]",
                "mov r11, rsi",
                "shr r11, {atom_shift}",
                "bt qword ptr [r10], r11",
                "jc 4b",
                "mov r8, [rax + {xentry}]",
                "jmp {cached_bif}",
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
                nif_modules = const core::mem::offset_of!(crate::process::Process, nif_modules),
                atom_shift = const abi::IMMED2_SHIFT,
                generation = sym crate::exports::EXPORT_GENERATION,
                slow = sym apply_mfa_on_os,
                cached_bif = sym apply_cached_bif_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "ldr x9, [x0, #{limit}]",
                "cmp x26, x9",
                "b.hs 4f",
                "ldr x9, [x0, #{nif_call}]",
                "cbnz x9, 4f",
                "cmp x3, #{max_args}",
                "b.hs 4f",
                "orr x9, x1, x2",
                "cbz x9, 4f",
                "lsr x9, x9, #{atom_bits}",
                "cbnz x9, 4f",
                "ldr x12, [x0, #{cache_ptr}]",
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
                "ldr x10, [x0, #{nif_modules}]",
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
                "orr x10, x10, #{bif_mask}",
                "cmp x14, x10",
                "b.ne 4b",
                "ldr x10, [x0, #{nif_modules}]",
                "lsr x9, x1, #{word_shift}",
                "add x10, x10, x9, lsl #3",
                "ldar x10, [x10]",
                "lsr x9, x1, #{atom_shift}",
                "lsrv x10, x10, x9",
                "tbnz x10, #0, 4b",
                "ldr x4, [x13, #{xentry}]",
                "b {cached_bif}",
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
                nif_modules = const core::mem::offset_of!(crate::process::Process, nif_modules),
                atom_shift = const abi::IMMED2_SHIFT,
                word_shift = const abi::IMMED2_SHIFT + u64::BITS.trailing_zeros(),
                generation = sym crate::exports::EXPORT_GENERATION,
                slow = sym apply_mfa_on_os,
                cached_bif = sym apply_cached_bif_on_os,
            );
        }
    };
    (@callee $name:ident, exports::beamrt_apply_fun) => {
        compiled_thunks!(@os_body [] apply_fun_on_os, crate::exports::beamrt_apply_fun);

        /// Resolve a local closure without leaving the process stack. Preserve the
        /// resolver arguments and the caller's return address on every slow edge.
        ///
        /// # Safety
        /// Requires the compiled BEAM ABI and a valid tagged term in the second
        /// platform argument register. The first and third hold `ctx` and arity.
        #[unsafe(naked)]
        #[no_mangle]
        pub unsafe extern "C" fn $name() {
            // HDR_FUN is [header, FunEntry pointer, captures...]. The header's
            // arity includes the descriptor word. Only copy into inline x slots.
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
                "jne 4f",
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
                "lea r9, [rdi + rdx * 8 + {xregs}]",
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
                primary_mask = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                subtag_mask = const local_fun_layout::SUBTAG_MASK,
                fun = const local_fun_layout::SUBTAG,
                arity_shift = const local_fun_layout::ARITY_SHIFT,
                entry = const local_fun_layout::ENTRY,
                arity = const core::mem::offset_of!(crate::term::FunEntry, arity),
                code = const core::mem::offset_of!(crate::term::FunEntry, code),
                free = const local_fun_layout::CAPTURES,
                xregs = const abi::CTX_OFF_X_REGS,
                limit = const abi::CTX_X_REG_COUNT,
                slow = sym apply_fun_on_os,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "and x9, x1, #{primary_mask}",
                "cmp x9, #{boxed}",
                "b.ne 4f",
                "ldur x9, [x1, #-{boxed}]",
                "and x10, x9, #{subtag_mask}",
                "cmp x10, #{fun}",
                "b.ne 4f",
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
                "add x11, x0, #{xregs}",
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
                primary_mask = const abi::TAG_PRIMARY_MASK,
                boxed = const abi::TAG_PRIMARY_BOXED,
                subtag_mask = const local_fun_layout::SUBTAG_MASK,
                fun = const local_fun_layout::SUBTAG,
                arity_shift = const local_fun_layout::ARITY_SHIFT,
                entry = const local_fun_layout::ENTRY,
                free = const local_fun_layout::CAPTURES,
                arity = const core::mem::offset_of!(crate::term::FunEntry, arity),
                code = const core::mem::offset_of!(crate::term::FunEntry, code),
                xregs = const abi::CTX_OFF_X_REGS,
                limit = const abi::CTX_X_REG_COUNT,
                slow = sym apply_fun_on_os,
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
                "pop r11",
                "mov [r15 + {spc}], r11",
                "mov [r15 + {ssp}], rsp",
                "mov [r15 + {heap}], r13",
                "mov [r15 + {reds}], r14",
                "mov rsp, [r15 + {os_sp}]",
                "and rsp, -16",
                "call {helper}",
                "jmp {resume}",
                spc = const abi::CTX_OFF_SAVED_PC,
                ssp = const abi::CTX_OFF_SAVED_SP,
                heap = const abi::CTX_OFF_HEAP_TOP,
                reds = const abi::CTX_OFF_REDS_LEFT,
                os_sp = const abi::CTX_OFF_SCHED_OS_SP,
                helper = sym $helper,
                resume = sym return_to_compiled,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "str x30, [x28, #{spc}]",
                "mov x9, sp",
                "str x9, [x28, #{ssp}]",
                "str x26, [x28, #{heap}]",
                "str x27, [x28, #{reds}]",
                "ldr x9, [x28, #{os_sp}]",
                "mov sp, x9",
                "bl {helper}",
                "b {resume}",
                spc = const abi::CTX_OFF_SAVED_PC,
                ssp = const abi::CTX_OFF_SAVED_SP,
                heap = const abi::CTX_OFF_HEAP_TOP,
                reds = const abi::CTX_OFF_REDS_LEFT,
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
                grow = sym crate::exports::beamrt_grow_stack,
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
                grow = sym crate::exports::beamrt_grow_stack,
            );
        }
    };
}
beamc_core::native_thunks!(compiled_thunks);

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
    use super::*;
    use std::sync::atomic::Ordering;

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
        let hs: Vec<_> = (0..THREADS)
            .map(|t| {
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
                        std::thread::yield_now();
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

        // 4. Existing TUPLE_2_HEADER fast rejection preserved.
        let tuple2_b: [u64; 3] = [cmp_lay::TUPLE_2_HEADER, Eterm::ERROR.0, Eterm::small(1).0];
        let tuple3: [u64; 4] = [cmp_lay::TUPLE_3_HEADER, Eterm::OK.0, Eterm::small(1).0, Eterm::small(2).0];
        assert_eq!(cmp_fast(t_tup2, Eterm::make_boxed(tuple2_b.as_ptr())), 1);
        assert_eq!(cmp_fast(t_tup2, Eterm::make_boxed(tuple3.as_ptr())), 1);
    }
}
