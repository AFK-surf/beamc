//! Per-process isolated execution context (`ProcessCtx`) with compile-time ABI offset checks.

use beamc_core::abi;
use core::mem::offset_of;

#[repr(C)]
pub struct ProcessCtx {
    pub heap_top: *mut u64,
    pub heap_limit: *mut u64,
    pub stack_limit: *mut u64,
    pub sched_os_sp: *mut u8,
    pub reds_left: i64,
    pub pid: u64,
    pub exc_class: u64,
    pub exc_reason: u64,
    pub exc_trace: u64,
    pub catch_sp: *mut u8,
    pub saved_pc: usize,
    pub saved_sp: usize,
    pub scheduler_ptr: *mut u8,
    pub x_regs: [u64; abi::CTX_X_REG_COUNT],
}

// Compile-time verification that `ProcessCtx` matches `beamc_core::abi` byte-for-byte.
const _: () = {
    assert!(offset_of!(ProcessCtx, heap_top) == abi::CTX_OFF_HEAP_TOP as usize);
    assert!(offset_of!(ProcessCtx, heap_limit) == abi::CTX_OFF_HEAP_LIMIT as usize);
    assert!(offset_of!(ProcessCtx, stack_limit) == abi::CTX_OFF_STACK_LIMIT as usize);
    assert!(offset_of!(ProcessCtx, sched_os_sp) == abi::CTX_OFF_SCHED_OS_SP as usize);
    assert!(offset_of!(ProcessCtx, reds_left) == abi::CTX_OFF_REDS_LEFT as usize);
    assert!(offset_of!(ProcessCtx, pid) == abi::CTX_OFF_PID as usize);
    assert!(offset_of!(ProcessCtx, exc_class) == abi::CTX_OFF_EXC_CLASS as usize);
    assert!(offset_of!(ProcessCtx, exc_reason) == abi::CTX_OFF_EXC_REASON as usize);
    assert!(offset_of!(ProcessCtx, exc_trace) == abi::CTX_OFF_EXC_TRACE as usize);
    assert!(offset_of!(ProcessCtx, catch_sp) == abi::CTX_OFF_CATCH_SP as usize);
    assert!(offset_of!(ProcessCtx, saved_pc) == abi::CTX_OFF_SAVED_PC as usize);
    assert!(offset_of!(ProcessCtx, saved_sp) == abi::CTX_OFF_SAVED_SP as usize);
    assert!(offset_of!(ProcessCtx, scheduler_ptr) == abi::CTX_OFF_SCHEDULER_PTR as usize);
    assert!(offset_of!(ProcessCtx, x_regs) == abi::CTX_OFF_X_REGS as usize);
    assert!(core::mem::size_of::<ProcessCtx>() == abi::CTX_SIZE_BYTES);
};
