//! Lowering of runtime calls onto reserved `CallFunc` ids (the process-stack thunks). Kept out
//! of `encode::native` so the encode validator's extraction (`--slice verify`) gets these
//! definitions instead of opaque constants.

use crate::abi_names::native_thunk::{NativeThunk, X86_GROW_FRAME};
use crate::mach::{MachOp, RtSym, NO_SAFEPOINT};

fn thunk_call(sym: NativeThunk, safepoint: u32) -> MachOp {
    MachOp::CallFunc {
        func: sym.func_id(),
        safepoint,
    }
}

pub(super) fn runtime_call(sym: RtSym, safepoint: u32) -> MachOp {
    thunk_call(NativeThunk::from_rt(sym), safepoint)
}

pub(super) fn x86_grow_stack(frame: u32) -> [MachOp; 2] {
    [
        MachOp::MovRI { dst: X86_GROW_FRAME, imm: u64::from(frame) },
        thunk_call(NativeThunk::GrowStack, NO_SAFEPOINT),
    ]
}
