//! Cross-crate symbols and register operands for compiled runtime calls.

/// Enumerates the compact BEAM-stack entry symbols and their runtime helpers.
#[macro_export]
macro_rules! native_thunks {
    ($define:ident) => {
        $define! {
            GrowStack => beamrt_grow_stack_thunk;
            Yield => beamrt_yield_thunk, exports::beamrt_yield;
            GcAlloc => beamrt_gc_alloc_thunk, exports::beamrt_gc_alloc;
            Raise => beamrt_raise_thunk, exports::beamrt_raise;
            ApplyMfa => beamrt_apply_mfa_thunk, bif_fast::apply_mfa;
            Send => beamrt_send_thunk, exports::beamrt_send;
            RecvPeek => beamrt_recv_peek_thunk, exports::beamrt_recv_peek;
            RecvWait => beamrt_recv_wait_thunk, exports::beamrt_recv_wait;
            RecvRemove => beamrt_recv_remove_thunk, exports::beamrt_recv_remove;
            BifAdd => beamrt_bif_add_thunk, exports::beamrt_bif_add;
            BifSub => beamrt_bif_sub_thunk, exports::beamrt_bif_sub;
            BifMul => beamrt_bif_mul_thunk, exports::beamrt_bif_mul;
            BifDiv => beamrt_bif_int_div_thunk, exports::beamrt_bif_int_div;
            BifRem => beamrt_bif_rem_thunk, exports::beamrt_bif_rem;
            BifCmp => beamrt_bif_cmp_thunk, exports::beamrt_bif_cmp;
            ApplyFun => beamrt_apply_fun_thunk, exports::beamrt_apply_fun;
            MakeFun => beamrt_make_fun_thunk, exports::beamrt_make_fun;
            Prim => beamrt_prim_thunk, prim::beamrt_prim;
            BsStartMatch => beamrt_bs_start_match_thunk, exports::beamrt_bs_start_match;
            BsMatch => beamrt_bs_match_thunk, exports::beamrt_bs_match;
        }
    };
}

/// Frame size in the x86-64 prologue's scratch register.
pub const X86_GROW_FRAME: u8 = 10;
/// Frame size and incoming link register in available AArch64 prologue scratch registers.
pub const A64_GROW_FRAME: u8 = 9;
pub const A64_GROW_LINK: u8 = 10;
