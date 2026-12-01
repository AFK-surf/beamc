//! Lower process-stack runtime calls onto the ordinary call encoder. This
//! reuses its local branch fixups and return-address safepoint bookkeeping.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::{NativeThunk, A64_GROW_FRAME, A64_GROW_LINK, X86_GROW_FRAME};
use crate::mach::{MachOp, RtSym, NO_SAFEPOINT};

use super::{FuncFixup, RelocKind, Relocation};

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

pub(super) fn aarch64_grow_stack(frame: u32) -> [MachOp; 3] {
    [
        MachOp::MovRR { dst: A64_GROW_LINK, src: 30 },
        MachOp::MovRI { dst: A64_GROW_FRAME, imm: u64::from(frame) },
        thunk_call(NativeThunk::GrowStack, NO_SAFEPOINT),
    ]
}

// Ordinary operations retain the original slice and its lookahead for
// AArch64 move fusion. Only the lowered call itself needs temporary storage.
macro_rules! emit_compact_ops {
    ($e:expr, $st:expr, $ops:expr, $prim_base:expr, $emit:ident, $grow:ident) => {{
        use $crate::encode::native::{runtime_call, $grow};

        let ops = $ops;
        let mut i = 0;
        while i < ops.len() {
            match ops[i] {
                MachOp::CallRt { sym, safepoint } => {
                    $emit($e, $st, &[runtime_call(sym, safepoint)], 0, $prim_base);
                    i += 1;
                }
                MachOp::GrowStack { frame } => {
                    let expanded = $grow(frame);
                    let mut j = 0;
                    while j < expanded.len() {
                        j += $emit($e, $st, &expanded, j, $prim_base);
                    }
                    i += 1;
                }
                _ => i += $emit($e, $st, ops, i, $prim_base),
            }
        }
    }};
}
pub(super) use emit_compact_ops;

pub(super) fn collect_fixups(
    fixups: Vec<FuncFixup>,
    local: &mut Vec<FuncFixup>,
    relocs: &mut Vec<Relocation>,
    kind: RelocKind,
    addend: i64,
) {
    for fixup in fixups {
        if let Some(symbol) = NativeThunk::func_symbol(fixup.func) {
            relocs.push(Relocation {
                offset: fixup.pos,
                symbol: String::from(symbol),
                kind,
                addend,
            });
        } else {
            local.push(fixup);
        }
    }
}
