//! Lower process-stack runtime calls onto the ordinary call encoder. This
//! reuses its local branch fixups and return-address safepoint bookkeeping.

use alloc::borrow::Cow;
use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::{A64_GROW_FRAME, A64_GROW_LINK, X86_GROW_FRAME};
use crate::mach::{MachOp, RtSym, NO_SAFEPOINT};
use crate::{native_thunks, Target};

use super::{FuncFixup, RelocKind, Relocation};

macro_rules! thunk_symbols {
    ($grow:ident => $grow_name:ident; $($rt:ident => $name:ident, $module:ident::$helper:ident;)*) => {
        const SYMBOLS: [&str; RtSym::BsMatch as usize + 1] = {
            let mut names = [""; RtSym::BsMatch as usize + 1];
            names[RtSym::$grow as usize] = stringify!($grow_name);
            $( names[RtSym::$rt as usize] = stringify!($name); )*
            names
        };
    };
}
native_thunks!(thunk_symbols);

const _: () = {
    let mut i = 0;
    while i < SYMBOLS.len() {
        assert!(!SYMBOLS[i].is_empty());
        i += 1;
    }
};

// These ids only live between this lowering and relocation collection. The
// compact calls never enter the compiled program's internal function fixups.
const FIRST_NATIVE: u32 = u32::MAX - (SYMBOLS.len() as u32 - 1);

fn thunk_call(sym: RtSym, safepoint: u32) -> MachOp {
    MachOp::CallFunc {
        func: FIRST_NATIVE + sym as u32,
        safepoint,
    }
}

pub(super) fn compact_calls(ops: &[MachOp], target: Target) -> Cow<'_, [MachOp]> {
    let mut start = 0;
    while start < ops.len() && !matches!(ops[start], MachOp::CallRt { .. } | MachOp::GrowStack { .. }) {
        start += 1;
    }
    if start == ops.len() {
        return Cow::Borrowed(ops);
    }
    let mut lowered = Vec::with_capacity(ops.len());
    lowered.extend_from_slice(&ops[..start]);
    for op in &ops[start..] {
        match *op {
            MachOp::CallRt { sym, safepoint } => lowered.push(thunk_call(sym, safepoint)),
            MachOp::GrowStack { frame } => {
                let dst = if target == Target::LinuxX86_64 {
                    X86_GROW_FRAME
                } else {
                    lowered.push(MachOp::MovRR {
                        dst: A64_GROW_LINK,
                        src: 30,
                    });
                    A64_GROW_FRAME
                };
                lowered.push(MachOp::MovRI { dst, imm: u64::from(frame) });
                lowered.push(thunk_call(RtSym::GrowStack, NO_SAFEPOINT));
            }
            _ => lowered.push(op.clone()),
        }
    }
    Cow::Owned(lowered)
}

pub(super) fn collect_fixups(
    fixups: Vec<FuncFixup>,
    local: &mut Vec<FuncFixup>,
    relocs: &mut Vec<Relocation>,
    kind: RelocKind,
    addend: i64,
) {
    for fixup in fixups {
        if fixup.func >= FIRST_NATIVE {
            relocs.push(Relocation {
                offset: fixup.pos,
                symbol: String::from(SYMBOLS[(fixup.func - FIRST_NATIVE) as usize]),
                kind,
                addend,
            });
        } else {
            local.push(fixup);
        }
    }
}
