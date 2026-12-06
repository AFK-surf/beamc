//! Lower process-stack runtime calls onto the ordinary call encoder. This
//! reuses its local branch fixups and return-address safepoint bookkeeping.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::{NativeThunk, X86_GROW_FRAME};
use crate::mach::{MachOp, RtSym, NO_SAFEPOINT};

use super::{enc_err, patch_u32, FuncFixup, RelocKind, Relocation};
use crate::CompileError;

pub(super) mod cold_copies;
pub(super) mod setup;
pub(super) mod switch_stubs;
pub(super) mod x64_outline;
pub(super) mod x64_setup;
pub(super) mod x86_relax;
pub(super) mod a64_outline;
pub(super) mod a64_pairs;
pub(super) mod a64_setup;
pub(super) mod a64_relax;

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

/// Identify hot-section ops inside a backedge loop or self-recursive function so outliners avoid
/// call-outlining hot loops. Returns `(in_loop_per_op, has_hot_loop)`.
pub(in crate::encode) fn compute_loop_ops(
    ops: &[MachOp],
    jump_tables: &[crate::mach::JumpTable],
    num_labels: u32,
    cold_start: usize,
    fi: usize,
) -> (Vec<bool>, bool) {
    let n = ops.len();
    let hot_end = cold_start.min(n);
    let mut self_rec = false;
    let mut label_idx = alloc::vec![u32::MAX; num_labels as usize];
    let mut i = 0;
    while i < hot_end {
        match ops[i] {
            MachOp::Label(l) => {
                if (l as usize) < label_idx.len() {
                    label_idx[l as usize] = i as u32;
                }
            }
            MachOp::CallFunc { func, .. } | MachOp::TailJmpFunc { func } => {
                if func as usize == fi {
                    self_rec = true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    let mut in_loop = alloc::vec![false; n];
    if self_rec {
        i = 0;
        while i < hot_end {
            in_loop[i] = true;
            i += 1;
        }
        return (in_loop, true);
    }
    let mut has_hot_loop = false;
    let mut diff = alloc::vec![0i32; n + 1];
    i = 0;
    while i < hot_end {
        let target = match ops[i] {
            MachOp::Jmp { label } | MachOp::Jcc { label, .. } => label,
            _ => {
                i += 1;
                continue;
            }
        };
        if (target as usize) < label_idx.len() {
            let lpos = label_idx[target as usize] as usize;
            if lpos <= i {
                has_hot_loop = true;
                diff[lpos] += 1;
                diff[i + 1] -= 1;
            }
        }
        i += 1;
    }
    // Include hot backedges dispatched through Dense / BSearch / Value jump tables.
    let mut ti = 0;
    while ti < jump_tables.len() {
        let table = &jump_tables[ti];
        let d_idx = table.dispatch as usize;
        if d_idx < label_idx.len() {
            let dpos = label_idx[d_idx];
            if dpos != u32::MAX {
                let dpos_u = dpos as usize;
                let mut ei = 0;
                while ei < table.targets.len() {
                    let t_idx = table.targets[ei] as usize;
                    if t_idx < label_idx.len() {
                        let tpos = label_idx[t_idx];
                        if tpos != u32::MAX && (tpos as usize) <= dpos_u {
                            has_hot_loop = true;
                            diff[tpos as usize] += 1;
                            diff[dpos_u + 1] -= 1;
                        }
                    }
                    ei += 1;
                }
            }
        }
        ti += 1;
    }
    let mut depth = 0i32;
    i = 0;
    while i < hot_end {
        depth += diff[i];
        in_loop[i] = depth > 0;
        i += 1;
    }
    (in_loop, has_hot_loop)
}

// Give each dispatch a local, signed, table-relative displacement. The text
// can move as a unit without either object or dynamic relocations.
pub(super) fn patch_jump_tables(
    text: &mut [u8],
    offsets: &[u32],
    tables: &[crate::mach::JumpTable],
    labels: &[u32],
    is_a64: bool,
) -> Result<(), CompileError> {
    if offsets.len() != tables.len() {
        return Err(enc_err("jump table is missing its dispatch label"));
    }
    for (&base, table) in offsets.iter().zip(tables) {
        match table.kind {
            crate::mach::SwitchTableKind::Dense => {
                patch_jump_table(text, base, &table.targets, labels)?;
            }
            _ if is_a64 => {
                switch_stubs::patch_a64_table(text, base, table, labels)?;
            }
            _ => {
                switch_stubs::patch_x64_table(text, base, table, labels)?;
            }
        }
    }
    Ok(())
}

fn patch_jump_table(text: &mut [u8], base: u32, targets: &[u32], labels: &[u32]) -> Result<(), CompileError> {
    for (i, &label) in targets.iter().enumerate() {
        let target = labels.get(label as usize).copied().unwrap_or(u32::MAX);
        if target == u32::MAX {
            return Err(enc_err("jump table has an undefined target"));
        }
        let delta = i32::try_from(i64::from(target) - i64::from(base))
            .map_err(|_| enc_err("jump table target is out of range"))?;
        patch_u32(text, base as usize + 4 * i, delta as u32);
    }
    Ok(())
}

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
