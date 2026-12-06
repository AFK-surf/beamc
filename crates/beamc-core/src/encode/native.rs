//! Lower process-stack runtime calls onto the ordinary call encoder. This
//! reuses its local branch fixups and return-address safepoint bookkeeping.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::{NativeThunk, A64_GROW_FRAME, A64_GROW_LINK, X86_GROW_FRAME};
use crate::mach::{MachOp, RtSym, NO_SAFEPOINT};

use super::{enc_err, patch_u32, FuncFixup, RelocKind, Relocation};
use crate::CompileError;

pub(super) mod cold_copies;
pub(super) mod setup;
pub(super) mod switch_stubs;
pub(super) mod x64_outline;
pub(super) mod x64_setup;
pub(super) mod x86_relax;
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
    (&mut $p:ident.e, $st:expr, $f:expr, $prim_base:expr, $emit:ident, aarch64_grow_stack, $before:expr) => {{
        let cold_start = $crate::mach::find_cold_start(
            &$f.ops,
            $crate::mach::A64_REGS.rets[0],
            false,
        );
        let mut tbz_fixups = Vec::new();
        let mut sw_relocs = Vec::new();
        let mut offsets = {
            let mut before = $before;
            $crate::encode::native::emit_compact_ops!(
                @emit &mut $p.e, &mut sw_relocs, $st, $f, $prim_base, $emit, aarch64_grow_stack,
                |e: &mut $crate::encode::aarch64::A64Emitter,
                 st: &mut $crate::encode::aarch64::OpsState,
                 ops: &[$crate::mach::MachOp], i: usize| {
                    let consumed = before(e, st, ops, i);
                    if consumed == 0 {
                        $crate::encode::native::a64_pairs::emit_pair(
                            e,
                            st,
                            &mut tbz_fixups,
                            &ops[i..],
                            i >= cold_start,
                        )
                    } else {
                        consumed
                    }
                }
            )
        };
        $p.relocs.extend(sw_relocs);
        // The proof emitter uses emit_op directly. Native functions can grow
        // here before their label fixups and jump tables are patched, and
        // native TBZ/TBNZ (±32 KiB) branches are relaxed or patched here.
        if !($st).bad
            && (!tbz_fixups.is_empty()
                || $p.e.buf.len() >= $crate::encode::native::a64_relax::SHORT_REACH as usize)
        {
            $crate::encode::native::a64_relax::relax_with_tbz(
                &mut $p.e.buf,
                $st,
                &tbz_fixups,
                &mut offsets,
                &mut $p.relocs,
                &mut $p.prim_fixups,
                FIX_B26,
            )?;
        }
        offsets
    }};
    (&mut $p:ident.e, $sw_relocs:expr, $st:expr, $f:expr, $prim_base:expr, $emit:ident, $grow:ident $(, $before:expr)?) => {{
        $crate::encode::native::emit_compact_ops!(@emit &mut $p.e, $sw_relocs, $st, $f, $prim_base, $emit, $grow $(, $before)?)
    }};
    (@emit $e:expr, $relocs:expr, $st:expr, $f:expr, $prim_base:expr, $emit:ident, $grow:ident $(, $before:expr)?) => {{
        use $crate::encode::native::{runtime_call, $grow};

        let ops = &$f.ops;
        let tables = &$f.jump_tables;
        let mut table_offsets = Vec::with_capacity(tables.len());
        let mut i = 0;
        while i < ops.len() {
            $(
                let consumed = ($before)($e, $st, ops, i);
                if consumed != 0 {
                    i += consumed;
                    continue;
                }
            )?
            match ops[i] {
                MachOp::Label(label)
                    if tables.get(table_offsets.len()).is_some_and(|table| table.dispatch == label) =>
                {
                    $emit($e, $st, ops, i, $prim_base);
                    i += 1;
                    let Some(MachOp::TailJmpInd { reg }) = ops.get(i) else {
                        return Err(enc_err("jump table is missing its indirect dispatch"));
                    };
                    let table = &tables[table_offsets.len()];
                    table_offsets.push(emit_switch_table($e, $relocs, *reg, table));
                    i += 1;
                    if matches!(ops.get(i), Some(MachOp::Trap)) {
                        i += 1;
                    }
                }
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
        table_offsets
    }};
}
pub(super) use emit_compact_ops;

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
