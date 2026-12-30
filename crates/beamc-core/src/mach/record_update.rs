//! Copy and update tuples on the process heap.

use super::super::*;
use super::{boxed_word_offset, call_scratch, check_heap, emit_prim_slow};
use crate::abi::TAG_PRIMARY_MASK;

const MAX_UNROLLED_ARITY: u32 = 8;
const MAX_LOOP_ARITY: u32 = 256;

fn record_update_types(types: &[ValType], dst: ValId, args: &[ValId]) -> bool {
    types[dst.0 as usize] == ValType::Term && all_type(types, args, ValType::Term)
}

pub(super) fn select(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    let PrimOp::UpdateRecord { size, idxs, .. } = op else {
        return Ok(false);
    };
    if s.no_tables {
        return Ok(false);
    }
    let size = *size;
    if size == 0
        || size > MAX_LOOP_ARITY
        || idxs.is_empty()
        || dsts.len() != 1
        || args.len() != idxs.len() + 1
        || !indices_in_bounds(idxs, size)
    {
        return Ok(false);
    }
    require(
        record_update_types(&s.f.val_types, dsts[0], args),
        "UpdateRecord requires Term operands and result",
    )?;

    let use_loop = size > MAX_UNROLLED_ARITY;
    let loop_regs = if use_loop {
        let Ok(dst_ptr) = call_scratch(s, args, &[]) else {
            return Ok(false);
        };
        let Ok(cnt) = call_scratch(s, args, &[dst_ptr]) else {
            return Ok(false);
        };
        Some((dst_ptr, cnt))
    } else {
        None
    };

    let slow = new_label(s);
    let done = new_label(s);
    let tmp = s.ri.s0;
    let source_tmp = s.ri.s1;
    let heap = s.ri.heap;
    let words = size as i32 + 1;
    check_heap(s, tmp, source_tmp, words, slow);
    let source = get(s, args[0], source_tmp)?;
    tag_check(
        s,
        source,
        tmp,
        TAG_PRIMARY_MASK as i32,
        TAG_PRIMARY_BOXED as i32,
        slow,
    );
    emit(
        s,
        MachOp::Load {
            dst: tmp,
            base: source,
            off: boxed_word_offset(0),
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: tmp,
            imm: make_header(HDR_TUPLE, u64::from(size)) as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: slow,
        },
    );
    emit(
        s,
        MachOp::Store {
            src: tmp,
            base: heap,
            off: 0,
        },
    );

    if let Some((dst_ptr, cnt)) = loop_regs {
        // Compact 6-op copy loop for medium/large records (9..=256 fields), then overwrite
        // only the updated fields in source order.
        let copy_loop = new_label(s);
        emit(
            s,
            MachOp::Lea {
                dst: source_tmp,
                base: source,
                off: boxed_word_offset(1),
            },
        );
        emit(
            s,
            MachOp::Lea {
                dst: dst_ptr,
                base: heap,
                off: 8,
            },
        );
        emit(
            s,
            MachOp::MovRI {
                dst: cnt,
                imm: u64::from(size),
            },
        );
        emit(s, MachOp::Label(copy_loop));
        emit(
            s,
            MachOp::Load {
                dst: tmp,
                base: source_tmp,
                off: 0,
            },
        );
        emit(
            s,
            MachOp::Store {
                src: tmp,
                base: dst_ptr,
                off: 0,
            },
        );
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Add,
                dst: source_tmp,
                imm: 8,
            },
        );
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Add,
                dst: dst_ptr,
                imm: 8,
            },
        );
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::Sub,
                dst: cnt,
                imm: 1,
            },
        );
        emit(s, MachOp::CmpRI { a: cnt, imm: 0 });
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Ne,
                label: copy_loop,
            },
        );

        emit_record_fields(s, idxs, args, None)?;
    } else {
        emit_record_fields(s, idxs, args, Some((size, source)))?;
    }

    emit(
        s,
        MachOp::Lea {
            dst: tmp,
            base: heap,
            off: TAG_PRIMARY_BOXED as i32,
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::Add,
            dst: heap,
            imm: words * 8,
        },
    );
    put(s, dsts[0], tmp)?;
    emit_prim_slow(s, dsts, op, args, fail, slow, done)?;
    Ok(true)
}

fn indices_in_bounds(indices: &[u32], size: u32) -> bool {
    let mut i = 0;
    while i < indices.len() && indices[i] < size {
        i += 1;
    }
    i == indices.len()
}

fn last_update(idxs: &[u32], index: u32) -> Option<usize> {
    let mut i = idxs.len();
    while i > 0 && idxs[i - 1] != index {
        i -= 1;
    }
    if i == 0 { None } else { Some(i - 1) }
}

#[derive(Clone, Copy)]
struct RecordRegisters<'a> {
    locs: &'a [Option<PhysLoc>],
    skip_def: &'a [bool],
    consts: &'a [Option<u64>],
    heap: u8,
    scratch: u8,
    sp: u8,
}

fn emit_record_fields(
    s: &mut Sel,
    indices: &[u32],
    args: &[ValId],
    copy: Option<(u32, u8)>,
) -> Result<(), CompileError> {
    let registers = RecordRegisters {
        locs: &s.locs,
        skip_def: &s.plan.skip_def,
        consts: &s.plan.consts,
        heap: s.ri.heap,
        scratch: s.ri.s0,
        sp: s.ri.sp,
    };
    let ops = if s.in_cold { &mut s.cold } else { &mut s.ops };
    emit_record_fields_into(ops, registers, indices, args, copy)
}

fn emit_record_fields_into(
    ops: &mut Vec<MachOp>,
    registers: RecordRegisters<'_>,
    indices: &[u32],
    args: &[ValId],
    copy: Option<(u32, u8)>,
) -> Result<(), CompileError> {
    let count = match copy {
        Some((size, _)) => size as usize,
        None => indices.len(),
    };
    let mut pos = 0;
    let mut failure = None;
    while pos < count {
        if let Err(error) = emit_record_field(ops, registers, indices, args, copy, pos) {
            failure = Some(error);
            break;
        }
        pos += 1;
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn emit_record_field(
    ops: &mut Vec<MachOp>,
    registers: RecordRegisters<'_>,
    indices: &[u32],
    args: &[ValId],
    copy: Option<(u32, u8)>,
    pos: usize,
) -> Result<(), CompileError> {
    if let Some((_, source)) = copy {
        let word = pos + 1;
        let value = match last_update(indices, pos as u32) {
            Some(update) => record_value(ops, registers, args[update + 1])?,
            None => {
                ops.push(MachOp::Load {
                    dst: registers.scratch, base: source, off: boxed_word_offset(word),
                });
                registers.scratch
            }
        };
        ops.push(MachOp::Store { src: value, base: registers.heap, off: word as i32 * 8 });
        return Ok(());
    }
    let index = indices[pos];
    // The runtime applies repeated updates in source order; keep only the last write.
    if last_update(indices, index) == Some(pos) {
        let value = record_value(ops, registers, args[pos + 1])?;
        ops.push(MachOp::Store { src: value, base: registers.heap, off: (index as i32 + 1) * 8 });
    }
    Ok(())
}

fn record_value(
    ops: &mut Vec<MachOp>,
    registers: RecordRegisters<'_>,
    value: ValId,
) -> Result<u8, CompileError> {
    get_into_ops(
        ops, registers.locs, registers.skip_def, registers.consts, value, registers.scratch,
        (registers.sp, registers.scratch),
    )
}
