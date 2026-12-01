//! Bounds-checked skips and slices of heap match contexts.

use super::*;
use super::hot_path::{
    boxed_word_offset, call_scratch, check_heap, emit_prim_slow, finish_sub_binary, heap_bs_context,
    write_sub_binary,
};
use crate::abi::{IMMED2_SHIFT, TAG_ATOM, TAG_IMMED2_MASK, TAG_PRIMARY_MASK};
use crate::abi_names::term_layout::{MATCH_CTX_FLAG, MATCH_CTX_FLAG_BIT, SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE, SUB_BIN_WORDS};
use crate::ssa::BsKind;

// `beamrt::binary::sub_of` copies aligned slices up to 64 bytes.
const SMALL_COPY_BITS: i32 = 64 * 8;

#[derive(Clone, Copy)]
enum Size {
    Bits(i32),
    All(u32),
}

fn segment_size(s: &Sel, op: &PrimOp, args: &[ValId], kind: BsKind, unit: u32) -> Option<Size> {
    let bits = bs_const_bits(&s.plan.consts, op, args);
    if let Ok(bits) = i32::try_from(bits) {
        return Some(Size::Bits(bits));
    }
    let size = s.plan.consts[args[1].0 as usize]?;
    let unit = unit.max(1);
    if kind == BsKind::Binary
        && unit.is_power_of_two()
        && unit <= 256
        && size & TAG_IMMED2_MASK == TAG_ATOM
        && s.prog.atom_table.get((size >> IMMED2_SHIFT) as usize).is_some_and(|name| name == "all")
    {
        Some(Size::All(unit))
    } else {
        None
    }
}

/// Resume a context in place, or allocate one from a validated bitstring.
pub(super) fn start(s: &mut Sel, dst: ValId, args: &[ValId], slow: u32) -> Result<(), CompileError> {
    let bin = get(s, args[0], s.ri.s1)?;
    let temp = s.ri.s0;
    let size = call_scratch(s, args, &[])?;
    let pos = call_scratch(s, args, &[size])?;
    let origin = call_scratch(s, args, &[size, pos])?;
    tag_check(s, bin, temp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: HDR_SUBTAG_MASK as i32 });

    let sub = new_label(s);
    let refc = new_label(s);
    let allocate = new_label(s);
    let init = new_label(s);
    let reuse = new_label(s);
    let have_ctx = new_label(s);
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_SUB_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: sub });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: refc });
    emit(s, MachOp::Load { dst: size, base: bin, off: boxed_word_offset(1) });
    emit(s, MachOp::Jmp { label: init });
    emit(s, MachOp::Label(refc));
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_REFC_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Load { dst: size, base: bin, off: boxed_word_offset(1) });
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: size, amt: 3 });
    emit(s, MachOp::Label(init));
    emit(s, MachOp::MovRI { dst: pos, imm: MATCH_CTX_FLAG });
    emit(s, MachOp::MovRR { dst: origin, src: bin });
    emit(s, MachOp::Jmp { label: allocate });

    emit(s, MachOp::Label(sub));
    emit(s, MachOp::Load { dst: pos, base: bin, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::MovRR { dst: temp, src: pos });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: temp, amt: MATCH_CTX_FLAG_BIT });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 1 });
    emit(s, MachOp::CmpRI { a: temp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: reuse });
    emit(s, MachOp::MovRI { dst: temp, imm: MATCH_CTX_FLAG });
    emit(s, MachOp::AluRR { op: AluOp::Or, dst: pos, src: temp });
    emit(s, MachOp::Load { dst: origin, base: bin, off: boxed_word_offset(SUB_BIN_ORIG) });
    emit(s, MachOp::Load { dst: size, base: bin, off: boxed_word_offset(SUB_BIN_SIZE) });

    emit(s, MachOp::Label(allocate));
    // The origin and size remain in their own registers. S1 may be replaced
    // here because any spilled input is reloaded from its slot on the slow path.
    check_heap(s, temp, s.ri.s1, SUB_BIN_WORDS as i32, slow);
    write_sub_binary(s, temp, origin, pos, size);
    finish_sub_binary(s, temp, dst)?;
    emit(s, MachOp::Jmp { label: have_ctx });
    emit(s, MachOp::Label(reuse));
    put(s, dst, bin)?;
    emit(s, MachOp::Label(have_ctx));
    Ok(())
}

pub(super) fn select(
    s: &mut Sel,
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<bool, CompileError> {
    let (size, skip, advance) = match op {
        PrimOp::BsSkip { kind: kind @ (BsKind::Binary | BsKind::Integer), unit, .. }
            if args.len() == 2 && dsts.is_empty() =>
        {
            (segment_size(s, op, args, *kind, *unit), true, true)
        }
        PrimOp::BsGet { kind: BsKind::Binary, unit, .. }
            if args.len() == 2 && dsts.len() == 1 =>
        {
            (segment_size(s, op, args, BsKind::Binary, *unit), false, true)
        }
        PrimOp::BsGetTail if args.len() == 1 && dsts.len() == 1 => (Some(Size::All(1)), false, false),
        _ => return Ok(false),
    };
    let Some(size) = size else { return Ok(false) };
    // Small aligned results take the runtime's copying path. Leave those
    // constant-size sites unchanged rather than emitting an unlikely slice.
    if !skip && matches!(size, Size::Bits(bits) if bits <= SMALL_COPY_BITS && bits % 8 == 0) {
        return Ok(false);
    }
    let slow = new_label(s);
    let done = new_label(s);
    let ctx = heap_bs_context(s, args[0], slow)?;
    let remaining = s.ri.s0;
    let count = call_scratch(s, args, &[])?;
    emit(s, MachOp::Load { dst: remaining, base: ctx, off: boxed_word_offset(SUB_BIN_SIZE) });
    match size {
        Size::Bits(bits) => {
            emit(s, MachOp::CmpRI { a: remaining, imm: bits });
            emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
            emit(s, MachOp::MovRI { dst: count, imm: bits as u64 });
        }
        Size::All(unit) => {
            if unit > 1 {
                emit(s, MachOp::MovRR { dst: count, src: remaining });
                emit(s, MachOp::AluRI { op: AluOp::And, dst: count, imm: (unit - 1) as i32 });
                emit(s, MachOp::CmpRI { a: count, imm: 0 });
                emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
            }
            emit(s, MachOp::MovRR { dst: count, src: remaining });
        }
    }
    if skip {
        let pos = call_scratch(s, args, &[count])?;
        emit(s, MachOp::Load { dst: pos, base: ctx, off: boxed_word_offset(SUB_BIN_OFFSET) });
        advance_ctx(s, ctx, pos, remaining, count);
    } else {
        slice(s, ctx, count, args, advance, dsts[0], slow)?;
    }
    emit_prim_slow(s, dsts, op, args, fail, slow, done)?;
    Ok(true)
}

fn advance_ctx(s: &mut Sel, ctx: u8, pos: u8, remaining: u8, count: u8) {
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: pos, src: count });
    emit(s, MachOp::AluRR { op: AluOp::Sub, dst: remaining, src: count });
    emit(s, MachOp::Store { src: pos, base: ctx, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::Store { src: remaining, base: ctx, off: boxed_word_offset(SUB_BIN_SIZE) });
}

fn slice(
    s: &mut Sel,
    ctx: u8,
    count: u8,
    args: &[ValId],
    advance: bool,
    dst: ValId,
    slow: u32,
) -> Result<(), CompileError> {
    let temp = s.ri.s0;
    let pos = call_scratch(s, args, &[count])?;
    let origin = call_scratch(s, args, &[count, pos])?;
    check_heap(s, temp, pos, SUB_BIN_WORDS as i32, slow);
    emit(s, MachOp::Load { dst: pos, base: ctx, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::Load { dst: origin, base: ctx, off: boxed_word_offset(SUB_BIN_ORIG) });
    tag_check(s, origin, temp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);

    // A direct root needs no normalization. The generic matcher handles any
    // chained view and performs its normal small aligned copy.
    emit(s, MachOp::Load { dst: temp, base: origin, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: HDR_SUBTAG_MASK as i32 });
    let direct = new_label(s);
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: direct });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_REFC_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Label(direct));
    let shared = new_label(s);
    emit(s, MachOp::CmpRI { a: count, imm: SMALL_COPY_BITS });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: shared });
    emit(s, MachOp::MovRR { dst: temp, src: pos });
    emit(s, MachOp::AluRR { op: AluOp::Or, dst: temp, src: count });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 7 });
    emit(s, MachOp::CmpRI { a: temp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: slow });
    emit(s, MachOp::Label(shared));

    let offset = call_scratch(s, args, &[count, pos, origin])?;
    emit(s, MachOp::MovRR { dst: offset, src: pos });
    let clear = 64 - MATCH_CTX_FLAG_BIT;
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: offset, amt: clear });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: offset, amt: clear });
    write_sub_binary(s, temp, origin, offset, count);
    if advance {
        emit(s, MachOp::Load { dst: temp, base: ctx, off: boxed_word_offset(SUB_BIN_SIZE) });
        advance_ctx(s, ctx, pos, temp, count);
    }
    finish_sub_binary(s, temp, dst)
}
