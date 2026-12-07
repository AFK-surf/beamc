//! Bounds-checked skips and slices of heap match contexts.

use super::*;
use super::hot_path::{
    boxed_word_offset, call_scratch, check_heap, emit_prim_slow, finish_sub_binary, heap_bs_context,
    write_sub_binary, HeapCursor,
};
use super::match_segment::{self, Size, COPY_BITS};
use crate::abi::{SMALL_SHIFT, TAG_PRIMARY_MASK, TAG_SMALL, TAG_SMALL_MASK};
use crate::abi_names::term_layout::{
    MATCH_CTX_FLAG, MATCH_CTX_FLAG_BIT,
    SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE, SUB_BIN_WORDS,
};
use crate::ssa::BsKind;

/// Resume a context in place, or allocate one from a validated bitstring.
pub(super) fn start(
    s: &mut Sel,
    dst: ValId,
    args: &[ValId],
    slow: u32,
    done: u32,
) -> Result<(), CompileError> {
    debug_assert!(!s.in_cold);
    let bin = get(s, args[0], s.ri.s1)?;
    let temp = s.ri.s0;
    let size = call_scratch(s, args, &[])?;
    let pos = call_scratch(s, args, &[size])?;
    let origin = call_scratch(s, args, &[size, pos])?;
    tag_check(s, bin, temp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: HDR_SUBTAG_MASK as i32 });

    let not_sub = new_label(s);
    let wrap_sub = new_label(s);
    let refc = new_label(s);
    let allocate = new_label(s);
    let init = new_label(s);

    // Hot fall-through: input is already a mutable heap match context.
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_SUB_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: not_sub });
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: temp, amt: MATCH_CTX_FLAG_BIT });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 1 });
    emit(s, MachOp::CmpRI { a: temp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: wrap_sub });
    put(s, dst, bin)?;

    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(not_sub));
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

    emit(s, MachOp::Label(wrap_sub));
    emit(s, MachOp::Load { dst: pos, base: bin, off: boxed_word_offset(SUB_BIN_OFFSET) });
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
    emit(s, MachOp::Jmp { label: done });
    s.in_cold = was_cold;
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
        PrimOp::BsSkip { kind: BsKind::Binary | BsKind::Integer, .. }
            if args.len() == 2 && dsts.is_empty() =>
        {
            (Size::of(s, op, args), true, true)
        }
        PrimOp::BsGet { kind: BsKind::Binary, .. }
            if args.len() == 2 && dsts.len() == 1 =>
        {
            (Size::of(s, op, args), false, true)
        }
        PrimOp::BsGetTail if args.len() == 1 && dsts.len() == 1 => (Some(Size::Rest(1)), false, false),
        _ => return Ok(false),
    };
    let Some(size) = size else { return Ok(false) };
    // Small aligned results take the runtime's copying path. Leave those
    // constant-size sites unchanged rather than emitting an unlikely slice.
    if !skip && size.always_copies() {
        return Ok(false);
    }
    let slow = new_label(s);
    let done = new_label(s);
    super::match_read::remember_heap_context(s, args[0], false);
    let ctx = heap_bs_context(s, args[0], slow)?;
    let remaining = s.ri.s0;
    let count = call_scratch(s, args, &[])?;
    emit(s, MachOp::Load { dst: remaining, base: ctx, off: boxed_word_offset(SUB_BIN_SIZE) });
    match size {
        Size::Bits(bits) => {
            emit_const_bits(s, count, bits);
            emit(s, MachOp::CmpRR { a: remaining, b: count });
            emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
        }
        Size::Rest(unit) => {
            read_rest_count(s, count, remaining, unit, slow);
        }
        Size::Variable(unit) => {
            let tmp = call_scratch(s, args, &[count])?;
            get_into(s, args[1], count)?;
            tag_check(s, count, tmp, TAG_SMALL_MASK as i32, TAG_SMALL as i32, slow);
            emit(s, MachOp::Shift { op: ShiftOp::Sar, dst: count, amt: SMALL_SHIFT as u8 });
            let shift = log2_u64(u64::from(unit)) as u8;
            emit(s, MachOp::MovRR { dst: tmp, src: remaining });
            shift_by_unit(s, ShiftOp::Shr, tmp, shift);
            // A negative size is larger than any remaining bit count in
            // the unsigned comparison. Check before multiplying by unit.
            emit(s, MachOp::CmpRR { a: count, b: tmp });
            emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
            shift_by_unit(s, ShiftOp::Shl, count, shift);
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

fn read_rest_count(s: &mut Sel, count: u8, remaining: u8, unit: u32, slow: u32) {
    if unit <= 1 {
        emit(s, MachOp::MovRR { dst: count, src: remaining });
        return;
    }
    emit(s, MachOp::MovRR { dst: count, src: remaining });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: count, imm: (unit - 1) as i32 });
    emit(s, MachOp::CmpRI { a: count, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::MovRR { dst: count, src: remaining });
}

/// Decode the non-ASCII case for a byte-aligned heap context with direct
/// backing storage. The caller has proved one byte is available. Until all
/// checks pass, leave the context unchanged so the existing fallback can
/// produce exactly the same match failure.
pub(super) fn read_utf8_tail(
    s: &mut Sel,
    cursor: &HeapCursor,
    value: u8,
    args: &[ValId],
    slow: u32,
) -> Result<(), CompileError> {
    let HeapCursor { context, position, remaining, base, index } = *cursor;
    let count = call_scratch(s, args, &[base, position, remaining, value])?;
    let temp = call_scratch(s, args, &[base, position, remaining, value, count])?;
    let two = new_label(s);
    let three = new_label(s);
    let twice = new_label(s);
    let once = new_label(s);
    let wide = new_label(s);
    let valid = new_label(s);
    emit(s, MachOp::CmpRI { a: value, imm: 0xc2 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
    emit(s, MachOp::CmpRI { a: value, imm: 0xe0 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: two });
    emit(s, MachOp::CmpRI { a: value, imm: 0xf0 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: three });
    emit(s, MachOp::CmpRI { a: value, imm: 0xf4 });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
    utf8_prefix(s, value, count, remaining, 4, slow);
    utf8_continuation(s, value, base, index, temp, slow);
    emit(s, MachOp::Jmp { label: twice });

    emit(s, MachOp::Label(three));
    utf8_prefix(s, value, count, remaining, 3, slow);
    emit(s, MachOp::Label(twice));
    utf8_continuation(s, value, base, index, temp, slow);
    emit(s, MachOp::Jmp { label: once });

    emit(s, MachOp::Label(two));
    utf8_prefix(s, value, count, remaining, 2, slow);
    emit(s, MachOp::Label(once));
    utf8_continuation(s, value, base, index, temp, slow);
    emit(s, MachOp::CmpRI { a: count, imm: 16 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: valid });
    emit(s, MachOp::CmpRI { a: count, imm: 24 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: wide });

    // Exclude overlong encodings and surrogate code points.
    emit(s, MachOp::CmpRI { a: value, imm: 0x800 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
    emit(s, MachOp::CmpRI { a: value, imm: 0xd800 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: valid });
    emit(s, MachOp::CmpRI { a: value, imm: 0xdfff });
    emit(s, MachOp::Jcc { cond: Cond::Ule, label: slow });
    emit(s, MachOp::Jmp { label: valid });

    emit(s, MachOp::Label(wide));
    emit(s, MachOp::CmpRI { a: value, imm: 0x10000 });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
    emit(s, MachOp::CmpRI { a: value, imm: 0x10ffff });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
    emit(s, MachOp::Label(valid));
    advance_ctx(s, context, position, remaining, count);
    Ok(())
}

fn utf8_prefix(s: &mut Sel, value: u8, count: u8, remaining: u8, bytes: u8, slow: u32) {
    let bits = bytes as i32 * 8;
    emit(s, MachOp::CmpRI { a: remaining, imm: bits });
    emit(s, MachOp::Jcc { cond: Cond::Ult, label: slow });
    emit(s, MachOp::MovRI { dst: count, imm: bits as u64 });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: value, imm: 0x7f >> bytes });
}

fn utf8_continuation(s: &mut Sel, value: u8, base: u8, index: u8, temp: u8, slow: u32) {
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: index, imm: 1 });
    emit(s, MachOp::LoadIdx { dst: temp, base, index, size: 1 });
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: temp, imm: 0x80 });
    emit(s, MachOp::CmpRI { a: temp, imm: 0x3f });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: value, amt: 6 });
    emit(s, MachOp::AluRR { op: AluOp::Or, dst: value, src: temp });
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
    match_segment::direct_origin(s, origin, temp, slow);
    let shared = new_label(s);
    emit(s, MachOp::CmpRI { a: count, imm: COPY_BITS as i32 });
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
    advance_sliced_context(s, advance, ctx, pos, temp, count);
    finish_sub_binary(s, temp, dst)
}

fn advance_sliced_context(s: &mut Sel, advance: bool, ctx: u8, pos: u8, temp: u8, count: u8) {
    if advance {
        emit(s, MachOp::Load { dst: temp, base: ctx, off: boxed_word_offset(SUB_BIN_SIZE) });
        advance_ctx(s, ctx, pos, temp, count);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_rt::lower_function;
    use crate::ssa::{CallConv, verify_function};
    use alloc::vec;

    #[test]
    fn start_match_falls_through_on_reuse_and_outlines_allocation_cold() {
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: None,
                    },
                    SsaInstr::Prim {
                        dsts: vec![ValId(2)],
                        op: PrimOp::BsGetPosition,
                        args: vec![ValId(1)],
                        fail: None,
                    },
                ],
                // Return the match context so it stays a heap match context (`BS_WEB_NONE`).
                term: SsaTerm::Return(vec![ValId(1)]),
            }],
        };
        verify_function(&f).expect("valid SSA for BsStartMatch");
        let prog = LowProgram {
            atom_table: ["m", "f"].iter().map(|name| (*name).into()).collect(),
            functions: vec![lower_function(&f).expect("lower BsStartMatch")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let ops = select_function(&prog, 0, target, &[], &[false], false)
                .expect("select BsStartMatch")
                .ops;
            let ret_pos = ops
                .iter()
                .position(|op| matches!(op, MachOp::Ret))
                .expect("hot return");
            // Hot path before Ret checks HDR_SUB_BIN + MATCH_CTX_FLAG_BIT and
            // does NOT inline HDR_HEAP_BIN / HDR_REFC_BIN / sub-binary allocation.
            assert!(
                ops[..ret_pos]
                    .iter()
                    .any(|op| matches!(op, MachOp::CmpRI { imm, .. } if *imm == HDR_SUB_BIN as i32)),
                "hot path must check HDR_SUB_BIN on {target:?}"
            );
            assert!(
                !ops[..ret_pos].iter().any(|op| matches!(op, MachOp::Jmp { .. })),
                "hot BsStartMatch reuse path must fall through with no unconditional Jmp on {target:?}"
            );
            assert!(
                !ops[..ret_pos].iter().any(|op| {
                    matches!(
                        op,
                        MachOp::CmpRI { imm, .. }
                            if *imm == HDR_HEAP_BIN as i32 || *imm == HDR_REFC_BIN as i32
                    )
                }),
                "HDR_HEAP_BIN / HDR_REFC_BIN allocation must be outlined cold on {target:?}"
            );
            assert!(
                ops[ret_pos..]
                    .iter()
                    .any(|op| matches!(op, MachOp::CmpRI { imm, .. } if *imm == HDR_HEAP_BIN as i32)),
                "cold section must retain HDR_HEAP_BIN allocation path on {target:?}"
            );
            assert!(
                ops[ret_pos..]
                    .iter()
                    .any(|op| matches!(op, MachOp::Load { off, .. } if *off == CTX_OFF_HEAP_LIMIT)),
                "cold section must retain heap-limit check for new match context on {target:?}"
            );
        }
    }
}
