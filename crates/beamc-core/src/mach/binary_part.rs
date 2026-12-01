//! Inline selection for binary_part/3 on direct heap and refc binaries.

use super::*;
use super::hot_path::{
    boxed_word_offset, call_scratch, check_heap, check_nif_override, finish_sub_binary, write_sub_binary,
};
use crate::abi::{SMALL_SHIFT, TAG_PRIMARY_MASK, TAG_SMALL, TAG_SMALL_MASK};
use crate::abi_names::sync_bif::SyncBif;
use crate::abi_names::term_layout::SUB_BIN_WORDS;

pub(super) fn select(s: &mut Sel, dst: ValId, args: &[ValId], slow: u32) -> Result<(), CompileError> {
    let temp = s.ri.s0;
    let count = call_scratch(s, args, &[])?;
    let pos = call_scratch(s, args, &[count])?;
    let end = call_scratch(s, args, &[count, pos])?;
    let bin = get(s, args[0], s.ri.s1)?;
    check_nif_override(s, SyncBif::BinaryPart, temp, slow);
    check_heap(s, temp, count, SUB_BIN_WORDS as i32, slow);

    get_into(s, args[1], pos)?;
    get_into(s, args[2], count)?;
    emit(s, MachOp::MovRR { dst: temp, src: pos });
    emit(s, MachOp::AluRR { op: AluOp::And, dst: temp, src: count });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: TAG_SMALL_MASK as i32 });
    emit(s, MachOp::CmpRI { a: temp, imm: TAG_SMALL as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    // Use the full BIF for negative lengths and unsupported representations.
    emit(s, MachOp::MovRR { dst: temp, src: pos });
    emit(s, MachOp::AluRR { op: AluOp::Or, dst: temp, src: count });
    emit(s, MachOp::CmpRI { a: temp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Lt, label: slow });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: pos, amt: SMALL_SHIFT as u8 });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: count, amt: SMALL_SHIFT as u8 });
    // Both operands are at most 2^59-1. The sum fits in an unsigned word.
    emit(s, MachOp::MovRR { dst: end, src: pos });
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: end, src: count });

    let heap_bin = new_label(s);
    let bounds = new_label(s);
    tag_check(s, bin, temp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: HDR_SUBTAG_MASK as i32 });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: heap_bin });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_REFC_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(1) });
    emit(s, MachOp::Jmp { label: bounds });
    emit(s, MachOp::Label(heap_bin));
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(1) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 7 });
    emit(s, MachOp::CmpRI { a: temp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(1) });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: temp, amt: 3 });
    emit(s, MachOp::Label(bounds));
    emit(s, MachOp::CmpRR { a: end, b: temp });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });

    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: count, amt: 3 });
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: pos, amt: 3 });
    write_sub_binary(s, temp, bin, pos, count);
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    finish_sub_binary(s, temp, dst)
}
