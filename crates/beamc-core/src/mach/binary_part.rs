//! Inline selection for binary_part/3 on heap, refc, and aligned sub-binaries.

use super::*;
use super::hot_path::{
    boxed_word_offset, call_scratch, check_heap, write_sub_binary,
};
use super::inline_bif::{ResultDest, check_nif_override, finish_result};
use crate::abi::{SMALL_SHIFT, TAG_PRIMARY_MASK, TAG_SMALL, TAG_SMALL_MASK};
use crate::abi_names::term_layout::{
    MATCH_CTX_FLAG, SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE, SUB_BIN_WORDS,
};

pub(super) fn select(s: &mut Sel, dest: ResultDest, args: &[ValId], module: u32, slow: u32) -> Result<(), CompileError> {
    let temp = s.ri.s0;
    let count = call_scratch(s, args, &[])?;
    let pos = call_scratch(s, args, &[count])?;
    let end = call_scratch(s, args, &[count, pos])?;
    let bin = get(s, args[0], s.ri.s1)?;
    check_nif_override(s, module, temp, slow);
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
    let sub_bin = new_label(s);
    let bounds = new_label(s);
    let alloc = new_label(s);
    tag_check(s, bin, temp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: HDR_SUBTAG_MASK as i32 });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: heap_bin });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_REFC_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: sub_bin });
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

    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: pos, amt: 3 });
    emit(s, MachOp::MovRR { dst: end, src: bin });
    emit(s, MachOp::Jmp { label: alloc });

    emit(s, MachOp::Label(sub_bin));
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_SUB_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });
    emit(s, MachOp::Load { dst: temp, base: bin, off: boxed_word_offset(SUB_BIN_SIZE) });
    // The sum of two nonnegative smalls is at most 2^60-2 bytes.
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: end, amt: 3 });
    emit(s, MachOp::CmpRR { a: end, b: temp });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
    emit(s, MachOp::Load { dst: end, base: bin, off: boxed_word_offset(SUB_BIN_OFFSET) });
    // Require both the slice length and its starting bit offset to be byte-aligned.
    emit(s, MachOp::AluRR { op: AluOp::Or, dst: temp, src: end });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: 7 });
    emit(s, MachOp::CmpRI { a: temp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });

    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: pos, amt: 3 });
    // pos < MATCH_CTX_FLAG. Bound the raw offset before adding it so a
    // match context is rejected and the new offset cannot carry into the flag.
    emit(s, MachOp::MovRI { dst: temp, imm: MATCH_CTX_FLAG - 1 });
    emit(s, MachOp::AluRR { op: AluOp::Sub, dst: temp, src: pos });
    emit(s, MachOp::CmpRR { a: end, b: temp });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: slow });
    emit(s, MachOp::AluRR { op: AluOp::Add, dst: pos, src: end });
    emit(s, MachOp::Load { dst: end, base: bin, off: boxed_word_offset(SUB_BIN_ORIG) });
    tag_check(s, end, temp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, slow);
    emit(s, MachOp::Load { dst: temp, base: end, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: temp, imm: HDR_SUBTAG_MASK as i32 });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: alloc });
    emit(s, MachOp::CmpRI { a: temp, imm: HDR_REFC_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: slow });

    emit(s, MachOp::Label(alloc));
    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: count, amt: 3 });
    write_sub_binary(s, temp, end, pos, count);
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: 1 });
    let heap = s.ri.heap;
    emit(s, MachOp::Lea { dst: temp, base: heap, off: TAG_PRIMARY_BOXED as i32 });
    emit(s, MachOp::AluRI { op: AluOp::Add, dst: heap, imm: (SUB_BIN_WORDS * 8) as i32 });
    finish_result(s, dest, temp)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi_names::nif::NIF_MODULES_PTR;
    use crate::lower_rt::lower_function;
    use crate::ssa::{CallConv, verify_function};
    use alloc::vec;

    fn slice_ops(target: Target) -> Vec<MachOp> {
        let args = vec![ValId(0), ValId(1), ValId(2)];
        let dst = ValId(3);
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 2,
            fun_atom: 3,
            arity: 3,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term; 3],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 4],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: args.clone(),
                instrs: vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::CallBif { dst, mod_atom: 0, fun_atom: 1, args, exc: None },
                ],
                term: SsaTerm::Return(vec![dst]),
            }],
        };
        verify_function(&f).expect("valid SSA for binary_part/3");
        let prog = LowProgram {
            atom_table: ["erlang", "binary_part", "slice", "run"]
                .iter().map(|name| (*name).into()).collect(),
            functions: vec![lower_function(&f).expect("lower binary_part/3")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        select_function(&prog, 0, target, &[], &[false], false)
            .expect("select binary_part/3")
            .ops
    }

    #[test]
    fn sub_binary_guard_excludes_match_context_and_offset_carry() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let ops = slice_ops(target);
            let checked_offset = ops.windows(5).find(|window| {
                matches!(window, [
                    MachOp::MovRI { imm, .. },
                    MachOp::AluRR { op: AluOp::Sub, .. },
                    MachOp::CmpRR { .. },
                    MachOp::Jcc { cond: Cond::Ugt, .. },
                    MachOp::AluRR { op: AluOp::Add, .. },
                ] if *imm == MATCH_CTX_FLAG - 1)
            }).expect("check the unflagged range before adding the offset");
            let MachOp::Jcc { label, .. } = checked_offset[3] else { unreachable!() };
            let slow = ops.iter().position(|op| matches!(op, MachOp::Label(l) if *l == label))
                .expect("retain the runtime fallback for an invalid offset");
            let packed_id = crate::abi_names::native_thunk::NativeThunk::ApplyMfaPacked.func_id();
            let direct_id = crate::abi_names::native_thunk::NativeThunk::CallBifDirect.func_id();
            assert!(ops[slow..].iter().any(|op| {
                matches!(op, MachOp::CallRt { sym: RtSym::ApplyMfa, .. })
                    || matches!(op, MachOp::CallFunc { func, .. } if *func == packed_id || *func == direct_id)
            }));
        }
    }

    #[test]
    fn sub_binary_path_keeps_nif_and_heap_limit_guards_before_allocation() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let ops = slice_ops(target);
            let override_load = ops.iter().position(|op| {
                matches!(op, MachOp::Load { off, .. } if *off == NIF_MODULES_PTR)
            }).expect("check the NIF module bitmap");
            let limit = ops.iter().position(|op| {
                matches!(op, MachOp::Load { off, .. } if *off == CTX_OFF_HEAP_LIMIT)
            }).expect("check space for the sub-binary header");
            let subtag = ops.iter().position(|op| {
                matches!(op, MachOp::CmpRI { imm, .. } if *imm == HDR_SUB_BIN as i32)
            }).expect("dispatch to the sub-binary path");
            assert!(override_load < limit && limit < subtag);
            let fallback = ops[override_load..limit].iter().find_map(|op| match op {
                MachOp::Jcc { cond: Cond::Ne, label } => Some(*label),
                _ => None,
            }).expect("NIF override goes to the slow call");
            assert!(ops[limit..subtag].iter().any(|op| {
                matches!(op, MachOp::Jcc { cond: Cond::Ugt, label } if *label == fallback)
            }));
            assert!(ops[subtag..].iter().any(|op| {
                matches!(op, MachOp::Jcc { cond: Cond::Ugt, label } if *label == fallback)
            }));
        }
    }

    #[test]
    fn tail_binary_part_inlines_sub_binary_fast_path() {
        let args = vec![ValId(0), ValId(1), ValId(2)];
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 2,
            fun_atom: 3,
            arity: 3,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term; 3],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 3],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: args.clone(),
                instrs: vec![SsaInstr::RedsCheck { cost: 1 }],
                term: SsaTerm::TailCallBif { mod_atom: 0, fun_atom: 1, args },
            }],
        };
        verify_function(&f).expect("valid SSA for tail binary_part/3");
        let prog = LowProgram {
            atom_table: ["binary", "part", "slice", "tail_run"]
                .iter().map(|name| (*name).into()).collect(),
            functions: vec![lower_function(&f).expect("lower tail binary_part/3")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let ops = select_function(&prog, 0, target, &[], &[false], false)
                .expect("select tail binary_part/3")
                .ops;
            assert!(
                ops.iter().any(|op| matches!(op, MachOp::CmpRI { imm, .. } if *imm == HDR_SUB_BIN as i32)),
                "tail binary:part/3 should emit inline sub-binary fast path on {target:?}"
            );
            let ret_count = ops.iter().filter(|op| matches!(op, MachOp::Ret)).count();
            assert_eq!(ret_count, 2, "expected fast + slow Ret for tail binary:part/3 on {target:?}");
        }
    }
}
