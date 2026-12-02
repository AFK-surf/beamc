//! Lower type guards either directly to their CFG edges or to a boolean value.

use super::*;
use crate::abi::{IMMED2_SHIFT, SMALL_SHIFT, TAG_ATOM, TAG_IMMED2_MASK, TAG_PID, TAG_PORT, TAG_PRIMARY_MASK,
    TAG_SMALL, TAG_SMALL_MASK};
use crate::abi_names::term_layout::{
    FUN_ENTRY_ARITY_OFFSET, HEAP_BIN_DATA, LOCAL_FUN_ENTRY, MATCH_CTX_FLAG_BIT, SUB_BIN_OFFSET,
    SUB_BIN_SIZE,
};
use super::hot_path::{boxed_word_offset, call_scratch, emit_prim_slow};

pub(super) fn function_arity(
    s: &mut Sel,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
) -> Result<(), CompileError> {
    require(
        args.len() == 2 && all_type(s, args, ValType::Term)
            && dsts.len() == 1 && vtype(s, dsts[0]) == ValType::Bool,
        "IsFunctionArity requires two terms and a Bool result",
    )?;
    let op = PrimOp::IsFunctionArity;
    let constant = s.plan.consts[args[1].0 as usize];
    if constant.is_some_and(|bits| bits & TAG_SMALL_MASK != TAG_SMALL) {
        return sel_prim_generic(s, dsts, &op, args, fail);
    }

    let slow = new_label(s);
    let done = new_label(s);
    let tmp = s.ri.s0;
    let offset = s.ri.s1;
    let immediate = constant.and_then(|bits| imm32(Some(((bits >> SMALL_SHIFT) as u32).into())));
    let expected = if immediate.is_none() {
        let expected = call_scratch(s, args, &[])?;
        get_into(s, args[1], expected)?;
        if constant.is_none() {
            tag_check(s, expected, tmp, TAG_SMALL_MASK as i32, TAG_SMALL as i32, slow);
        }
        // The primitive compares the low 32 bits of the decoded small integer.
        emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: expected, amt: 32 - SMALL_SHIFT as u8 });
        emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: expected, amt: 32 });
        expected
    } else {
        offset
    };
    let fun = get(s, args[0], offset)?;
    boxed_subtag_check(s, fun, tmp, HDR_FUN, slow);
    emit(s, MachOp::Load { dst: tmp, base: fun, off: boxed_word_offset(LOCAL_FUN_ENTRY) });
    emit(s, MachOp::MovRI { dst: offset, imm: FUN_ENTRY_ARITY_OFFSET as u64 });
    emit(s, MachOp::LoadIdx { dst: tmp, base: tmp, index: offset, size: 4 });
    match immediate {
        Some(imm) => emit(s, MachOp::CmpRI { a: tmp, imm }),
        None => emit(s, MachOp::CmpRR { a: tmp, b: expected }),
    }
    emit(s, MachOp::SetCC { cond: Cond::Eq, dst: tmp });
    finish_bool(s, dsts[0], tmp)?;
    emit_prim_slow(s, dsts, &op, args, fail, slow, done)
}

pub(super) fn candidate(ins: &SsaInstr) -> Option<(TypeTest, ValId)> {
    match ins {
        SsaInstr::Prim { op: PrimOp::TypeTest(test), args, fail: None, .. } if args.len() == 1 => {
            Some((*test, args[0]))
        }
        _ => None,
    }
}

pub(super) fn select(s: &mut Sel, test: TypeTest, val: ValId, dst: ValId) -> Result<(), CompileError> {
    let yes = new_label(s);
    let no = new_label(s);
    let end = new_label(s);
    branches(s, test, val, yes, no, yes)?;
    let t = s.ri.s0;
    emit(s, MachOp::Label(yes));
    emit(s, MachOp::MovRI { dst: t, imm: 1 });
    emit(s, MachOp::Jmp { label: end });
    emit(s, MachOp::Label(no));
    emit(s, MachOp::MovRI { dst: t, imm: 0 });
    emit(s, MachOp::Label(end));
    finish_bool(s, dst, t)
}

pub(super) fn branches(
    s: &mut Sel,
    test: TypeTest,
    val: ValId,
    yes: u32,
    no: u32,
    next: u32,
) -> Result<(), CompileError> {
    require(vtype(s, val) == ValType::Term, "type test on non-Term")?;
    let reg = get(s, val, s.ri.s1)?;
    branches_reg(s, test, reg, yes, no, next);
    Ok(())
}

pub(super) fn branches_reg(s: &mut Sel, test: TypeTest, reg: u8, yes: u32, no: u32, next: u32) {
    let tmp = s.ri.s0;
    let (mask, immediate, subtags): (u64, u64, &[u64]) = match test {
        TypeTest::Integer => (TAG_SMALL_MASK, TAG_SMALL, &[HDR_BIGNUM_POS, HDR_BIGNUM_NEG]),
        TypeTest::Float => (0, 0, &[HDR_FLOAT]),
        TypeTest::Number => (TAG_SMALL_MASK, TAG_SMALL, &[HDR_BIGNUM_POS, HDR_BIGNUM_NEG, HDR_FLOAT]),
        TypeTest::Atom => (TAG_IMMED2_MASK, TAG_ATOM, &[]),
        TypeTest::Pid => (TAG_IMMED2_MASK, TAG_PID, &[HDR_EXT_PID]),
        TypeTest::Reference => (0, 0, &[HDR_REF, HDR_EXT_REF, HDR_RESOURCE_BIN]),
        TypeTest::Port => (TAG_IMMED2_MASK, TAG_PORT, &[HDR_EXT_PORT]),
        TypeTest::Nil => (u64::MAX, TERM_NIL, &[]),
        TypeTest::Binary | TypeTest::Bitstring => {
            binary(s, test, reg, tmp, yes, no, next);
            return;
        }
        TypeTest::List => {
            emit(s, MachOp::CmpRI { a: reg, imm: TERM_NIL as i32 });
            emit(s, MachOp::Jcc { cond: Cond::Eq, label: yes });
            (TAG_PRIMARY_MASK, TAG_PRIMARY_LIST, &[])
        }
        TypeTest::NonEmptyList => (TAG_PRIMARY_MASK, TAG_PRIMARY_LIST, &[]),
        TypeTest::Tuple => (0, 0, &[HDR_TUPLE]),
        TypeTest::Map => (0, 0, &[HDR_MAP]),
        TypeTest::Function => (0, 0, &[HDR_FUN, HDR_EXPORT]),
        TypeTest::Boolean => (
            !(1 << IMMED2_SHIFT),
            encode_atom(crate::abi::ATOM_FALSE),
            &[],
        ),
        TypeTest::AnyNativeRecord => (0, 0, &[HDR_NATIVE_RECORD]),
    };
    if mask != 0 {
        let tested = if mask == u64::MAX {
            reg
        } else {
            emit(s, MachOp::MovRR { dst: tmp, src: reg });
            emit(s, MachOp::AluRI { op: AluOp::And, dst: tmp, imm: mask as i32 });
            tmp
        };
        emit(s, MachOp::CmpRI { a: tested, imm: immediate as i32 });
        if subtags.is_empty() {
            branch_eq(s, yes, no, next);
            return;
        }
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: yes });
    }

    boxed_tag(s, reg, tmp, no);
    let mut i = 0;
    while i + 1 < subtags.len() {
        emit(s, MachOp::CmpRI { a: tmp, imm: subtags[i] as i32 });
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: yes });
        i += 1;
    }
    emit(s, MachOp::CmpRI { a: tmp, imm: subtags[i] as i32 });
    branch_eq(s, yes, no, next);
}

fn boxed_tag(s: &mut Sel, reg: u8, tmp: u8, no: u32) {
    tag_check(s, reg, tmp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, no);
    emit(s, MachOp::Load { dst: tmp, base: reg, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: tmp, imm: HDR_SUBTAG_MASK as i32 });
}

fn binary(s: &mut Sel, test: TypeTest, reg: u8, tmp: u8, yes: u32, no: u32, next: u32) {
    boxed_tag(s, reg, tmp, no);
    let bytes = new_label(s);
    emit(s, MachOp::CmpRI { a: tmp, imm: HDR_REFC_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: yes });
    emit(s, MachOp::CmpRI { a: tmp, imm: HDR_HEAP_BIN as i32 });
    let heap_result = if test == TypeTest::Binary { bytes } else { yes };
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: heap_result });
    emit(s, MachOp::CmpRI { a: tmp, imm: HDR_SUB_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: no });
    // A binary-match context shares the sub-binary header but is not a term
    // visible to the language's type guards.
    emit(s, MachOp::Load { dst: tmp, base: reg, off: boxed_word_offset(SUB_BIN_OFFSET) });
    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: tmp, amt: MATCH_CTX_FLAG_BIT });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: tmp, imm: 1 });
    emit(s, MachOp::CmpRI { a: tmp, imm: 0 });
    if test == TypeTest::Binary {
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: no });
        // Heap binaries and sub-binaries both have a bit count in the first
        // payload word. Refc binaries store bytes and bypass this check.
        const _: () = assert!(HEAP_BIN_DATA - 1 == SUB_BIN_SIZE);
        emit(s, MachOp::Label(bytes));
        emit(s, MachOp::Load { dst: tmp, base: reg, off: boxed_word_offset(SUB_BIN_SIZE) });
        emit(s, MachOp::AluRI { op: AluOp::And, dst: tmp, imm: 7 });
        emit(s, MachOp::CmpRI { a: tmp, imm: 0 });
    }
    branch_eq(s, yes, no, next);
}

fn branch_eq(s: &mut Sel, yes: u32, no: u32, next: u32) {
    if next == yes {
        emit(s, MachOp::Jcc { cond: Cond::Ne, label: no });
    } else {
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: yes });
        if next != no {
            emit(s, MachOp::Jmp { label: no });
        }
    }
}
