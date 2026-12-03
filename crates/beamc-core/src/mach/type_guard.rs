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
    function_arity_inner(s, dsts, args, fail, None)
}

pub(super) fn function_arity_branch(
    s: &mut Sel,
    args: &[ValId],
    fail: Option<BlockId>,
    yes: u32,
    no: u32,
    next: u32,
) -> Result<(), CompileError> {
    require(
        args.len() == 2 && all_type(s, args, ValType::Term),
        "IsFunctionArity requires two terms",
    )?;
    function_arity_inner(s, &[], args, fail, Some((yes, no, next)))
}

fn function_arity_inner(
    s: &mut Sel,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    branch: Option<(u32, u32, u32)>,
) -> Result<(), CompileError> {
    let op = PrimOp::IsFunctionArity;
    let constant = s.plan.consts[args[1].0 as usize];
    if constant.is_some_and(|bits| bits & TAG_SMALL_MASK != TAG_SMALL) {
        return match branch {
            Some((yes, no, _)) => {
                store_xargs(s, args)?;
                let nargs = super::hot_path::prim_nargs(s, &op, args.len(), fail);
                sel_prim_branch_staged(s, &op, nargs, yes, no)
            }
            None => sel_prim_generic(s, dsts, &op, args, fail),
        };
    }

    let slow = new_label(s);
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
    match branch {
        Some((yes, no, next)) => {
            branch_eq(s, yes, no, next);
            emit_prim_branch_slow(s, &op, args, fail, slow, yes, no)
        }
        None => {
            let done = new_label(s);
            emit(s, MachOp::SetCC { cond: Cond::Eq, dst: tmp });
            finish_bool(s, dsts[0], tmp)?;
            emit_prim_slow(s, dsts, &op, args, fail, slow, done)
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum GuardTest {
    Type(TypeTest),
    TupleArity(u32),
    TaggedTuple { arity: u32, tag_atom: u32 },
}

pub(super) fn candidate(ins: &SsaInstr) -> Option<(GuardTest, ValId)> {
    match ins {
        SsaInstr::Prim { op: PrimOp::TypeTest(test), args, fail: None, .. } if args.len() == 1 => {
            Some((GuardTest::Type(*test), args[0]))
        }
        SsaInstr::Prim { op: PrimOp::TestArity(arity), args, fail: None, .. }
            if args.len() == 1 =>
        {
            Some((GuardTest::TupleArity(*arity), args[0]))
        }
        SsaInstr::Prim {
            op: PrimOp::IsTaggedTuple { arity, tag_atom },
            args,
            fail: None,
            ..
        } if args.len() == 1 => Some((
            GuardTest::TaggedTuple {
                arity: *arity,
                tag_atom: *tag_atom,
            },
            args[0],
        )),
        _ => None,
    }
}

/// Detects `TypeTest::Tuple(val)` whose `then` block only runs `TestArity(val, arity)`
/// and branches on it, so both checks can share a single boxed check and header load.
pub(super) fn fused_tuple_arity(
    f: &SsaFunction,
    fused: &[usize],
    block: usize,
) -> Option<(usize, u32)> {
    let fk = fused[block];
    if fk == usize::MAX {
        return None;
    }
    let val = match &f.blocks[block].instrs[fk] {
        SsaInstr::Prim {
            op: PrimOp::TypeTest(TypeTest::Tuple),
            args,
            fail: None,
            ..
        } if args.len() == 1 => args[0],
        _ => return None,
    };
    let (then_bb, else_bb) = match &f.blocks[block].term {
        SsaTerm::Branch {
            then_bb,
            then_args,
            else_bb,
            ..
        } if then_args.is_empty() => (*then_bb, *else_bb),
        _ => return None,
    };
    let b = then_bb.0 as usize;
    if b == 0 || b == block || else_bb.0 as usize == b {
        return None;
    }
    let blk_b = &f.blocks[b];
    if !blk_b.params.is_empty() {
        return None;
    }
    let fk_b = fused[b];
    if fk_b == usize::MAX {
        return None;
    }
    let mut k = 0;
    while k < blk_b.instrs.len() {
        if k != fk_b {
            match &blk_b.instrs[k] {
                SsaInstr::Line { .. } => {}
                _ => return None,
            }
        }
        k += 1;
    }
    let arity = match &blk_b.instrs[fk_b] {
        SsaInstr::Prim {
            op: PrimOp::TestArity(n),
            args,
            fail: None,
            ..
        } if args.len() == 1 && args[0] == val && *n < (1u32 << 24) => *n,
        _ => return None,
    };
    match &blk_b.term {
        SsaTerm::Branch {
            then_bb: c_bb,
            else_bb: d_bb,
            ..
        } if c_bb.0 as usize != b && d_bb.0 as usize != b => Some((b, arity)),
        _ => None,
    }
}

pub(super) fn guard_branches(
    s: &mut Sel,
    test: GuardTest,
    val: ValId,
    yes: u32,
    no: u32,
    next: u32,
) -> Result<(), CompileError> {
    match test {
        GuardTest::Type(t) => branches(s, t, val, yes, no, next),
        GuardTest::TupleArity(arity) => {
            require(vtype(s, val) == ValType::Term, "tuple test on non-Term")?;
            require(arity < (1u32 << 30), "tuple arity too large")?;
            let reg = get(s, val, s.ri.s1)?;
            guard_branches_reg(s, test, reg, yes, no, next);
            Ok(())
        }
        GuardTest::TaggedTuple { arity, tag_atom } => {
            require(vtype(s, val) == ValType::Term, "tuple test on non-Term")?;
            require(
                arity < (1u32 << 24) && tag_atom < (1u32 << 24),
                "tagged tuple test out of range",
            )?;
            if arity == 0 {
                if next != no {
                    emit(s, MachOp::Jmp { label: no });
                }
                return Ok(());
            }
            let reg = get(s, val, s.ri.s1)?;
            guard_branches_reg(s, test, reg, yes, no, next);
            Ok(())
        }
    }
}

pub(super) fn guard_branches_reg(
    s: &mut Sel,
    test: GuardTest,
    reg: u8,
    yes: u32,
    no: u32,
    next: u32,
) {
    let tmp = s.ri.s0;
    match test {
        GuardTest::Type(t) => branches_reg(s, t, reg, yes, no, next),
        GuardTest::TupleArity(arity) => {
            emit(s, MachOp::Load { dst: tmp, base: reg, off: boxed_word_offset(0) });
            if arity < (1u32 << 24) {
                emit(
                    s,
                    MachOp::CmpRI {
                        a: tmp,
                        imm: make_header(HDR_TUPLE, arity as u64) as i32,
                    },
                );
            } else {
                emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: tmp, amt: 6 });
                emit(s, MachOp::CmpRI { a: tmp, imm: arity as i32 });
            }
            branch_eq(s, yes, no, next);
        }
        GuardTest::TaggedTuple { arity, tag_atom } => {
            if arity == 0 {
                if next != no {
                    emit(s, MachOp::Jmp { label: no });
                }
                return;
            }
            tag_check(s, reg, tmp, TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, no);
            emit(s, MachOp::Load { dst: tmp, base: reg, off: boxed_word_offset(0) });
            emit(
                s,
                MachOp::CmpRI {
                    a: tmp,
                    imm: make_header(HDR_TUPLE, arity as u64) as i32,
                },
            );
            emit(s, MachOp::Jcc { cond: Cond::Ne, label: no });
            emit(s, MachOp::Load { dst: tmp, base: reg, off: boxed_word_offset(1) });
            emit(
                s,
                MachOp::CmpRI {
                    a: tmp,
                    imm: encode_atom(tag_atom) as i32,
                },
            );
            branch_eq(s, yes, no, next);
        }
    }
}

/// Emits a fused `is_tuple(val) && tuple_arity(val) == arity` check with one boxed test
/// and one header load. `no_non_tuple` handles non-tuples; `no_wrong_arity` handles tuples
/// of any other arity (when equal, both failure paths collapse into one compare).
pub(super) fn tuple_arity_fused_branches(
    s: &mut Sel,
    val: ValId,
    arity: u32,
    yes: u32,
    no_non_tuple: u32,
    no_wrong_arity: u32,
    next: u32,
) -> Result<(), CompileError> {
    require(vtype(s, val) == ValType::Term, "type test on non-Term")?;
    require(arity < (1u32 << 24), "tuple arity too large")?;
    let reg = get(s, val, s.ri.s1)?;
    let tmp = s.ri.s0;
    tag_check(
        s,
        reg,
        tmp,
        TAG_PRIMARY_MASK as i32,
        TAG_PRIMARY_BOXED as i32,
        no_non_tuple,
    );
    emit(s, MachOp::Load { dst: tmp, base: reg, off: boxed_word_offset(0) });
    emit(
        s,
        MachOp::CmpRI {
            a: tmp,
            imm: make_header(HDR_TUPLE, arity as u64) as i32,
        },
    );
    if no_non_tuple == no_wrong_arity {
        branch_eq(s, yes, no_non_tuple, next);
    } else {
        emit(s, MachOp::Jcc { cond: Cond::Eq, label: yes });
        emit(
            s,
            MachOp::AluRI {
                op: AluOp::And,
                dst: tmp,
                imm: HDR_SUBTAG_MASK as i32,
            },
        );
        emit(
            s,
            MachOp::CmpRI {
                a: tmp,
                imm: HDR_TUPLE as i32,
            },
        );
        branch_eq(s, no_wrong_arity, no_non_tuple, next);
    }
    Ok(())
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
