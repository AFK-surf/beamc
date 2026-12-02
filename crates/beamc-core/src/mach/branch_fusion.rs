//! Condition producers whose only boolean use is the following block terminator.

use super::*;

pub(super) fn candidate(
    f: &SsaFunction,
    consts: &[Option<u64>],
    ins: &SsaInstr,
    cond: ValId,
) -> bool {
    match ins {
        SsaInstr::RecvPeek { has_msg, .. } => *has_msg == cond,
        SsaInstr::CmpEq { dst, .. } => *dst == cond && dynamic_exact(f, consts, ins).is_some(),
        SsaInstr::Prim { dsts, .. } => dsts.as_slice() == [cond] && dynamic_exact(f, consts, ins).is_some(),
        _ => false,
    }
}

pub(super) fn dynamic_exact(
    f: &SsaFunction,
    consts: &[Option<u64>],
    ins: &SsaInstr,
) -> Option<(ValId, ValId, bool)> {
    let (dst, lhs, rhs, negate) = match ins {
        SsaInstr::CmpEq { dst, lhs, rhs } => (*dst, *lhs, *rhs, false),
        SsaInstr::Prim { dsts, op: PrimOp::Cmp(c), args, fail: None }
            if dsts.len() == 1 && args.len() == 2 && matches!(c, CmpOp::EqExact | CmpOp::NeExact) =>
        {
            (dsts[0], args[0], args[1], *c == CmpOp::NeExact)
        }
        _ => return None,
    };
    if f.val_types[dst.0 as usize] != ValType::Bool
        || f.val_types[lhs.0 as usize] != ValType::Term
        || f.val_types[rhs.0 as usize] != ValType::Term
        || is_pure_compare(f, consts, ins)
    {
        return None;
    }
    Some((lhs, rhs, negate))
}

pub(super) fn recv_peek_message(s: &mut Sel, dst: ValId) -> Result<u8, CompileError> {
    require(vtype(s, dst) == ValType::Term, "received message must be Term")?;
    let sp = next_safepoint(s);
    call_rt(s, RtSym::RecvPeek, &[RtArg::Ctx], sp)?;
    let cret = s.ri.cret;
    put(s, dst, cret)?;
    Ok(cret)
}

pub(super) fn exact_branches(
    s: &mut Sel,
    lhs: ValId,
    rhs: ValId,
    equal: u32,
    unequal: u32,
) -> Result<(), CompileError> {
    let slow = new_label(s);
    let sp = next_safepoint(s);
    let regs = cold_live_regs(s);
    let a = rt_val(s, lhs);
    let b = rt_val(s, rhs);
    equality_tests(s, TermCmp::Exact, lhs, rhs, equal, unequal, slow)?;

    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    emit_saves(s, &regs);
    call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a, b, RtArg::Imm(1)], sp)?;
    // Restoring live registers preserves flags and may overwrite the return register.
    emit(s, MachOp::CmpRI { a: s.ri.cret, imm: 0 });
    emit_restores(s, &regs);
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: equal });
    emit(s, MachOp::Jmp { label: unequal });
    s.in_cold = was_cold;
    Ok(())
}
