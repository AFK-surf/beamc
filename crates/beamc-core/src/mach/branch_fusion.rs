//! Condition producers whose only boolean use is the following block terminator.

use super::*;

/// Follow a unique ordinary incoming edge. Resolve the relevant argument
/// on that edge before going back to the source block.
pub(super) fn single_incoming(
    blocks: &[SsaBlock],
    predecessor: &[usize],
    predecessor_count: &[u32],
    b: usize,
    value: ValId,
) -> Option<(usize, ValId)> {
    let from = predecessor[b];
    if b == 0 || from == b || predecessor_count[b] != 1 {
        return None;
    }
    let block = &blocks[from];
    let target = BlockId(b as u32);
    let parameter = value_index(&blocks[b].params, value);
    let incoming = ordinary_edge_argument(&block.term, target, parameter, value);
    match incoming {
        Some(arg) => Some((from, arg)),
        None => None,
    }
}

fn ordinary_edge_argument(
    term: &SsaTerm,
    target: BlockId,
    parameter: Option<usize>,
    value: ValId,
) -> Option<ValId> {
    match term {
        SsaTerm::Jump { target: to, args } => {
            if *to == target {
                return edge_value(args, parameter, value);
            }
            None
        }
        SsaTerm::Branch { then_bb, then_args, else_bb, else_args, .. } => {
            if *then_bb == target {
                return edge_value(then_args, parameter, value);
            }
            if *else_bb == target {
                return edge_value(else_args, parameter, value);
            }
            None
        }
        SsaTerm::Switch { default, default_args, cases, .. } => {
            if *default == target {
                return edge_value(default_args, parameter, value);
            }
            switch_argument(cases, target, parameter, value)
        }
        _ => None,
    }
}

fn switch_argument(
    cases: &[SwitchCase],
    target: BlockId,
    parameter: Option<usize>,
    value: ValId,
) -> Option<ValId> {
    let mut i = 0;
    while i < cases.len() {
        if cases[i].target == target {
            break;
        }
        i += 1;
    }
    if i == cases.len() {
        return None;
    }
    edge_value(&cases[i].args, parameter, value)
}

fn edge_value(args: &[ValId], parameter: Option<usize>, original: ValId) -> Option<ValId> {
    match parameter {
        Some(i) if i < args.len() => Some(args[i]),
        Some(_) => None,
        None => Some(original),
    }
}

pub(super) fn candidate(
    f: &SsaFunction,
    consts: &[Option<u64>],
    ins: &SsaInstr,
    cond: ValId,
) -> bool {
    match ins {
        SsaInstr::RecvPeek { has_msg, .. } => *has_msg == cond,
        SsaInstr::CmpEq { dst, .. } => *dst == cond && dynamic_eq(f, consts, ins).is_some(),
        SsaInstr::Prim { dsts, .. } => {
            dsts.len() == 1 && dsts[0] == cond
                && (dynamic_eq(f, consts, ins).is_some() || prim_branch_candidate(f, ins, cond))
        }
        _ => false,
    }
}

pub(super) fn prim_branch_candidate(f: &SsaFunction, ins: &SsaInstr, cond: ValId) -> bool {
    let SsaInstr::Prim { dsts, op, args, .. } = ins else {
        return false;
    };
    if dsts.len() != 1 || dsts[0] != cond || f.val_types[cond.0 as usize] != ValType::Bool {
        return false;
    }
    match op {
        PrimOp::BsEqual { .. }
        | PrimOp::BsEnsureAtLeast { .. }
        | PrimOp::BsEnsureExactly { .. }
        | PrimOp::BsTestTail { .. }
        | PrimOp::BsTestUnit { .. }
        | PrimOp::BsMatchString { .. }
        | PrimOp::IsNativeRecord(_) => args.len() == 1,
        PrimOp::HasMapFields => !args.is_empty(),
        PrimOp::IsRecordAccessible(_) => args.len() == 1,
        PrimOp::IsFunctionArity => {
            args.len() == 2
                && f.val_types[args[0].0 as usize] == ValType::Term
                && f.val_types[args[1].0 as usize] == ValType::Term
        }
        _ => false,
    }
}

pub(super) fn dynamic_eq(
    f: &SsaFunction,
    consts: &[Option<u64>],
    ins: &SsaInstr,
) -> Option<(ValId, ValId, TermCmp, bool)> {
    let (dst, lhs, rhs, mode, negate) = match ins {
        SsaInstr::CmpEq { dst, lhs, rhs } => (*dst, *lhs, *rhs, TermCmp::Exact, false),
        SsaInstr::Prim { dsts, op: PrimOp::Cmp(c), args, fail: None }
            if dsts.len() == 1
                && args.len() == 2
                && matches!(c, CmpOp::EqExact | CmpOp::NeExact | CmpOp::Eq | CmpOp::Ne) =>
        {
            let mode = match c {
                CmpOp::EqExact | CmpOp::NeExact => TermCmp::Exact,
                CmpOp::Eq | CmpOp::Ne => TermCmp::Arith,
                _ => return None,
            };
            let negate = matches!(c, CmpOp::NeExact | CmpOp::Ne);
            (dsts[0], args[0], args[1], mode, negate)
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
    Some((lhs, rhs, mode, negate))
}

pub(super) fn recv_peek_message(s: &mut Sel, dst: ValId) -> Result<u8, CompileError> {
    require(vtype(s, dst) == ValType::Term, "received message must be Term")?;
    let sp = next_safepoint(s);
    call_rt(s, RtSym::RecvPeek, &[RtArg::Ctx], sp)?;
    let cret = s.ri.cret;
    put(s, dst, cret)?;
    Ok(cret)
}

pub(super) fn eq_branches(
    s: &mut Sel,
    mode: TermCmp,
    lhs: ValId,
    rhs: ValId,
    equal: u32,
    unequal: u32,
    next: u32,
) -> Result<(), CompileError> {
    if let Some((other, elems)) = const_immed_tuple_eq(s, mode, lhs, rhs) {
        skip_safepoint(s);
        emit_const_immed_tuple_eq(s, other, &elems, unequal)?;
        if equal != next {
            emit(s, MachOp::Jmp { label: equal });
        }
        return Ok(());
    }
    // An immediate is exactly equal only to the same word. The existing
    // primary-tag checks and runtime comparison are redundant on this edge.
    if mode == TermCmp::Exact
        && (super::match_read::small_before(s, lhs).is_some()
            || super::match_read::small_before(s, rhs).is_some())
    {
        skip_safepoint(s);
        let (s0, s1) = (s.ri.s0, s.ri.s1);
        get_into(s, lhs, s1)?;
        get_into(s, rhs, s0)?;
        emit(s, MachOp::CmpRR { a: s1, b: s0 });
        branch_cond(s, Cond::Eq, equal, unequal, next);
        return Ok(());
    }
    if s.compact_cold {
        let regs = cold_live_bif_cmp_regs(s);
        call_bif_cmp_compact(s, lhs, rhs, mode, &regs)?;
        emit_restores(s, &regs);
        branch_cond(s, Cond::Eq, equal, unequal, next);
        return Ok(());
    }
    let slow = new_label(s);
    let sp = next_safepoint(s);
    let regs = cold_live_bif_cmp_regs(s);
    let a = rt_val(s, lhs);
    let b = rt_val(s, rhs);
    let exact = cmp_exact_flag(mode);
    equality_tests(s, mode, lhs, rhs, equal, unequal, slow)?;

    let was_cold = s.in_cold;
    s.in_cold = true;
    emit(s, MachOp::Label(slow));
    emit_saves(s, &regs);
    call_rt(s, RtSym::BifCmp, &[RtArg::Ctx, a, b, RtArg::Imm(exact)], sp)?;
    // Restoring live registers preserves flags and may overwrite the return register.
    emit(s, MachOp::CmpRI { a: s.ri.cret, imm: 0 });
    emit_restores(s, &regs);
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: equal });
    emit(s, MachOp::Jmp { label: unequal });
    s.in_cold = was_cold;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_rt::{LowProgram, lower_function};
    use crate::ssa::{CallConv, SsaBlock, verify_function};
    use alloc::vec;

    fn select_branch_prim(
        target: Target,
        op: PrimOp,
        extra_const: Option<i64>,
        multi_use: bool,
    ) -> Vec<MachOp> {
        let mut val_types = vec![ValType::Term];
        let mut instrs = vec![SsaInstr::RedsCheck { cost: 1 }];
        let mut args = vec![ValId(0)];
        if let Some(c) = extra_const {
            let k = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            instrs.push(SsaInstr::ConstSmall { dst: k, val: c });
            args.push(k);
        }
        let cond = ValId(val_types.len() as u32);
        val_types.push(ValType::Bool);
        instrs.push(SsaInstr::Prim {
            dsts: vec![cond],
            op,
            args,
            fail: None,
        });
        let t_ret = ValId(val_types.len() as u32);
        val_types.push(ValType::Term);
        let f_ret = ValId(val_types.len() as u32);
        val_types.push(ValType::Term);
        let ret_types = if multi_use {
            vec![ValType::Bool]
        } else {
            vec![ValType::Term]
        };
        let blocks = vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs,
                term: SsaTerm::Branch {
                    cond,
                    then_bb: BlockId(1),
                    then_args: vec![],
                    else_bb: BlockId(2),
                    else_args: vec![],
                },
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![],
                instrs: vec![SsaInstr::ConstSmall { dst: t_ret, val: 1 }],
                term: SsaTerm::Return(vec![if multi_use { cond } else { t_ret }]),
            },
            SsaBlock {
                id: BlockId(2),
                params: vec![],
                instrs: vec![SsaInstr::ConstSmall { dst: f_ret, val: 0 }],
                term: SsaTerm::Return(vec![if multi_use { cond } else { f_ret }]),
            },
        ];
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types,
            blocks,
            val_types,
        };
        verify_function(&f).expect("valid SSA for fused prim branch");
        let prog = LowProgram {
            atom_table: vec![],
            functions: vec![lower_function(&f).expect("lower fused prim branch")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        select_function(&prog, 0, target, &[], &[false], false)
            .expect("select fused prim branch")
            .ops
    }

    #[test]
    fn fused_prim_branches_eliminate_setcc_and_keep_slow_path() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            for (op, extra) in [
                (PrimOp::HasMapFields, Some(7)),
                (PrimOp::IsFunctionArity, Some(2)),
                (PrimOp::BsEqual { bits: 16, value: 0x4142 }, None),
                (PrimOp::BsEnsureAtLeast { bits: 8, unit: 8 }, None),
                (PrimOp::BsTestTail { bits: 0 }, None),
            ] {
                let ops = select_branch_prim(target, op, extra, false);
                assert!(
                    !ops.iter().any(|op| matches!(op, MachOp::SetCC { .. })),
                    "expected no SetCC for fused branch on {target:?}"
                );
                assert!(
                    ops.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::Prim, .. })),
                    "expected cold Prim slow path on {target:?}"
                );
            }
        }
    }

    #[test]
    fn multi_use_bool_prim_does_not_fuse() {
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let ops = select_branch_prim(target, PrimOp::IsFunctionArity, Some(2), true);
            assert!(
                ops.iter().any(|op| matches!(op, MachOp::SetCC { .. })),
                "multi-use IsFunctionArity must materialize Bool via SetCC on {target:?}"
            );
        }
    }

    #[test]
    fn compact_cold_eq_branches_emits_direct_bif_cmp() {
        use crate::lower_rt::{lower_function, LowProgram};
        use crate::ssa::{verify_function, BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
        use alloc::vec;
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term, ValType::Bool],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1)],
                    instrs: vec![SsaInstr::CmpEq {
                        dst: ValId(2),
                        lhs: ValId(0),
                        rhs: ValId(1),
                    }],
                    term: SsaTerm::Branch {
                        cond: ValId(2),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Return(vec![ValId(0)]),
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Return(vec![ValId(1)]),
                },
            ],
        };
        verify_function(&f).expect("valid SSA");
        let prog = LowProgram {
            atom_table: vec![],
            functions: vec![lower_function(&f).expect("lower")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let hot = select_function(&prog, 0, target, &[], &[false], false)
                .expect("hot select")
                .ops;
            let cold = select_function(&prog, 0, target, &[], &[false], true)
                .expect("cold select")
                .ops;
            assert!(
                cold.iter().any(|op| matches!(op, MachOp::CallRt { sym: RtSym::BifCmp, .. })),
                "compact_cold eq_branches must call BifCmp directly on {target:?}"
            );
            assert!(
                !cold.iter().any(|op| matches!(op, MachOp::SetCC { .. })),
                "compact_cold eq_branches must remain fused without SetCC on {target:?}"
            );
            assert!(
                cold.len() < hot.len(),
                "compact_cold eq_branches ({}) should be shorter than hot ({}) on {target:?}",
                cold.len(),
                hot.len()
            );
        }
    }
}
