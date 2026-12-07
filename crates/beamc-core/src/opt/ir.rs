//! Def/use enumeration, operand renaming, edge ("arm") access and effect classification
//! for `SsaInstr`/`SsaTerm` (full OTP 29 CoreSSA, including the Track 1 additive variants).

use alloc::vec::Vec;
use crate::ssa::{BlockId, PrimOp, SsaFunction, SsaInstr, SsaTerm, ValId};

/// Values defined by `i` (in order).
pub fn instr_defs(i: &SsaInstr, out: &mut Vec<ValId>) {
    match i {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
        | SsaInstr::ConstLiteral { dst, .. }
        | SsaInstr::BoxI64 { dst, .. }
        | SsaInstr::UnboxI64 { dst, .. }
        | SsaInstr::Add { dst, .. }
        | SsaInstr::Sub { dst, .. }
        | SsaInstr::Mul { dst, .. }
        | SsaInstr::IntDiv { dst, .. }
        | SsaInstr::IntRem { dst, .. }
        | SsaInstr::CmpEq { dst, .. }
        | SsaInstr::CmpLt { dst, .. }
        | SsaInstr::MakeTuple { dst, .. }
        | SsaInstr::TupleGet { dst, .. }
        | SsaInstr::MakeCons { dst, .. }
        | SsaInstr::ConsHead { dst, .. }
        | SsaInstr::ConsTail { dst, .. }
        | SsaInstr::CallBif { dst, .. }
        | SsaInstr::CallApply { dst, .. }
        | SsaInstr::MakeFun { dst, .. }
        | SsaInstr::CallFun { dst, .. }
        | SsaInstr::Send { dst, .. } => out.push(*dst),
        SsaInstr::RecvPeek { dst, has_msg } => {
            out.push(*dst);
            out.push(*has_msg);
        }
        SsaInstr::CallDirect { dsts, .. } | SsaInstr::Prim { dsts, .. } => push_all(dsts, out),
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
    }
}

fn push_all(v: &[ValId], out: &mut Vec<ValId>) {
    let mut k = 0;
    while k < v.len() {
        out.push(v[k]);
        k += 1;
    }
}

/// Values read by `i` (in operand order).
pub fn instr_uses(i: &SsaInstr, out: &mut Vec<ValId>) {
    match i {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
        SsaInstr::BoxI64 { src, .. } | SsaInstr::UnboxI64 { src, .. } => out.push(*src),
        SsaInstr::Add { lhs, rhs, .. }
        | SsaInstr::Sub { lhs, rhs, .. }
        | SsaInstr::Mul { lhs, rhs, .. }
        | SsaInstr::IntDiv { lhs, rhs, .. }
        | SsaInstr::IntRem { lhs, rhs, .. }
        | SsaInstr::CmpEq { lhs, rhs, .. }
        | SsaInstr::CmpLt { lhs, rhs, .. } => {
            out.push(*lhs);
            out.push(*rhs);
        }
        SsaInstr::MakeTuple { elems, .. } => push_all(elems, out),
        SsaInstr::TupleGet { tuple, .. } => out.push(*tuple),
        SsaInstr::MakeCons { head, tail, .. } => {
            out.push(*head);
            out.push(*tail);
        }
        SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => out.push(*list),
        SsaInstr::CallDirect { args, .. } | SsaInstr::CallBif { args, .. } | SsaInstr::Prim { args, .. } => {
            push_all(args, out)
        }
        SsaInstr::MakeFun { free, .. } => push_all(free, out),
        SsaInstr::CallFun { fun_val, args, .. } => {
            out.push(*fun_val);
            push_all(args, out);
        }
        SsaInstr::CallApply { mod_val, fun_val, args, .. } => {
            out.push(*mod_val);
            out.push(*fun_val);
            push_all(args, out);
        }
        SsaInstr::Send { pid, msg, .. } => {
            out.push(*pid);
            out.push(*msg);
        }
        SsaInstr::RecvWait { timeout, .. } => {
            if let Some(t) = timeout {
                out.push(*t);
            }
        }
    }
}

/// Values read by a terminator (including block arguments).
pub fn term_uses(t: &SsaTerm, out: &mut Vec<ValId>) {
    match t {
        SsaTerm::Return(v) => push_all(v, out),
        SsaTerm::Jump { args, .. } => push_all(args, out),
        SsaTerm::Branch { cond, then_args, else_args, .. } => {
            out.push(*cond);
            push_all(then_args, out);
            push_all(else_args, out);
        }
        SsaTerm::Switch { val, cases, default_args, .. } => {
            out.push(*val);
            let mut k = 0;
            while k < cases.len() {
                push_all(&cases[k].args, out);
                k += 1;
            }
            push_all(default_args, out);
        }
        SsaTerm::TailCallDirect { args, .. } | SsaTerm::TailCallBif { args, .. } => push_all(args, out),
        SsaTerm::TailCallApply { mod_val, fun_val, args } => {
            out.push(*mod_val);
            out.push(*fun_val);
            push_all(args, out);
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            out.push(*fun_val);
            push_all(args, out);
        }
        SsaTerm::Raise { reason, .. } => out.push(*reason),
        SsaTerm::Unreachable => {}
    }
}

/// The side exit (`fail`/`overflow`/`exc`/`timeout_bb`) of an instruction, if any.
/// Side exits never carry block arguments.
pub fn instr_side_exit(i: &SsaInstr) -> Option<BlockId> {
    match i {
        SsaInstr::UnboxI64 { fail, .. } | SsaInstr::IntDiv { fail, .. } | SsaInstr::IntRem { fail, .. } => Some(*fail),
        SsaInstr::Add { overflow, .. } | SsaInstr::Sub { overflow, .. } | SsaInstr::Mul { overflow, .. } => *overflow,
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. }
        | SsaInstr::CallFun { exc, .. } => *exc,
        SsaInstr::Prim { fail, .. } => *fail,
        SsaInstr::RecvWait { timeout_bb, .. } => *timeout_bb,
        _ => None,
    }
}

pub fn set_side_exit(i: &mut SsaInstr, nb: BlockId) {
    match i {
        SsaInstr::UnboxI64 { fail, .. } | SsaInstr::IntDiv { fail, .. } | SsaInstr::IntRem { fail, .. } => *fail = nb,
        SsaInstr::Add { overflow: e, .. }
        | SsaInstr::Sub { overflow: e, .. }
        | SsaInstr::Mul { overflow: e, .. }
        | SsaInstr::CallDirect { exc: e, .. }
        | SsaInstr::CallBif { exc: e, .. }
        | SsaInstr::CallApply { exc: e, .. }
        | SsaInstr::CallFun { exc: e, .. }
        | SsaInstr::Prim { fail: e, .. }
        | SsaInstr::RecvWait { timeout_bb: e, .. } => {
            if e.is_some() {
                *e = Some(nb);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------------
// Terminator edges ("arms"): 0 = Jump, 1 = then, 2 = else, 3 = Switch default,
// 4 + k = Switch case k.

pub const ARM_JUMP: u32 = 0;
pub const ARM_THEN: u32 = 1;
pub const ARM_ELSE: u32 = 2;
pub const ARM_DEFAULT: u32 = 3;
pub const ARM_CASE0: u32 = 4;

/// All normal edges of a terminator as `(arm, target)`.
pub fn term_arms(t: &SsaTerm, out: &mut Vec<(u32, BlockId)>) {
    match t {
        SsaTerm::Jump { target, .. } => out.push((ARM_JUMP, *target)),
        SsaTerm::Branch { then_bb, else_bb, .. } => {
            out.push((ARM_THEN, *then_bb));
            out.push((ARM_ELSE, *else_bb));
        }
        SsaTerm::Switch { cases, default, .. } => {
            let mut k = 0;
            while k < cases.len() {
                out.push((ARM_CASE0 + k as u32, cases[k].target));
                k += 1;
            }
            out.push((ARM_DEFAULT, *default));
        }
        _ => {}
    }
}

/// Arguments passed on edge `arm`.
pub fn arm_args(t: &SsaTerm, arm: u32) -> Option<&Vec<ValId>> {
    match t {
        SsaTerm::Jump { args, .. } => {
            if arm == ARM_JUMP {
                Some(args)
            } else {
                None
            }
        }
        SsaTerm::Branch { then_args, else_args, .. } => {
            if arm == ARM_THEN {
                Some(then_args)
            } else if arm == ARM_ELSE {
                Some(else_args)
            } else {
                None
            }
        }
        SsaTerm::Switch { cases, default_args, .. } => {
            if arm == ARM_DEFAULT {
                Some(default_args)
            } else if arm >= ARM_CASE0 && ((arm - ARM_CASE0) as usize) < cases.len() {
                Some(&cases[(arm - ARM_CASE0) as usize].args)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn arm_args_mut(t: &mut SsaTerm, arm: u32) -> Option<&mut Vec<ValId>> {
    match t {
        SsaTerm::Jump { args, .. } => {
            if arm == ARM_JUMP {
                Some(args)
            } else {
                None
            }
        }
        SsaTerm::Branch { then_args, else_args, .. } => {
            if arm == ARM_THEN {
                Some(then_args)
            } else if arm == ARM_ELSE {
                Some(else_args)
            } else {
                None
            }
        }
        SsaTerm::Switch { cases, default_args, .. } => {
            if arm == ARM_DEFAULT {
                Some(default_args)
            } else if arm >= ARM_CASE0 && ((arm - ARM_CASE0) as usize) < cases.len() {
                Some(&mut cases[(arm - ARM_CASE0) as usize].args)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Normal-control successors of a terminator.
pub fn term_succs(t: &SsaTerm, out: &mut Vec<BlockId>) {
    let mut arms: Vec<(u32, BlockId)> = Vec::new();
    term_arms(t, &mut arms);
    let mut k = 0;
    while k < arms.len() {
        out.push(arms[k].1);
        k += 1;
    }
}

/// Rename every block reference `from -> to` in a terminator.
pub fn term_retarget(t: &mut SsaTerm, from: BlockId, to: BlockId) {
    match t {
        SsaTerm::Jump { target, .. } => {
            if *target == from {
                *target = to;
            }
        }
        SsaTerm::Branch { then_bb, else_bb, .. } => {
            if *then_bb == from {
                *then_bb = to;
            }
            if *else_bb == from {
                *else_bb = to;
            }
        }
        SsaTerm::Switch { cases, default, .. } => {
            let mut k = 0;
            while k < cases.len() {
                if cases[k].target == from {
                    cases[k].target = to;
                }
                k += 1;
            }
            if *default == from {
                *default = to;
            }
        }
        _ => {}
    }
}

pub fn instr_retarget(i: &mut SsaInstr, from: BlockId, to: BlockId) {
    if let Some(b) = instr_side_exit(i) {
        if b == from {
            set_side_exit(i, to);
        }
    }
}

/// Apply a block renumbering table (`map[old] = new`) to every block reference.
pub fn instr_remap_blocks(i: &mut SsaInstr, map: &[u32]) {
    if let Some(b) = instr_side_exit(i) {
        set_side_exit(i, BlockId(map[b.0 as usize]));
    }
}

pub fn term_remap_blocks(t: &mut SsaTerm, map: &[u32]) {
    match t {
        SsaTerm::Jump { target, .. } => *target = BlockId(map[target.0 as usize]),
        SsaTerm::Branch { then_bb, else_bb, .. } => {
            *then_bb = BlockId(map[then_bb.0 as usize]);
            *else_bb = BlockId(map[else_bb.0 as usize]);
        }
        SsaTerm::Switch { cases, default, .. } => {
            let mut k = 0;
            while k < cases.len() {
                cases[k].target = BlockId(map[cases[k].target.0 as usize]);
                k += 1;
            }
            *default = BlockId(map[default.0 as usize]);
        }
        _ => {}
    }
}

fn r(v: &mut ValId, subst: &[ValId]) {
    let i = v.0 as usize;
    if i < subst.len() {
        *v = subst[i];
    }
}

fn r_all(v: &mut [ValId], subst: &[ValId]) {
    let mut k = 0;
    while k < v.len() {
        r(&mut v[k], subst);
        k += 1;
    }
}

/// Rewrite every *use* through `subst` (`subst[v] = replacement`); defs untouched.
pub fn instr_subst_uses(i: &mut SsaInstr, subst: &[ValId]) {
    match i {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
        SsaInstr::BoxI64 { src, .. } | SsaInstr::UnboxI64 { src, .. } => r(src, subst),
        SsaInstr::Add { lhs, rhs, .. }
        | SsaInstr::Sub { lhs, rhs, .. }
        | SsaInstr::Mul { lhs, rhs, .. }
        | SsaInstr::IntDiv { lhs, rhs, .. }
        | SsaInstr::IntRem { lhs, rhs, .. }
        | SsaInstr::CmpEq { lhs, rhs, .. }
        | SsaInstr::CmpLt { lhs, rhs, .. } => {
            r(lhs, subst);
            r(rhs, subst);
        }
        SsaInstr::MakeTuple { elems, .. } => r_all(elems, subst),
        SsaInstr::TupleGet { tuple, .. } => r(tuple, subst),
        SsaInstr::MakeCons { head, tail, .. } => {
            r(head, subst);
            r(tail, subst);
        }
        SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => r(list, subst),
        SsaInstr::CallDirect { args, .. } | SsaInstr::CallBif { args, .. } | SsaInstr::Prim { args, .. } => {
            r_all(args, subst)
        }
        SsaInstr::MakeFun { free, .. } => r_all(free, subst),
        SsaInstr::CallFun { fun_val, args, .. } => {
            r(fun_val, subst);
            r_all(args, subst);
        }
        SsaInstr::CallApply { mod_val, fun_val, args, .. } => {
            r(mod_val, subst);
            r(fun_val, subst);
            r_all(args, subst);
        }
        SsaInstr::Send { pid, msg, .. } => {
            r(pid, subst);
            r(msg, subst);
        }
        SsaInstr::RecvWait { timeout, .. } => {
            if let Some(t) = timeout {
                r(t, subst);
            }
        }
    }
}

pub fn term_subst_uses(t: &mut SsaTerm, subst: &[ValId]) {
    match t {
        SsaTerm::Return(v) => r_all(v, subst),
        SsaTerm::Jump { args, .. } => r_all(args, subst),
        SsaTerm::Branch { cond, then_args, else_args, .. } => {
            r(cond, subst);
            r_all(then_args, subst);
            r_all(else_args, subst);
        }
        SsaTerm::Switch { val, cases, default_args, .. } => {
            r(val, subst);
            let mut k = 0;
            while k < cases.len() {
                r_all(&mut cases[k].args, subst);
                k += 1;
            }
            r_all(default_args, subst);
        }
        SsaTerm::TailCallDirect { args, .. } | SsaTerm::TailCallBif { args, .. } => r_all(args, subst),
        SsaTerm::TailCallApply { mod_val, fun_val, args } => {
            r(mod_val, subst);
            r(fun_val, subst);
            r_all(args, subst);
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            r(fun_val, subst);
            r_all(args, subst);
        }
        SsaTerm::Raise { reason, .. } => r(reason, subst),
        SsaTerm::Unreachable => {}
    }
}

/// Rename *defs* through `map` (used when cloning code with fresh value numbers).
pub fn instr_subst_defs(i: &mut SsaInstr, map: &[ValId]) {
    match i {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
        | SsaInstr::ConstLiteral { dst, .. }
        | SsaInstr::BoxI64 { dst, .. }
        | SsaInstr::UnboxI64 { dst, .. }
        | SsaInstr::Add { dst, .. }
        | SsaInstr::Sub { dst, .. }
        | SsaInstr::Mul { dst, .. }
        | SsaInstr::IntDiv { dst, .. }
        | SsaInstr::IntRem { dst, .. }
        | SsaInstr::CmpEq { dst, .. }
        | SsaInstr::CmpLt { dst, .. }
        | SsaInstr::MakeTuple { dst, .. }
        | SsaInstr::TupleGet { dst, .. }
        | SsaInstr::MakeCons { dst, .. }
        | SsaInstr::ConsHead { dst, .. }
        | SsaInstr::ConsTail { dst, .. }
        | SsaInstr::CallBif { dst, .. }
        | SsaInstr::CallApply { dst, .. }
        | SsaInstr::MakeFun { dst, .. }
        | SsaInstr::CallFun { dst, .. }
        | SsaInstr::Send { dst, .. } => r(dst, map),
        SsaInstr::RecvPeek { dst, has_msg } => {
            r(dst, map);
            r(has_msg, map);
        }
        SsaInstr::CallDirect { dsts, .. } | SsaInstr::Prim { dsts, .. } => r_all(dsts, map),
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
    }
}

/// Side-effect-free guard / data primitives (never raise when `fail: None`, never touch
/// the mailbox, match contexts or process state).
pub fn is_pure_prim(op: &PrimOp) -> bool {
    matches!(
        op,
        PrimOp::TypeTest(_)
            | PrimOp::IsFunctionArity
            | PrimOp::TestArity(_)
            | PrimOp::IsTaggedTuple { .. }
            | PrimOp::IsNativeRecord(_)
            | PrimOp::Cmp(_)
            | PrimOp::FloatCmp(_)
            | PrimOp::FloatBox
            | PrimOp::FloatUnbox
            | PrimOp::IntBitOp(_)
    )
}

/// `true` when `i` has no observable effect besides defining its results and cannot
/// raise, trap, yield or branch. Such instructions may be deleted when dead.
pub fn is_pure(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::CmpEq { .. }
        | SsaInstr::CmpLt { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::MakeFun { .. }
        | SsaInstr::TupleGet { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. } => true,
        SsaInstr::Prim { op, fail: None, .. } => is_pure_prim(op),
        _ => false,
    }
}

/// Instructions that call into the runtime / other code on their main path: values live
/// across them must be spilled (BEAM code keeps no callee-saved registers). This is *exactly*
/// the backend's `lower_rt::instr_forces_spill` (single source of truth), so register
/// allocation witnesses computed against it (`regcheck`, `beamc-oracle`'s IRC) agree with
/// `mach::validate_regalloc`: e.g. `MakeFun`, `FloatUnbox`, `FloatArith`, `IsFunctionArity`,
/// binary type tests and generic `Term` division are runtime calls there.
pub fn is_call_like(f: &SsaFunction, i: &SsaInstr) -> bool {
    crate::lower_rt::instr_forces_spill(f, i)
}

/// `is_call_like` with the function's match-context webs (`lower_rt::bs_webs`) computed once
/// by the caller: `is_call_like` recomputes them (a whole-function liveness) for every binary
/// match primitive, which made per-instruction scans cubic on large `select_val` functions.
pub fn is_call_like_w(f: &SsaFunction, webs: &crate::lower_rt::BsWebs, i: &SsaInstr) -> bool {
    crate::lower_rt::instr_forces_spill_w(f, webs, i)
}

/// Tail-call terminators whose result is produced by code core cannot see.
pub fn is_opaque_tail(t: &SsaTerm) -> bool {
    matches!(t, SsaTerm::TailCallApply { .. } | SsaTerm::TailCallFun { .. } | SsaTerm::TailCallBif { .. })
}

pub fn instr_count(f: &SsaFunction) -> usize {
    let mut n = 0;
    let mut b = 0;
    while b < f.blocks.len() {
        n += f.blocks[b].instrs.len() + 1;
        b += 1;
    }
    n
}
