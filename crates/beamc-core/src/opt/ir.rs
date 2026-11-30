//! Def/use enumeration, operand renaming and effect classification for `SsaInstr`/`SsaTerm`.

use crate::ssa::{BlockId, SsaInstr, SsaTerm, ValId};
use alloc::vec::Vec;

/// Values defined by `i` (in order).
pub fn instr_defs(i: &SsaInstr, out: &mut Vec<ValId>) {
    match i {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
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
        | SsaInstr::Send { dst, .. } => out.push(*dst),
        SsaInstr::RecvPeek { dst, has_msg } => {
            out.push(*dst);
            out.push(*has_msg);
        }
        SsaInstr::CallDirect { dsts, .. } => {
            let mut k = 0;
            while k < dsts.len() {
                out.push(dsts[k]);
                k += 1;
            }
        }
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
        SsaInstr::CallDirect { args, .. } | SsaInstr::CallBif { args, .. } => push_all(args, out),
        SsaInstr::CallApply {
            mod_val,
            fun_val,
            args,
            ..
        } => {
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
        SsaTerm::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            out.push(*cond);
            push_all(then_args, out);
            push_all(else_args, out);
        }
        SsaTerm::TailCallDirect { args, .. } => push_all(args, out),
        SsaTerm::Raise { reason, .. } => out.push(*reason),
        SsaTerm::Unreachable => {}
    }
}

/// The side exit (`fail`/`overflow`/`exc`/`timeout_bb`) of an instruction, if any.
/// Side exits never carry block arguments.
pub fn instr_side_exit(i: &SsaInstr) -> Option<BlockId> {
    match i {
        SsaInstr::UnboxI64 { fail, .. }
        | SsaInstr::IntDiv { fail, .. }
        | SsaInstr::IntRem { fail, .. } => Some(*fail),
        SsaInstr::Add { overflow, .. }
        | SsaInstr::Sub { overflow, .. }
        | SsaInstr::Mul { overflow, .. } => *overflow,
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. } => *exc,
        SsaInstr::RecvWait { timeout_bb, .. } => *timeout_bb,
        _ => None,
    }
}

pub fn set_side_exit(i: &mut SsaInstr, nb: BlockId) {
    match i {
        SsaInstr::UnboxI64 { fail, .. }
        | SsaInstr::IntDiv { fail, .. }
        | SsaInstr::IntRem { fail, .. } => *fail = nb,
        SsaInstr::Add { overflow, .. }
        | SsaInstr::Sub { overflow, .. }
        | SsaInstr::Mul { overflow, .. } => {
            if overflow.is_some() {
                *overflow = Some(nb);
            }
        }
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. } => {
            if exc.is_some() {
                *exc = Some(nb);
            }
        }
        SsaInstr::RecvWait { timeout_bb, .. } => {
            if timeout_bb.is_some() {
                *timeout_bb = Some(nb);
            }
        }
        _ => {}
    }
}

/// Normal-control successors of a terminator.
pub fn term_succs(t: &SsaTerm, out: &mut Vec<BlockId>) {
    match t {
        SsaTerm::Jump { target, .. } => out.push(*target),
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            out.push(*then_bb);
            out.push(*else_bb);
        }
        _ => {}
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
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            if *then_bb == from {
                *then_bb = to;
            }
            if *else_bb == from {
                *else_bb = to;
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
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            *then_bb = BlockId(map[then_bb.0 as usize]);
            *else_bb = BlockId(map[else_bb.0 as usize]);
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
        SsaInstr::CallDirect { args, .. } | SsaInstr::CallBif { args, .. } => r_all(args, subst),
        SsaInstr::CallApply {
            mod_val,
            fun_val,
            args,
            ..
        } => {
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
        SsaTerm::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            r(cond, subst);
            r_all(then_args, subst);
            r_all(else_args, subst);
        }
        SsaTerm::TailCallDirect { args, .. } => r_all(args, subst),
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
        | SsaInstr::Send { dst, .. } => r(dst, map),
        SsaInstr::RecvPeek { dst, has_msg } => {
            r(dst, map);
            r(has_msg, map);
        }
        SsaInstr::CallDirect { dsts, .. } => r_all(dsts, map),
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
    }
}

/// `true` when `i` has no observable effect besides defining its results and cannot
/// raise, trap, yield, allocate observably or branch. Such instructions may be deleted
/// when dead, deduplicated (GVN) and hoisted (LICM) *if* `is_speculatable` also holds.
pub fn is_pure(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::CmpEq { .. }
        | SsaInstr::CmpLt { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::TupleGet { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. } => true,
        _ => false,
    }
}

pub fn is_call_like(i: &SsaInstr) -> bool {
    matches!(
        i,
        SsaInstr::CallDirect { .. }
            | SsaInstr::CallBif { .. }
            | SsaInstr::CallApply { .. }
            | SsaInstr::Send { .. }
            | SsaInstr::RecvPeek { .. }
            | SsaInstr::RecvWait { .. }
            | SsaInstr::RecvRemove
    )
}

pub fn instr_count(f: &crate::ssa::SsaFunction) -> usize {
    let mut n = 0;
    let mut b = 0;
    while b < f.blocks.len() {
        n += f.blocks[b].instrs.len() + 1;
        b += 1;
    }
    n
}
