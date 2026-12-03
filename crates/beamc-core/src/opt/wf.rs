//! Structural well-formedness + typing of `SsaProgram` (the IR contract every opt pass
//! must preserve). Run on the input and after every pass; a failure after a pass makes
//! `optimize_program` fall back to the unoptimized program (never miscompile).

use super::cfg::{self, DefSite};
use super::ir;
use crate::ssa::{
    BlockId, CallConv, FuncId, InlineBif, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm,
    ValId, ValType,
};
use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

fn err(msg: &str, f: u32) -> CompileError {
    let mut s = String::from(msg);
    s.push_str(" (func ");
    push_u32(&mut s, f);
    s.push(')');
    CompileError::new("opt_wf", s)
}

pub fn push_u32(s: &mut String, v: u32) {
    let mut digits = [0u8; 10];
    let mut n = v;
    let mut k = 0;
    if n == 0 {
        s.push('0');
    } else {
        while n > 0 {
            digits[k] = (n % 10) as u8;
            n /= 10;
            k += 1;
        }
        while k > 0 {
            k -= 1;
            s.push((b'0' + digits[k]) as char);
        }
    }
}

pub fn check_program(p: &SsaProgram) -> Result<(), CompileError> {
    let mut i = 0;
    while i < p.functions.len() {
        check_function(p, i)?;
        i += 1;
    }
    check_program_globals(p)
}

/// The whole-program part of `check_program` (ABI of address-taken / exported
/// functions); `check_program` = `check_function` on every function, then this. Lets the
/// driver run the per-function checks on several cores.
pub fn check_program_globals(p: &SsaProgram) -> Result<(), CompileError> {
    let at = super::callgraph::address_taken(p);
    let mut f = 0;
    while f < p.functions.len() {
        if at.contains(f) && p.functions[f].conv != CallConv::Boxed {
            return Err(err("address-taken function must use the Boxed ABI", f as u32));
        }
        f += 1;
    }
    let mut e = 0;
    while e < p.exports.len() {
        let fid = p.exports[e].3;
        if fid.0 as usize >= p.functions.len() {
            return Err(err("export refers to unknown function", fid.0));
        }
        if p.functions[fid.0 as usize].conv != CallConv::Boxed {
            return Err(err("exported function must use the Boxed ABI", fid.0));
        }
        e += 1;
    }
    Ok(())
}

struct Ctx<'a> {
    p: &'a SsaProgram,
    f: &'a SsaFunction,
    fid: u32,
}

impl<'a> Ctx<'a> {
    fn ty(&self, v: ValId) -> Result<ValType, CompileError> {
        if (v.0 as usize) < self.f.val_types.len() {
            Ok(self.f.val_types[v.0 as usize])
        } else {
            Err(err("value id out of range", self.fid))
        }
    }

    fn want(&self, v: ValId, t: ValType) -> Result<(), CompileError> {
        if self.ty(v)? == t {
            Ok(())
        } else {
            Err(err("operand type mismatch", self.fid))
        }
    }

    fn want_all(&self, vs: &[ValId], t: ValType) -> Result<(), CompileError> {
        let mut k = 0;
        let mut ok = true;
        while k < vs.len() {
            if (vs[k].0 as usize) >= self.f.val_types.len()
                || self.f.val_types[vs[k].0 as usize] != t
            {
                ok = false;
            }
            k += 1;
        }
        if ok {
            Ok(())
        } else {
            Err(err("operand list type mismatch", self.fid))
        }
    }

    fn side_target(&self, b: BlockId) -> Result<(), CompileError> {
        let i = b.0 as usize;
        if i >= self.f.blocks.len() {
            Err(err("side-exit target out of range", self.fid))
        } else if !self.f.blocks[i].params.is_empty() {
            Err(err(
                "side-exit target must not take block parameters",
                self.fid,
            ))
        } else {
            Ok(())
        }
    }

    fn edge(&self, b: BlockId, args: &[ValId]) -> Result<(), CompileError> {
        let i = b.0 as usize;
        if i >= self.f.blocks.len() {
            return Err(err("branch target out of range", self.fid));
        }
        let ps = &self.f.blocks[i].params;
        if ps.len() != args.len() {
            return Err(err("block argument count mismatch", self.fid));
        }
        let mut k = 0;
        let mut ok = true;
        while k < ps.len() {
            if self.ty(args[k])? != self.ty(ps[k])? {
                ok = false;
            }
            k += 1;
        }
        if ok {
            Ok(())
        } else {
            Err(err("block argument type mismatch", self.fid))
        }
    }

    fn callee(&self, c: FuncId, args: &[ValId]) -> Result<&'a SsaFunction, CompileError> {
        if c.0 as usize >= self.p.functions.len() {
            return Err(err("callee out of range", self.fid));
        }
        let g = &self.p.functions[c.0 as usize];
        if g.param_types.len() != args.len() {
            return Err(err("call argument count mismatch", self.fid));
        }
        let mut k = 0;
        let mut ok = true;
        while k < args.len() {
            if self.ty(args[k])? != g.param_types[k] {
                ok = false;
            }
            k += 1;
        }
        if ok {
            Ok(g)
        } else {
            Err(err("call argument type mismatch", self.fid))
        }
    }

    fn int_like(&self, t: ValType) -> bool {
        t == ValType::Term || t == ValType::I64
    }

    fn instr(&self, i: &SsaInstr) -> Result<(), CompileError> {
        if let Some(t) = ir::instr_side_exit(i) {
            self.side_target(t)?;
        }
        match i {
            SsaInstr::ConstSmall { dst, val } => {
                let t = self.ty(*dst)?;
                if !self.int_like(t) || crate::abi::encode_small(*val).is_none() {
                    return Err(err("bad ConstSmall", self.fid));
                }
            }
            SsaInstr::ConstAtom { dst, .. } | SsaInstr::ConstNil { dst } => {
                self.want(*dst, ValType::Term)?
            }
            SsaInstr::ConstFloatBits { dst, .. } => {
                let t = self.ty(*dst)?;
                if t != ValType::F64 && t != ValType::Term {
                    return Err(err("bad ConstFloatBits", self.fid));
                }
            }
            SsaInstr::BoxI64 { dst, src } => {
                self.want(*dst, ValType::Term)?;
                self.want(*src, ValType::I64)?;
            }
            SsaInstr::UnboxI64 { dst, src, .. } => {
                self.want(*dst, ValType::I64)?;
                self.want(*src, ValType::Term)?;
            }
            SsaInstr::Add { dst, lhs, rhs, .. }
            | SsaInstr::Sub { dst, lhs, rhs, .. }
            | SsaInstr::Mul { dst, lhs, rhs, .. }
            | SsaInstr::IntDiv { dst, lhs, rhs, .. }
            | SsaInstr::IntRem { dst, lhs, rhs, .. } => {
                let t = self.ty(*dst)?;
                if !self.int_like(t) {
                    return Err(err("arithmetic on non-integer type", self.fid));
                }
                self.want(*lhs, t)?;
                self.want(*rhs, t)?;
            }
            SsaInstr::CmpEq { dst, lhs, rhs } | SsaInstr::CmpLt { dst, lhs, rhs } => {
                let t = self.ty(*dst)?;
                if t != ValType::Bool && t != ValType::Term {
                    return Err(err("comparison result must be Bool or Term", self.fid));
                }
                let lt = self.ty(*lhs)?;
                if lt == ValType::RawHeapPtr {
                    return Err(err("comparison of raw pointer", self.fid));
                }
                self.want(*rhs, lt)?;
            }
            SsaInstr::MakeTuple { dst, elems, .. } => {
                self.want(*dst, ValType::Term)?;
                self.want_all(elems, ValType::Term)?;
            }
            SsaInstr::TupleGet { dst, tuple, .. } => {
                self.want(*dst, ValType::Term)?;
                self.want(*tuple, ValType::Term)?;
            }
            SsaInstr::MakeCons { dst, head, tail } => {
                self.want(*dst, ValType::Term)?;
                self.want(*head, ValType::Term)?;
                self.want(*tail, ValType::Term)?;
            }
            SsaInstr::ConsHead { dst, list } | SsaInstr::ConsTail { dst, list } => {
                self.want(*dst, ValType::Term)?;
                self.want(*list, ValType::Term)?;
            }
            SsaInstr::CallDirect {
                dsts, callee, args, ..
            } => {
                let g = self.callee(*callee, args)?;
                if g.ret_types.len() != dsts.len() {
                    return Err(err("call result count mismatch", self.fid));
                }
                let mut k = 0;
                while k < dsts.len() {
                    if self.ty(dsts[k])? != g.ret_types[k] {
                        return Err(err("call result type mismatch", self.fid));
                    }
                    k += 1;
                }
            }
            SsaInstr::CallBif { dst, args, .. } => {
                self.want(*dst, ValType::Term)?;
                self.want_all(args, ValType::Term)?;
            }
            SsaInstr::CallApply {
                dst,
                mod_val,
                fun_val,
                args,
                ..
            } => {
                self.want(*dst, ValType::Term)?;
                self.want(*mod_val, ValType::Term)?;
                self.want(*fun_val, ValType::Term)?;
                self.want_all(args, ValType::Term)?;
            }
            SsaInstr::Send { dst, pid, msg, .. } => {
                self.want(*dst, ValType::Term)?;
                self.want(*pid, ValType::Term)?;
                self.want(*msg, ValType::Term)?;
            }
            SsaInstr::RecvPeek { dst, has_msg } => {
                self.want(*dst, ValType::Term)?;
                let t = self.ty(*has_msg)?;
                if t != ValType::Bool && t != ValType::Term {
                    return Err(err("bad RecvPeek flag type", self.fid));
                }
            }
            SsaInstr::RecvWait { timeout, .. } => {
                if let Some(t) = timeout {
                    self.ty(*t)?;
                }
            }
            SsaInstr::RecvRemove
            | SsaInstr::RedsCheck { .. }
            | SsaInstr::HeapCheck { .. }
            | SsaInstr::Line { .. } => {}
            SsaInstr::ConstLiteral { dst, lit } => {
                self.want(*dst, ValType::Term)?;
                if *lit as usize >= self.p.literals.len() {
                    return Err(err("literal index out of range", self.fid));
                }
            }
            SsaInstr::MakeFun { dst, callee, free } => {
                self.want(*dst, ValType::Term)?;
                self.want_all(free, ValType::Term)?;
                if callee.0 as usize >= self.p.functions.len() {
                    return Err(err("MakeFun callee out of range", self.fid));
                }
            }
            SsaInstr::CallFun { dst, fun_val, args, .. } => {
                self.want(*dst, ValType::Term)?;
                self.want(*fun_val, ValType::Term)?;
                self.want_all(args, ValType::Term)?;
            }
            SsaInstr::Prim { op, dsts, args, .. } => {
                let mut k = 0;
                while k < dsts.len() {
                    self.ty(dsts[k])?;
                    k += 1;
                }
                k = 0;
                while k < args.len() {
                    self.ty(args[k])?;
                    k += 1;
                }
                match op {
                    PrimOp::Bif {
                        bif:
                            InlineBif::TupleSize
                            | InlineBif::ByteSize
                            | InlineBif::BitSize
                            | InlineBif::MathSqrt,
                        ..
                    } => {
                        if dsts.len() != 1 {
                            return Err(err("fact-producing BIF requires one result", self.fid));
                        }
                        self.want(dsts[0], ValType::Term)?;
                    }
                    PrimOp::TypeTest(_) | PrimOp::Cmp(_) if dsts.len() == 1 => {
                        let t = self.ty(dsts[0])?;
                        if t != ValType::Bool && t != ValType::Term {
                            return Err(err("comparison result must be Bool or Term", self.fid));
                        }
                    }
                    PrimOp::FloatBox | PrimOp::BsGet { .. } if dsts.len() == 1 => {
                        self.want(dsts[0], ValType::Term)?;
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    fn term(&self, t: &SsaTerm) -> Result<(), CompileError> {
        match t {
            SsaTerm::Return(vs) => {
                if vs.len() != self.f.ret_types.len() {
                    return Err(err("return arity mismatch", self.fid));
                }
                let mut k = 0;
                while k < vs.len() {
                    if self.ty(vs[k])? != self.f.ret_types[k] {
                        return Err(err("return type mismatch", self.fid));
                    }
                    k += 1;
                }
            }
            SsaTerm::Jump { target, args } => self.edge(*target, args)?,
            SsaTerm::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let ct = self.ty(*cond)?;
                if ct != ValType::Bool && ct != ValType::Term {
                    return Err(err("branch condition must be Bool or Term", self.fid));
                }
                self.edge(*then_bb, then_args)?;
                self.edge(*else_bb, else_args)?;
            }
            SsaTerm::TailCallDirect { callee, args } => {
                let g = self.callee(*callee, args)?;
                if g.ret_types != self.f.ret_types {
                    return Err(err("tail call return convention mismatch", self.fid));
                }
            }
            SsaTerm::Raise { reason, .. } => self.want(*reason, ValType::Term)?,
            SsaTerm::Unreachable => {}
            SsaTerm::Switch { val, cases, default, default_args, .. } => {
                self.ty(*val)?;
                let mut k = 0;
                while k < cases.len() {
                    self.edge(cases[k].target, &cases[k].args)?;
                    k += 1;
                }
                self.edge(*default, default_args)?;
            }
            SsaTerm::TailCallApply { mod_val, fun_val, args } => {
                self.want(*mod_val, ValType::Term)?;
                self.want(*fun_val, ValType::Term)?;
                self.want_all(args, ValType::Term)?;
            }
            SsaTerm::TailCallFun { fun_val, args } => {
                self.want(*fun_val, ValType::Term)?;
                self.want_all(args, ValType::Term)?;
            }
            SsaTerm::TailCallBif { args, .. } => self.want_all(args, ValType::Term)?,
        }
        Ok(())
    }
}

pub fn check_function(p: &SsaProgram, idx: usize) -> Result<(), CompileError> {
    let f = &p.functions[idx];
    let fid = idx as u32;
    if f.id.0 != fid {
        return Err(err("function id does not match its index", fid));
    }
    if f.blocks.is_empty() {
        return Err(err("function has no blocks", fid));
    }
    let cx = Ctx { p, f, fid };
    let entry = &f.blocks[0];
    if entry.params.len() != f.param_types.len() {
        return Err(err("entry block params do not match param_types", fid));
    }
    let mut k = 0;
    while k < entry.params.len() {
        if cx.ty(entry.params[k])? != f.param_types[k] {
            return Err(err("entry param type mismatch", fid));
        }
        k += 1;
    }
    // Per-block typing (no early return from nested loops: Aeneas subset).
    let mut res: Result<(), CompileError> = Ok(());
    let mut b = 0;
    while b < f.blocks.len() && res.is_ok() {
        let blk = &f.blocks[b];
        if blk.id.0 as usize != b {
            res = Err(err("block id does not match its index", fid));
        }
        let mut i = 0;
        while i < blk.instrs.len() && res.is_ok() {
            res = cx.instr(&blk.instrs[i]);
            i += 1;
        }
        if res.is_ok() {
            res = cx.term(&blk.term);
        }
        b += 1;
    }
    res?;
    // Single definition + dominance of every use.
    let defs = cfg::def_sites(f);
    if defs.len() != f.val_types.len() {
        return Err(err("value defined beyond val_types", fid));
    }
    let mut v = 0;
    while v < defs.len() {
        if defs[v] == DefSite::Multi {
            return Err(err("value defined more than once", fid));
        }
        v += 1;
    }
    let sg = cfg::build_seg(f);
    let mut uses: Vec<ValId> = Vec::new();
    let mut bad: Option<&'static str> = None;
    b = 0;
    while b < f.blocks.len() && bad.is_none() {
        if sg.block_reachable(b) {
            let blk = &f.blocks[b];
            let mut i = 0;
            while i < blk.instrs.len() && bad.is_none() {
                uses.clear();
                ir::instr_uses(&blk.instrs[i], &mut uses);
                if !all_dominated(f, &defs, &sg, &uses, b as u32, i as u32) {
                    bad = Some("use not dominated by its definition");
                }
                i += 1;
            }
            uses.clear();
            ir::term_uses(&blk.term, &mut uses);
            if bad.is_none()
                && !all_dominated(f, &defs, &sg, &uses, b as u32, blk.instrs.len() as u32)
            {
                bad = Some("terminator use not dominated by its definition");
            }
        }
        b += 1;
    }
    if let Some(m) = bad {
        return Err(err(m, fid));
    }
    Ok(())
}

fn all_dominated(
    f: &SsaFunction,
    defs: &[DefSite],
    sg: &cfg::SegCfg,
    uses: &[ValId],
    ub: u32,
    ui: u32,
) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < uses.len() {
        let i = uses[k].0 as usize;
        if i >= defs.len() || !sg.available(f, defs[i], ub, ui) {
            ok = false;
        }
        k += 1;
    }
    ok
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::{BsKind, CmpOp, SsaBlock, TypeTest};
    use alloc::vec;

    fn check_prim(op: PrimOp, args: &[ValType], results: &[ValType]) -> Result<(), CompileError> {
        let params: Vec<_> = (0..args.len()).map(|i| ValId(i as u32)).collect();
        let dsts = (args.len()..args.len() + results.len())
            .map(|i| ValId(i as u32))
            .collect();
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: args.len() as u16,
            conv: CallConv::Boxed,
            param_types: args.to_vec(),
            ret_types: vec![],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: params.clone(),
                instrs: vec![SsaInstr::Prim {
                    dsts,
                    op,
                    args: params,
                    fail: None,
                }],
                term: SsaTerm::Return(vec![]),
            }],
            val_types: [args, results].concat(),
        };
        check_program(&SsaProgram {
            functions: vec![f],
            ..SsaProgram::default()
        })
    }

    #[test]
    fn fact_producing_bifs_require_one_term_result() {
        for bif in [
            InlineBif::TupleSize,
            InlineBif::ByteSize,
            InlineBif::BitSize,
            InlineBif::MathSqrt,
        ] {
            let op = PrimOp::Bif {
                bif,
                mod_atom: 0,
                fun_atom: 0,
            };
            let args = [ValType::Term];
            assert!(check_prim(op.clone(), &args, &[ValType::Term]).is_ok());
            assert!(check_prim(op.clone(), &args, &[]).is_err());
            assert!(check_prim(op.clone(), &args, &[ValType::Term, ValType::Term]).is_err());
            assert!(check_prim(op, &args, &[ValType::Bool]).is_err());
        }
    }

    #[test]
    fn comparison_results_allow_bool_term_and_resultless_guards() {
        for (op, args) in [
            (PrimOp::TypeTest(TypeTest::Float), &[ValType::Term][..]),
            (PrimOp::Cmp(CmpOp::Eq), &[ValType::Term, ValType::Term][..]),
        ] {
            assert!(check_prim(op.clone(), args, &[]).is_ok());
            assert!(check_prim(op.clone(), args, &[ValType::Bool]).is_ok());
            assert!(check_prim(op.clone(), args, &[ValType::Term]).is_ok());
            assert!(check_prim(op, args, &[ValType::I64]).is_err());
        }
    }

    #[test]
    fn float_box_and_bitstring_get_write_term_results() {
        for (op, args) in [
            (PrimOp::FloatBox, &[ValType::F64][..]),
            (
                PrimOp::BsGet {
                    kind: BsKind::Integer,
                    unit: 1,
                    flags: 0,
                },
                &[ValType::Term, ValType::Term][..],
            ),
        ] {
            assert!(check_prim(op.clone(), args, &[ValType::Term]).is_ok());
            assert!(check_prim(op, args, &[ValType::F64]).is_err());
        }
    }
}
