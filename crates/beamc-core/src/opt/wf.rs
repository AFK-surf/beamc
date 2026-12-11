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
    crate::beam::reader::push_u64(s, v as u64);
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
    while f < p.functions.len() && (!at.contains(f) || p.functions[f].conv == CallConv::Boxed) {
        f += 1;
    }
    if f < p.functions.len() {
        return Err(err("address-taken function must use the Boxed ABI", f as u32));
    }
    let mut e = 0;
    while e < p.exports.len() && boxed_export(p, p.exports[e].3) {
        e += 1;
    }
    if e < p.exports.len() {
        let fid = p.exports[e].3;
        if fid.0 as usize >= p.functions.len() {
            return Err(err("export refers to unknown function", fid.0));
        }
        return Err(err("exported function must use the Boxed ABI", fid.0));
    }
    // An export's arity is its function's parameter count (`entryShapes.exports`).
    let mut x = 0;
    while x < p.exports.len()
        && p.functions[p.exports[x].3 .0 as usize].param_types.len() == p.exports[x].2 as usize
    {
        x += 1;
    }
    if x < p.exports.len() {
        return Err(err("export arity differs from its function's parameter count", p.exports[x].3 .0));
    }
    // Every BIF call names its module / function by an index into the atom table.
    let n = p.atom_table.len();
    let mut g = 0;
    while g < p.functions.len() {
        if !function_atoms_below(&p.functions[g], n) {
            return Err(err("BIF atom index out of range", g as u32));
        }
        g += 1;
    }
    // A match context may be passed only to a parameter that accepts one (`ctx_params`).
    match super::ctx_params::first_bad_ctx_call(p) {
        Some(caller) => Err(err("binary match context passed to a parameter that does not accept one", caller as u32)),
        None => Ok(()),
    }
}

fn atoms_below(mod_atom: u32, fun_atom: u32, n: usize) -> bool {
    (mod_atom as usize) < n && (fun_atom as usize) < n
}

fn instr_atoms_below(i: &SsaInstr, n: usize) -> bool {
    match i {
        SsaInstr::CallBif { mod_atom, fun_atom, .. } => atoms_below(*mod_atom, *fun_atom, n),
        SsaInstr::Prim { op: PrimOp::Bif { mod_atom, fun_atom, .. }, .. } => {
            atoms_below(*mod_atom, *fun_atom, n)
        }
        _ => true,
    }
}

fn term_atoms_below(t: &SsaTerm, n: usize) -> bool {
    match t {
        SsaTerm::TailCallBif { mod_atom, fun_atom, .. } => atoms_below(*mod_atom, *fun_atom, n),
        _ => true,
    }
}

fn block_atoms_below(b: &crate::ssa::SsaBlock, n: usize) -> bool {
    let mut ok = term_atoms_below(&b.term, n);
    let mut k = 0;
    while ok && k < b.instrs.len() {
        ok = instr_atoms_below(&b.instrs[k], n);
        k += 1;
    }
    ok
}

/// Every `CallBif` / `TailCallBif` / `PrimOp::Bif` atom index of `f` is below `n`.
fn function_atoms_below(f: &SsaFunction, n: usize) -> bool {
    let mut ok = true;
    let mut b = 0;
    while ok && b < f.blocks.len() {
        ok = block_atoms_below(&f.blocks[b], n);
        b += 1;
    }
    ok
}

fn boxed_export(p: &SsaProgram, fid: FuncId) -> bool {
    let index = fid.0 as usize;
    index < p.functions.len() && p.functions[index].conv == CallConv::Boxed
}

#[derive(Clone, Copy)]
struct Ctx<'a> {
    p: &'a SsaProgram,
    f: &'a SsaFunction,
    fid: u32,
}

impl<'a> Ctx<'a> {
    fn ty(self, v: ValId) -> Result<ValType, CompileError> {
        if (v.0 as usize) < self.f.val_types.len() {
            Ok(self.f.val_types[v.0 as usize])
        } else {
            Err(err("value id out of range", self.fid))
        }
    }

    fn want(self, v: ValId, t: ValType) -> Result<(), CompileError> {
        self.want_type(v, t, "operand type mismatch")
    }

    fn want_type(self, v: ValId, t: ValType, message: &'static str) -> Result<(), CompileError> {
        if self.ty(v)? == t {
            Ok(())
        } else {
            Err(err(message, self.fid))
        }
    }

    /// A dynamic tail call (apply / fun / BIF) returns one Term to this function's caller,
    /// so this function must return exactly `[Term]`.
    fn dynamic_tail(&self) -> Result<(), CompileError> {
        if !one_term(&self.f.ret_types) {
            return Err(err("dynamic tail call in a function that does not return one Term", self.fid));
        }
        Ok(())
    }

    fn want_types(
        self,
        values: &[ValId],
        types: &[ValType],
        message: &'static str,
    ) -> Result<(), CompileError> {
        let actual = &self.f.val_types;
        let mut k = 0;
        let mut bad = false;
        while k < values.len() && !bad {
            let value = values[k].0 as usize;
            if value >= actual.len() || actual[value] != types[k] {
                bad = true;
            } else {
                k += 1;
            }
        }
        if bad {
            self.want_type(values[k], types[k], message)
        } else {
            Ok(())
        }
    }

    fn want_value_ids(self, values: &[ValId]) -> Result<(), CompileError> {
        let mut k = 0;
        let mut valid = true;
        while k < values.len() && valid {
            valid = (values[k].0 as usize) < self.f.val_types.len();
            k += 1;
        }
        if valid {
            Ok(())
        } else {
            Err(err("value id out of range", self.fid))
        }
    }

    fn want_all(self, vs: &[ValId], t: ValType) -> Result<(), CompileError> {
        let types = &self.f.val_types;
        let mut k = 0;
        let mut ok = true;
        while k < vs.len() {
            let value = vs[k].0 as usize;
            if value >= types.len() || types[value] != t {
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

    fn side_target(self, b: BlockId) -> Result<(), CompileError> {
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

    fn edge(self, b: BlockId, args: &[ValId]) -> Result<(), CompileError> {
        let i = b.0 as usize;
        if i >= self.f.blocks.len() {
            return Err(err("branch target out of range", self.fid));
        }
        let ps = &self.f.blocks[i].params;
        if ps.len() != args.len() {
            return Err(err("block argument count mismatch", self.fid));
        }
        let types = &self.f.val_types;
        let mut k = 0;
        let mut valid = true;
        let mut ok = true;
        while k < ps.len() && valid {
            let arg = args[k].0 as usize;
            let param = ps[k].0 as usize;
            if arg >= types.len() || param >= types.len() {
                valid = false;
            } else if types[arg] != types[param] {
                ok = false;
            }
            k += 1;
        }
        if !valid {
            Err(err("value id out of range", self.fid))
        } else if ok {
            Ok(())
        } else {
            Err(err("block argument type mismatch", self.fid))
        }
    }

    fn callee(self, c: FuncId, args: &[ValId]) -> Result<(), CompileError> {
        if c.0 as usize >= self.p.functions.len() {
            return Err(err("callee out of range", self.fid));
        }
        let g = &self.p.functions[c.0 as usize];
        if g.param_types.len() != args.len() {
            return Err(err("call argument count mismatch", self.fid));
        }
        if !all_call_args_match(&self.f.val_types, args, &g.param_types, self.fid)? {
            Err(err("call argument type mismatch", self.fid))
        } else {
            Ok(())
        }
    }

    fn int_like(self, t: ValType) -> bool {
        t == ValType::Term || t == ValType::I64
    }

    /// Exactly one result, of type `t`.
    fn one_result(self, dsts: &[ValId], t: ValType) -> Result<(), CompileError> {
        if dsts.len() != 1 {
            return Err(err("Prim result count mismatch", self.fid));
        }
        self.want_type(dsts[0], t, "Prim result type mismatch")
    }

    /// Exactly one result, a truth value: `Bool`, or `Term` (the atoms `true` / `false`), as
    /// for `Cmp`.
    fn one_truth(self, dsts: &[ValId]) -> Result<(), CompileError> {
        if dsts.len() != 1 {
            return Err(err("Prim result count mismatch", self.fid));
        }
        let t = self.ty(dsts[0])?;
        if t != ValType::Bool && t != ValType::Term {
            return Err(err("comparison result must be Bool or Term", self.fid));
        }
        Ok(())
    }

    /// A guard's result: none (the guard is evaluated for nothing; kept as before, see the
    /// `resultless_guards` test), or one truth value.
    fn guard_result(self, dsts: &[ValId]) -> Result<(), CompileError> {
        if dsts.is_empty() {
            Ok(())
        } else {
            self.one_truth(dsts)
        }
    }

    /// Exactly `n` results, all `Term`.
    fn terms(self, dsts: &[ValId], n: usize) -> Result<(), CompileError> {
        if dsts.len() != n {
            return Err(err("Prim result count mismatch", self.fid));
        }
        self.want_all(dsts, ValType::Term)
    }

    /// Operands a `Prim` stores into a term, an exception or a map, and the containers it
    /// reads from, are `Term`s: an unboxed value stored there would come back as a `Term`
    /// destination holding a raw `I64` / `F64`.
    fn term_operands(self, op: &PrimOp, args: &[ValId]) -> Result<(), CompileError> {
        match op {
            PrimOp::TypeTest(_)
            | PrimOp::TupleSetElement { .. }
            | PrimOp::UpdateRecord { .. }
            | PrimOp::MapPutAssoc
            | PrimOp::MapPutExact
            | PrimOp::PutRecord { .. }
            | PrimOp::RawRaise
            | PrimOp::ReRaise
            | PrimOp::Raise { .. }
            | PrimOp::MapGetElements
            | PrimOp::HasMapFields
            | PrimOp::GetRecordElements { .. }
            | PrimOp::GetRecordField { .. }
            | PrimOp::BuildStacktrace => self.want_all(args, ValType::Term),
            _ => Ok(()),
        }
    }

    /// The result count and types of every `PrimOp` not handled by the arity-checking arms of
    /// `instr` (fact-producing and bitwise BIFs, `IntBitOp`). One arm per operation, no
    /// fallback: the kind of value each produces is that of the spec's `Prim.eval`
    /// (`Spec/FullPrim.lean`: `.f64` -> `F64`, `.i64` -> `I64`, a truth value -> `Bool` or
    /// `Term`, any other term -> `Term`) and of the register class the backend gives the
    /// destination.
    fn prim_results(self, op: &PrimOp, dsts: &[ValId], args: &[ValId]) -> Result<(), CompileError> {
        match op {
            // Guards / tests -> a truth value.
            PrimOp::TypeTest(_)
            | PrimOp::IsFunctionArity
            | PrimOp::TestArity(_)
            | PrimOp::IsTaggedTuple { .. }
            | PrimOp::IsNativeRecord(_)
            | PrimOp::IsRecordAccessible(_)
            | PrimOp::Cmp(_)
            | PrimOp::HasMapFields
            | PrimOp::FloatCmp(_)
            | PrimOp::BsTestTail { .. }
            | PrimOp::BsTestUnit { .. }
            | PrimOp::BsEnsureAtLeast { .. }
            | PrimOp::BsEnsureExactly { .. }
            | PrimOp::BsMatchString { .. }
            | PrimOp::BsEqual { .. } => self.guard_result(dsts),
            // Data, exceptions, binaries, BIFs -> one term.
            PrimOp::TupleSetElement { .. }
            | PrimOp::UpdateRecord { .. }
            | PrimOp::MapPutAssoc
            | PrimOp::MapPutExact
            | PrimOp::PutRecord { .. }
            | PrimOp::GetRecordField { .. }
            | PrimOp::CatchValue
            | PrimOp::BuildStacktrace
            | PrimOp::RawRaise
            | PrimOp::FloatBox
            | PrimOp::FloatTrunc { .. }
            | PrimOp::Bif { .. }
            | PrimOp::RecvMarkerReserve
            | PrimOp::BsStartMatch
            | PrimOp::BsGetPosition
            | PrimOp::BsGetTail
            | PrimOp::BsGet { .. }
            | PrimOp::BsInitWritable
            | PrimOp::BsCreateBin { .. } => self.terms(dsts, 1),
            // One value per key.
            PrimOp::MapGetElements => {
                if args.is_empty() {
                    return Err(err("MapGetElements without a map operand", self.fid));
                }
                self.terms(dsts, args.len() - 1)
            }
            PrimOp::GetRecordElements { keys } => self.terms(dsts, keys.len()),
            PrimOp::GetException => self.terms(dsts, 3),
            // Unboxed floats.
            PrimOp::FloatFromTerm
            | PrimOp::FloatUnbox
            | PrimOp::FloatArith(_)
            | PrimOp::FloatArithUnchecked(_) => self.one_result(dsts, ValType::F64),
            PrimOp::IntBitOp(_) => self.one_result(dsts, ValType::I64),
            // No result.
            PrimOp::ReRaise
            | PrimOp::Raise { .. }
            | PrimOp::CheckTimeout
            | PrimOp::RecvNext
            | PrimOp::RecvTimeout
            | PrimOp::RecvMarkerBind
            | PrimOp::RecvMarkerUse
            | PrimOp::RecvMarkerClear
            | PrimOp::BsSetPosition
            | PrimOp::BsSkip { .. } => self.terms(dsts, 0),
            // `[mod, fun, arity]` -> a truth value; the legacy marker `[]` -> nothing.
            PrimOp::NifStart => {
                if args.is_empty() {
                    self.terms(dsts, 0)
                } else {
                    self.one_truth(dsts)
                }
            }
        }
    }

    fn instr(self, i: &SsaInstr) -> Result<(), CompileError> {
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
                self.callee(*callee, args)?;
                let g = &self.p.functions[callee.0 as usize];
                if g.ret_types.len() != dsts.len() {
                    return Err(err("call result count mismatch", self.fid));
                }
                self.want_types(dsts, &g.ret_types, "call result type mismatch")?;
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
            SsaInstr::Prim { op, dsts, args, fail } => {
                self.want_value_ids(dsts)?;
                self.want_value_ids(args)?;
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
                    PrimOp::Bif {
                        bif:
                            InlineBif::Band
                            | InlineBif::Bor
                            | InlineBif::Bxor
                            | InlineBif::Bnot
                            | InlineBif::Bsl
                            | InlineBif::Bsr,
                        ..
                    } => {
                        if dsts.len() != 1 {
                            return Err(err("bitwise BIF requires one result", self.fid));
                        }
                        self.want(dsts[0], ValType::Term)?;
                        let expected_args = if matches!(
                            op,
                            PrimOp::Bif {
                                bif: InlineBif::Bnot,
                                ..
                            }
                        ) {
                            1
                        } else {
                            2
                        };
                        if args.len() != expected_args {
                            return Err(err("bitwise BIF arity mismatch", self.fid));
                        }
                        self.want_all(args, ValType::Term)?;
                    }
                    PrimOp::IntBitOp(bop) => {
                        if fail.is_some() {
                            return Err(err("IntBitOp cannot have a fail edge", self.fid));
                        }
                        if dsts.len() != 1 {
                            return Err(err("IntBitOp requires one result", self.fid));
                        }
                        self.want(dsts[0], ValType::I64)?;
                        let expected_args = match bop {
                            crate::ssa::IntBitOp::Band
                            | crate::ssa::IntBitOp::Bor
                            | crate::ssa::IntBitOp::Bxor => 2,
                            crate::ssa::IntBitOp::Bnot => 1,
                            crate::ssa::IntBitOp::Shl(amt) | crate::ssa::IntBitOp::Sar(amt) => {
                                if *amt > 63 {
                                    return Err(err("IntBitOp shift out of range", self.fid));
                                }
                                1
                            }
                        };
                        if args.len() != expected_args {
                            return Err(err("IntBitOp arity mismatch", self.fid));
                        }
                        self.want_all(args, ValType::I64)?;
                    }
                    _ => {
                        self.term_operands(op, args)?;
                        self.prim_results(op, dsts, args)?
                    }
                }
            }
        }
        Ok(())
    }

    fn term(self, t: &SsaTerm) -> Result<(), CompileError> {
        match t {
            SsaTerm::Return(vs) => {
                if vs.len() != self.f.ret_types.len() {
                    return Err(err("return arity mismatch", self.fid));
                }
                self.want_types(vs, &self.f.ret_types, "return type mismatch")?;
            }
            SsaTerm::Jump { target, args } => self.edge(*target, args)?,
            SsaTerm::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                // A branch condition is a raw truth value (`Bool`), never a boxed term.
                self.want_type(*cond, ValType::Bool, "branch condition must be Bool")?;
                self.edge(*then_bb, then_args)?;
                self.edge(*else_bb, else_args)?;
            }
            SsaTerm::TailCallDirect { callee, args } => {
                self.callee(*callee, args)?;
                let g = &self.p.functions[callee.0 as usize];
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
                self.dynamic_tail()?;
            }
            SsaTerm::TailCallFun { fun_val, args } => {
                self.want(*fun_val, ValType::Term)?;
                self.want_all(args, ValType::Term)?;
                self.dynamic_tail()?;
            }
            SsaTerm::TailCallBif { args, .. } => {
                self.want_all(args, ValType::Term)?;
                self.dynamic_tail()?;
            }
        }
        Ok(())
    }
}

fn check_instructions(
    p: &SsaProgram,
    f: &SsaFunction,
    fid: u32,
    instrs: &[SsaInstr],
) -> Result<(), CompileError> {
    let mut i = 0;
    while i < instrs.len() {
        (Ctx { p, f, fid }).instr(&instrs[i])?;
        i += 1;
    }
    Ok(())
}

fn check_block(
    p: &SsaProgram,
    f: &SsaFunction,
    fid: u32,
    block: &crate::ssa::SsaBlock,
    index: usize,
) -> Result<(), CompileError> {
    if block.id.0 as usize != index {
        return Err(err("block id does not match its index", fid));
    }
    check_instructions(p, f, fid, &block.instrs)?;
    (Ctx { p, f, fid }).term(&block.term)
}

fn check_blocks(p: &SsaProgram, f: &SsaFunction, fid: u32) -> Result<(), CompileError> {
    let mut b = 0;
    while b < f.blocks.len() {
        check_block(p, f, fid, &f.blocks[b], b)?;
        b += 1;
    }
    Ok(())
}

// An invalid value ID takes precedence over a type mismatch anywhere in the argument list.
fn all_call_args_match(
    actual: &[ValType],
    args: &[ValId],
    expected: &[ValType],
    fid: u32,
) -> Result<bool, CompileError> {
    let mut k = 0;
    let mut valid = true;
    let mut matches = true;
    while k < args.len() && valid {
        let arg = args[k].0 as usize;
        if arg >= actual.len() {
            valid = false;
        } else if actual[arg] != expected[k] {
            matches = false;
        }
        k += 1;
    }
    if valid {
        Ok(matches)
    } else {
        Err(err("value id out of range", fid))
    }
}

/// The per-row check of `check_function` for one instruction of `f` (function index `fid` of
/// `p`): operand / result types and counts, side-exit targets, literal and callee ranges.
/// Exactly what `check_function` applies to every instruction (no dominance, no
/// definition-uniqueness: those are whole-function properties).
pub fn check_row(p: &SsaProgram, f: &SsaFunction, fid: u32, i: &SsaInstr) -> Result<(), CompileError> {
    (Ctx { p, f, fid }).instr(i)
}

/// `check_row` for a terminator.
pub fn check_term_row(p: &SsaProgram, f: &SsaFunction, fid: u32, t: &SsaTerm) -> Result<(), CompileError> {
    (Ctx { p, f, fid }).term(t)
}

fn all_term(types: &[ValType]) -> bool {
    let mut i = 0;
    while i < types.len() && types[i] == ValType::Term {
        i += 1;
    }
    i == types.len()
}

/// The Boxed ABI passes and returns Terms only (`ssa::SsaFunction::conv`).
fn boxed_signature_ok(f: &SsaFunction) -> bool {
    if f.conv != CallConv::Boxed {
        return true;
    }
    all_term(&f.param_types) && all_term(&f.ret_types)
}

fn one_term(types: &[ValType]) -> bool {
    types.len() == 1 && types[0] == ValType::Term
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
    let entry = &f.blocks[0];
    if entry.params.len() != f.param_types.len() {
        return Err(err("entry block params do not match param_types", fid));
    }
    (Ctx { p, f, fid }).want_types(&entry.params, &f.param_types, "entry param type mismatch")?;
    if !boxed_signature_ok(f) {
        return Err(err("Boxed function with a non-Term parameter or result", fid));
    }
    check_blocks(p, f, fid)?;
    // Single definition + dominance of every use.
    let defs = cfg::def_sites(f);
    if defs.len() != f.val_types.len() {
        return Err(err("value defined beyond val_types", fid));
    }
    let mut v = 0;
    while v < defs.len() && defs[v] != DefSite::Multi {
        v += 1;
    }
    if v < defs.len() {
        return Err(err("value defined more than once", fid));
    }
    let sg = cfg::build_seg(f);
    let mut uses: Vec<ValId> = Vec::new();
    let mut issue = DominanceIssue::None;
    let mut b = 0;
    while b < f.blocks.len() && issue == DominanceIssue::None {
        issue = block_dominance(f, &defs, &sg, &mut uses, b);
        b += 1;
    }
    match issue {
        DominanceIssue::None => check_bs_ctx_no_escape(p, f, &sg, fid),
        DominanceIssue::Instruction => Err(err("use not dominated by its definition", fid)),
        DominanceIssue::Terminator => Err(err("terminator use not dominated by its definition", fid)),
    }
}

fn has_bs_start_match(f: &SsaFunction) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() && !found {
        let instrs = &f.blocks[b].instrs;
        let mut k = 0;
        while k < instrs.len() && !found {
            if matches!(
                instrs[k],
                SsaInstr::Prim {
                    op: PrimOp::BsStartMatch,
                    ..
                }
            ) {
                found = true;
            }
            k += 1;
        }
        b += 1;
    }
    found
}

fn any_ctx(vals: &[ValId], is_ctx: &[bool]) -> bool {
    let mut hit = false;
    let mut i = 0;
    while i < vals.len() {
        let idx = vals[i].0 as usize;
        if idx < is_ctx.len() && is_ctx[idx] {
            hit = true;
        }
        i += 1;
    }
    hit
}

fn is_bs_size_call_bif(p: &SsaProgram, mod_atom: u32, fun_atom: u32, nargs: usize) -> bool {
    let m = mod_atom as usize;
    let f = fun_atom as usize;
    nargs == 1
        && m < p.atom_table.len()
        && f < p.atom_table.len()
        && p.atom_table[m] == "erlang"
        && (p.atom_table[f] == "byte_size" || p.atom_table[f] == "bit_size")
}

fn instr_escapes_ctx(
    p: &SsaProgram,
    ins: &SsaInstr,
    is_ctx: &[bool],
    uses: &mut Vec<ValId>,
) -> bool {
    match ins {
        SsaInstr::CallDirect { .. } => false,
        SsaInstr::Prim {
            op:
                PrimOp::Bif {
                    bif: InlineBif::ByteSize | InlineBif::BitSize,
                    ..
                },
            ..
        } => false,
        SsaInstr::CallBif {
            mod_atom,
            fun_atom,
            args,
            ..
        } if is_bs_size_call_bif(p, *mod_atom, *fun_atom, args.len()) => false,
        SsaInstr::Prim { op, args, .. } if crate::lower_rt::is_bs_op(op) => {
            if args.len() > 1 {
                any_ctx(&args[1..], is_ctx)
            } else {
                false
            }
        }
        _ => {
            uses.resize(0, ValId(0));
            ir::instr_uses(ins, uses);
            any_ctx(uses, is_ctx)
        }
    }
}

fn term_escapes_ctx(term: &SsaTerm, is_ctx: &[bool]) -> bool {
    match term {
        SsaTerm::Jump { .. } | SsaTerm::TailCallDirect { .. } | SsaTerm::Unreachable => false,
        SsaTerm::Branch { cond, .. } => {
            let idx = cond.0 as usize;
            idx < is_ctx.len() && is_ctx[idx]
        }
        SsaTerm::Switch { val, .. } => {
            let idx = val.0 as usize;
            idx < is_ctx.len() && is_ctx[idx]
        }
        SsaTerm::Return(vs) | SsaTerm::TailCallBif { args: vs, .. } => any_ctx(vs, is_ctx),
        SsaTerm::TailCallApply {
            mod_val,
            fun_val,
            args,
        } => {
            let mi = mod_val.0 as usize;
            let fi = fun_val.0 as usize;
            (mi < is_ctx.len() && is_ctx[mi])
                || (fi < is_ctx.len() && is_ctx[fi])
                || any_ctx(args, is_ctx)
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            let fi = fun_val.0 as usize;
            (fi < is_ctx.len() && is_ctx[fi]) || any_ctx(args, is_ctx)
        }
        SsaTerm::Raise { reason, .. } => {
            let ri = reason.0 as usize;
            ri < is_ctx.len() && is_ctx[ri]
        }
    }
}

/// Values known on every path to hold a mutable `BsStartMatch` match context may only be
/// consumed by binary-match primitives (as their context operand `args[0]`), read-only
/// `byte_size`/`bit_size` guards, CFG edges, or local direct calls — never leaked into
/// tuples, cons cells, closures, messages, returns, raises, or arbitrary BIFs.
fn block_escapes_ctx(
    p: &SsaProgram,
    f: &SsaFunction,
    sg: &cfg::SegCfg,
    is_ctx: &[bool],
    uses: &mut Vec<ValId>,
    b: usize,
) -> bool {
    if !sg.block_reachable(b) {
        return false;
    }
    let blk = &f.blocks[b];
    let mut escaped = false;
    let mut k = 0;
    while k < blk.instrs.len() && !escaped {
        escaped = instr_escapes_ctx(p, &blk.instrs[k], is_ctx, uses);
        k += 1;
    }
    if escaped {
        true
    } else {
        term_escapes_ctx(&blk.term, is_ctx)
    }
}

fn check_bs_ctx_no_escape(
    p: &SsaProgram,
    f: &SsaFunction,
    sg: &cfg::SegCfg,
    fid: u32,
) -> Result<(), CompileError> {
    if !has_bs_start_match(f) {
        return Ok(());
    }
    let is_ctx = super::bsm::ctx_values(f);
    let mut uses: Vec<ValId> = Vec::new();
    let mut escaped = false;
    let mut b = 0;
    while b < f.blocks.len() && !escaped {
        escaped = block_escapes_ctx(p, f, sg, &is_ctx, &mut uses, b);
        b += 1;
    }
    if escaped {
        Err(err("binary match context escapes to non-match use", fid))
    } else {
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DominanceIssue {
    None,
    Instruction,
    Terminator,
}

fn block_dominance(
    f: &SsaFunction,
    defs: &[DefSite],
    sg: &cfg::SegCfg,
    uses: &mut Vec<ValId>,
    index: usize,
) -> DominanceIssue {
    if !sg.block_reachable(index) {
        return DominanceIssue::None;
    }
    let block = &f.blocks[index];
    let mut i = 0;
    let mut valid = true;
    while i < block.instrs.len() && valid {
        uses.clear();
        ir::instr_uses(&block.instrs[i], uses);
        valid = all_dominated(f, defs, sg, uses, index as u32, i as u32);
        i += 1;
    }
    uses.clear();
    ir::term_uses(&block.term, uses);
    if !valid {
        DominanceIssue::Instruction
    } else if !all_dominated(f, defs, sg, uses, index as u32, block.instrs.len() as u32) {
        DominanceIssue::Terminator
    } else {
        DominanceIssue::None
    }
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
    use crate::ssa::{BsKind, CmpOp, RecordRef, SsaBlock, TypeTest};
    use alloc::vec;

    #[test]
    fn bif_atoms_must_be_below_the_atom_table() {
        let bif = |m: u32| PrimOp::Bif { bif: crate::ssa::InlineBif::Element, mod_atom: m, fun_atom: 0 };
        assert!(check_prim(bif(0), &[ValType::Term, ValType::Term], &[ValType::Term]).is_ok());
        assert!(check_prim(bif(1), &[ValType::Term, ValType::Term], &[ValType::Term]).is_err());
    }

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
            // Not exported or address-taken: the worker ABI admits unboxed parameters.
            conv: CallConv::UnboxedWorker,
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
            atom_table: vec![String::from("erlang")],
            ..SsaProgram::default()
        })
    }

    #[test]
    fn typing_diagnostics_keep_their_error_priority() {
        let valid_params = [ValId(0), ValId(1)];
        let invalid_params = [ValId(2), ValId(u32::MAX)];
        for (params, args, message) in [
            (invalid_params, valid_params, "entry param type mismatch (func 0)"),
            (valid_params, invalid_params, "value id out of range (func 0)"),
            (valid_params, [ValId(2), ValId(1)], "call argument type mismatch (func 0)"),
        ] {
            let function = SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: 2,
                conv: CallConv::Boxed,
                param_types: vec![ValType::Term, ValType::Term],
                ret_types: vec![],
                blocks: vec![SsaBlock {
                    id: BlockId(0),
                    params: params.to_vec(),
                    instrs: vec![],
                    term: SsaTerm::TailCallDirect {
                        callee: FuncId(0),
                        args: args.to_vec(),
                    },
                }],
                val_types: vec![ValType::Term, ValType::Term, ValType::I64],
            };
            let error = check_program(&SsaProgram {
                functions: vec![function],
                ..SsaProgram::default()
            })
            .unwrap_err();
            assert_eq!(error.stage, "opt_wf");
            assert_eq!(error.message, message);
        }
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
    fn every_prim_op_has_its_result_types() {
        let t = ValType::Term;
        let f = ValType::F64;
        let b = ValType::Bool;
        let i = ValType::I64;
        // (op, args, accepted results, rejected results)
        type Case = (PrimOp, Vec<ValType>, Vec<Vec<ValType>>, Vec<Vec<ValType>>);
        let cases: Vec<Case> = vec![
            (PrimOp::FloatArith(crate::ssa::FloatOp::Add), vec![f, f], vec![vec![f]], vec![vec![i], vec![t], vec![]]),
            (PrimOp::FloatArithUnchecked(crate::ssa::FloatOp::Mul), vec![f, f], vec![vec![f]], vec![vec![i], vec![f, f]]),
            (PrimOp::FloatUnbox, vec![t], vec![vec![f]], vec![vec![t], vec![i]]),
            (PrimOp::FloatFromTerm, vec![t], vec![vec![f]], vec![vec![t]]),
            (PrimOp::FloatCmp(CmpOp::Lt), vec![f, f], vec![vec![b], vec![t]], vec![vec![f], vec![i]]),
            (PrimOp::FloatTrunc { mod_atom: 0, fun_atom: 0 }, vec![f], vec![vec![t]], vec![vec![i], vec![f]]),
            (PrimOp::TupleSetElement { idx: 0 }, vec![t, t], vec![vec![t]], vec![vec![f], vec![]]),
            (PrimOp::MapPutAssoc, vec![t, t, t], vec![vec![t]], vec![vec![b]]),
            (PrimOp::MapGetElements, vec![t, t, t], vec![vec![t, t]], vec![vec![t], vec![t, f]]),
            (PrimOp::GetRecordElements { keys: vec![1, 2] }, vec![t], vec![vec![t, t]], vec![vec![t]]),
            (PrimOp::GetRecordField { record: RecordRef::Any, field: 0 }, vec![t], vec![vec![t]], vec![vec![i]]),
            (PrimOp::GetException, vec![], vec![vec![t, t, t]], vec![vec![t, t], vec![t, t, f]]),
            (PrimOp::CatchValue, vec![], vec![vec![t]], vec![vec![]]),
            (PrimOp::RawRaise, vec![t, t, t], vec![vec![t]], vec![vec![]]),
            (PrimOp::ReRaise, vec![t, t], vec![vec![]], vec![vec![t]]),
            (PrimOp::RecvMarkerReserve, vec![], vec![vec![t]], vec![vec![i]]),
            (PrimOp::RecvNext, vec![], vec![vec![]], vec![vec![t]]),
            (PrimOp::BsSetPosition, vec![t, t], vec![vec![]], vec![vec![t]]),
            (PrimOp::BsGetPosition, vec![t], vec![vec![t]], vec![vec![i]]),
            (PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 }, vec![t], vec![vec![b], vec![t], vec![]], vec![vec![i]]),
            (PrimOp::BsCreateBin { unit: 1, segments: vec![] }, vec![], vec![vec![t]], vec![vec![]]),
            (PrimOp::Bif { bif: InlineBif::Element, mod_atom: 0, fun_atom: 0 }, vec![t, t], vec![vec![t]], vec![vec![i]]),
            (PrimOp::NifStart, vec![t, t, t], vec![vec![b], vec![t]], vec![vec![], vec![i]]),
            (PrimOp::NifStart, vec![], vec![vec![]], vec![vec![b]]),
        ];
        for (op, args, good, bad) in cases {
            for r in &good {
                assert!(check_prim(op.clone(), &args, r).is_ok(), "{op:?} {args:?} -> {r:?} should pass");
            }
            for r in &bad {
                assert!(check_prim(op.clone(), &args, r).is_err(), "{op:?} {args:?} -> {r:?} should fail");
            }
        }
    }

    #[test]
    fn check_row_is_the_per_instruction_check() {
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::F64, ValType::F64],
            ret_types: vec![],
            blocks: vec![],
            val_types: vec![ValType::F64, ValType::F64, ValType::I64, ValType::F64],
        };
        let p = SsaProgram::default();
        let row = |dst: u32| SsaInstr::Prim {
            dsts: vec![ValId(dst)],
            op: PrimOp::FloatArith(crate::ssa::FloatOp::Add),
            args: vec![ValId(0), ValId(1)],
            fail: None,
        };
        assert!(check_row(&p, &f, 0, &row(3)).is_ok());
        assert!(check_row(&p, &f, 0, &row(2)).is_err());
        assert!(check_term_row(&p, &f, 0, &SsaTerm::Return(vec![])).is_ok());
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

    #[test]
    fn rejects_escaping_binary_match_context() {
        // Case 1: BsStartMatch result escapes into MakeTuple.
        let escape_tuple = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: None,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(2),
                        elems: vec![ValId(1)],
                        stack_alloc: false,
                    },
                ],
                term: SsaTerm::Return(vec![ValId(2)]),
            }],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term],
        };
        let err = check_program(&SsaProgram {
            functions: vec![escape_tuple],
            ..SsaProgram::default()
        })
        .unwrap_err();
        assert_eq!(err.stage, "opt_wf");
        assert!(err.message.contains("binary match context escapes"));

        // Case 2: Block param receiving only BsStartMatch results escapes into MakeTuple.
        let escape_param = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: None,
                    }],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(1)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(2)],
                    instrs: vec![SsaInstr::MakeTuple {
                        dst: ValId(3),
                        elems: vec![ValId(2)],
                        stack_alloc: false,
                    }],
                    term: SsaTerm::Return(vec![ValId(3)]),
                },
            ],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
        };
        assert!(check_program(&SsaProgram {
            functions: vec![escape_param],
            ..SsaProgram::default()
        })
        .is_err());

        // Case 3: BsStartMatch result returned directly.
        let escape_ret = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![SsaInstr::Prim {
                    dsts: vec![ValId(1)],
                    op: PrimOp::BsStartMatch,
                    args: vec![ValId(0)],
                    fail: None,
                }],
                term: SsaTerm::Return(vec![ValId(1)]),
            }],
            val_types: vec![ValType::Term, ValType::Term],
        };
        assert!(check_program(&SsaProgram {
            functions: vec![escape_ret],
            ..SsaProgram::default()
        })
        .is_err());

        // Case 4: Match context passed as non-context operand args[1] of BsSetPosition.
        let escape_pos = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: None,
                    },
                    SsaInstr::Prim {
                        dsts: vec![],
                        op: PrimOp::BsSetPosition,
                        args: vec![ValId(1), ValId(1)],
                        fail: None,
                    },
                ],
                term: SsaTerm::Return(vec![ValId(0)]),
            }],
            val_types: vec![ValType::Term, ValType::Term],
        };
        assert!(check_program(&SsaProgram {
            functions: vec![escape_pos],
            ..SsaProgram::default()
        })
        .is_err());
    }

    #[test]
    fn allows_binary_match_context_in_bs_ops_edges_and_local_calls() {
        let valid = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: None,
                    }],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(1)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(2)],
                    instrs: vec![SsaInstr::Prim {
                        dsts: vec![ValId(3)],
                        op: PrimOp::BsGetTail,
                        args: vec![ValId(2)],
                        fail: None,
                    }],
                    term: SsaTerm::TailCallDirect {
                        callee: FuncId(0),
                        args: vec![ValId(2)],
                    },
                },
            ],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term, ValType::Term],
        };
        assert!(check_program(&SsaProgram {
            functions: vec![valid],
            ..SsaProgram::default()
        })
        .is_ok());
    }

    #[test]
    fn bitwise_bifs_reject_non_term_shift_amount() {
        let bad = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::ConstSmall {
                        dst: ValId(1),
                        val: 4,
                    },
                    SsaInstr::Prim {
                        dsts: vec![ValId(2)],
                        op: PrimOp::Bif {
                            bif: InlineBif::Bsl,
                            mod_atom: 0,
                            fun_atom: 2,
                        },
                        args: vec![ValId(0), ValId(1)],
                        fail: None,
                    },
                ],
                term: SsaTerm::Return(vec![ValId(2)]),
            }],
            // ValId(1) is I64 instead of Term: must be rejected by wf::check_program.
            val_types: vec![ValType::Term, ValType::I64, ValType::Term],
        };
        assert!(check_program(&SsaProgram {
            functions: vec![bad],
            ..SsaProgram::default()
        })
        .is_err());
    }

    #[test]
    fn boxed_signatures_and_dynamic_tails_are_term_only() {
        let func = |conv, params: Vec<ValType>, rets: Vec<ValType>, term| SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: params.len() as u16,
            conv,
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: (0..params.len()).map(|i| ValId(i as u32)).collect(),
                instrs: vec![],
                term,
            }],
            val_types: params.clone(),
            param_types: params,
            ret_types: rets,
        };
        let prog = |f| SsaProgram {
            functions: vec![f],
            atom_table: vec![String::from("erlang")],
            ..SsaProgram::default()
        };
        let ret = |n: u32| SsaTerm::Return((0..n).map(ValId).collect());
        // Boxed: every parameter and result is a Term.
        let ok = func(CallConv::Boxed, vec![ValType::Term], vec![ValType::Term], ret(1));
        assert!(check_program(&prog(ok)).is_ok());
        let bad = func(CallConv::Boxed, vec![ValType::I64], vec![ValType::I64], ret(1));
        assert!(check_program(&prog(bad)).is_err());
        let worker = func(CallConv::UnboxedWorker, vec![ValType::I64], vec![ValType::I64], ret(1));
        assert!(check_program(&prog(worker)).is_ok());
        // A dynamic tail call returns one Term to the caller.
        let tail = || SsaTerm::TailCallFun { fun_val: ValId(0), args: vec![] };
        let ok = func(CallConv::UnboxedWorker, vec![ValType::Term], vec![ValType::Term], tail());
        assert!(check_program(&prog(ok)).is_ok());
        let bad = func(CallConv::UnboxedWorker, vec![ValType::Term], vec![ValType::I64], tail());
        assert!(check_program(&prog(bad)).is_err());
        let bad = func(CallConv::UnboxedWorker, vec![ValType::Term], vec![], tail());
        assert!(check_program(&prog(bad)).is_err());
    }

    #[test]
    fn stored_and_container_operands_are_terms() {
        let t = ValType::Term;
        let i = ValType::I64;
        // A value put into a map, a tuple or an exception is a Term.
        assert!(check_prim(PrimOp::MapPutAssoc, &[t, t, t], &[t]).is_ok());
        assert!(check_prim(PrimOp::MapPutAssoc, &[t, t, i], &[t]).is_err());
        assert!(check_prim(PrimOp::TupleSetElement { idx: 0 }, &[t, i], &[t]).is_err());
        assert!(check_prim(PrimOp::Raise { class: 0 }, &[i], &[]).is_err());
        // A type test reads a Term.
        assert!(check_prim(PrimOp::TypeTest(TypeTest::Float), &[ValType::F64], &[t]).is_err());
        // A container read from is a Term.
        assert!(check_prim(PrimOp::MapGetElements, &[i, t], &[t]).is_err());
    }

    #[test]
    fn export_arity_is_the_parameter_count() {
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![],
                term: SsaTerm::Return(vec![ValId(0)]),
            }],
            val_types: vec![ValType::Term],
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
        };
        let prog = |arity| SsaProgram {
            functions: vec![f.clone()],
            exports: vec![(0, 0, arity, FuncId(0))],
            atom_table: vec![String::from("erlang")],
            ..SsaProgram::default()
        };
        assert!(check_program(&prog(1)).is_ok());
        assert!(check_program(&prog(2)).is_err());
    }
}
