//! Track 11B / Route B P3: per-function CAS of the V3 scalar rounds + final cleanup, content
//! addressed.
//!
//! After `opt_sroa_dualabi`, V3 runs three scalar rounds (`scalar_pre` / `scalar_spec` /
//! `scalar_post` per function, `opt_end_round` between rounds) and `finish_one` on every
//! function. The driver computes that sequence for one function `i` as
//! `R(ctx) = run_local(ctx)`, where `ctx: KeyedContext` is the function's **only** context:
//! `run_local` materializes a *neutral shell* program from `ctx` alone (every atom, literal
//! node, function slot, fact and plan the context does not name is a fixed placeholder; the
//! function table is `ctx.table_len()` long) and runs the core's steps there. So `R`'s result
//! is a function of `ctx` by construction, not by audit.
//!
//! # What is cached
//! The outcome of `run_local`. `Outcome::Local`: every function present at the start of the rounds
//! except one that leaves the function-local fragment, i.e. whose round-1 `spec_loops` creates
//! clones, or a Dual ABI worker that round 0's `spec_return` would give an unboxed-return clone
//! (`Outcome::Global`). Those run on the driver's global rounds, with every other body
//! emptied; their cached outcome is only a marker that skips `run_local` next time.
//!
//! # Key (`KeyedContext::key`)
//! `SHA-256(V3_CAS_SCHEMA ‖ KeyedContext::serialize(ctx))`: one serializer over the one
//! struct the runner reads (tagged, length-prefixed; `KeyedContext::decode` is its left
//! inverse, so it is injective). The context holds the compiler's content digest
//! (`compiler_id`), the function, its facts, return facts, accepted bit and Dual ABI roles,
//! each callee's return facts, accepted bit and roles (a wrapper's with its worker's return
//! types, facts and accepted bit), the deep closure of the literal nodes it names, and the
//! names of the atoms all of these name (plus the frozen well-known atoms).
//!
//! # Entries
//! The entry (final body, facts, executable set, the counters its rounds added) followed by
//! `SHA-256(tag ‖ key ‖ entry)`; a mismatch or a malformed entry is a miss (counted), never
//! used. The digest has no secret: it catches torn, truncated or misplaced bytes, and relies on
//! the cache directory being written only by beamc processes (`TCB-CACHE-DIR`).
//!
//! # Trust
//! `META-V3-SER` (the serializer is injective), `META-V3-RUNNER` (the runner reads only its
//! context; residual: the shell's atom table and literal pool lengths), `META-V3-BIND`, and
//! `META-V3-ID` (the compiler digest names `R`'s code), with `TCB-SHA256`. `V3.check_final`
//! (`wf_check_par`, `verify_function`, `soft_rt_ok_one`) still re-checks every function of
//! the output, cached or not, before the backend sees it.

use std::borrow::Cow;

use beamc_core::opt::dualabi::Spec;
use beamc_core::opt::facts::Facts;
use beamc_core::opt::OptStats;
use beamc_core::opt::util::BitSet;
use beamc_core::ssa::{
    BlockId, BsKind, BsSegment, CallConv, CmpOp, FloatOp, FuncId, LitNode, PrimOp,
    RecordName, RecordRef, RecordScope, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, SwitchCase, SwitchKey,
    SwitchKind, TypeTest, ValId, ValType,
};
use beamc_core::witness::ValFact;

use crate::cas::{CacheKey, Sha256};

/// Bump when the key derivation, the entry codec or the eligibility rules change.
pub const V3_CAS_SCHEMA: &str = "beamc-v3-cas-v3";
/// Pack namespace of the V3 entries.
pub const V3_PACK: &str = "v3";

// ---------------------------------------------------------------------------------------------
// Canonical encoding (little-endian; exhaustive matches: a new IR variant fails to compile).
// ---------------------------------------------------------------------------------------------

/// Encoder that also records the atom / function / literal ids the encoded data names.
#[derive(Default)]
pub struct Enc {
    pub out: Vec<u8>,
    pub atoms: Vec<u32>,
    pub funcs: Vec<u32>,
    pub lits: Vec<u32>,
    /// A length did not fit the `u32` length prefix: `out` is not a faithful encoding (it
    /// holds `u32::MAX` there) and must not be used as a key or a stored entry.
    pub overflow: bool,
}

impl Enc {
    pub(crate) fn u8(&mut self, v: u8) {
        self.out.push(v);
    }
    pub(crate) fn u16(&mut self, v: u16) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    pub(crate) fn u32(&mut self, v: u32) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    pub(crate) fn u64(&mut self, v: u64) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    pub(crate) fn i64(&mut self, v: i64) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }
    pub(crate) fn bool(&mut self, v: bool) {
        self.u8(v as u8);
    }
    pub(crate) fn len(&mut self, n: usize) {
        match u32::try_from(n) {
            Ok(v) => self.u32(v),
            Err(_) => {
                self.overflow = true;
                self.u32(u32::MAX);
            }
        }
    }
    pub(crate) fn atom(&mut self, a: u32) {
        self.atoms.push(a);
        self.u32(a);
    }
    pub(crate) fn func(&mut self, f: FuncId) {
        self.funcs.push(f.0);
        self.u32(f.0);
    }
    pub(crate) fn lit(&mut self, l: u32) {
        self.lits.push(l);
        self.u32(l);
    }
    pub(crate) fn val(&mut self, v: ValId) {
        self.u32(v.0);
    }
    pub(crate) fn vals(&mut self, vs: &[ValId]) {
        self.len(vs.len());
        for v in vs {
            self.val(*v);
        }
    }
    pub(crate) fn block(&mut self, b: BlockId) {
        self.u32(b.0);
    }
    pub(crate) fn opt_block(&mut self, b: Option<BlockId>) {
        match b {
            None => self.u8(0),
            Some(b) => {
                self.u8(1);
                self.block(b);
            }
        }
    }
    pub(crate) fn bytes(&mut self, b: &[u8]) {
        self.len(b.len());
        self.out.extend_from_slice(b);
    }
    pub(crate) fn u32s(&mut self, v: &[u32]) {
        self.len(v.len());
        for x in v {
            self.u32(*x);
        }
    }
    pub(crate) fn atoms_list(&mut self, v: &[u32]) {
        self.len(v.len());
        for x in v {
            self.atom(*x);
        }
    }
    pub(crate) fn ty(&mut self, t: ValType) {
        self.u8(match t {
            ValType::Term => 0,
            ValType::I64 => 1,
            ValType::F64 => 2,
            ValType::Bool => 3,
            ValType::RawHeapPtr => 4,
        });
    }
    pub fn tys(&mut self, ts: &[ValType]) {
        self.len(ts.len());
        for t in ts {
            self.ty(*t);
        }
    }

    pub fn function(&mut self, f: &SsaFunction) {
        // Exhaustive destructuring (no `..`): a new field does not compile until encoded.
        let SsaFunction { id, mod_atom, fun_atom, arity, conv, param_types, ret_types, blocks, val_types } = f;
        self.u32(id.0);
        self.atom(*mod_atom);
        self.atom(*fun_atom);
        self.u16(*arity);
        self.u8(match conv {
            CallConv::Boxed => 0,
            CallConv::UnboxedWorker => 1,
        });
        self.tys(param_types);
        self.tys(ret_types);
        self.tys(val_types);
        self.len(blocks.len());
        for b in blocks {
            let SsaBlock { id, params, instrs, term } = b;
            self.block(*id);
            self.vals(params);
            self.len(instrs.len());
            for ins in instrs {
                self.instr(ins);
            }
            self.term(term);
        }
    }

    fn instr(&mut self, ins: &SsaInstr) {
        use SsaInstr as I;
        match ins {
            I::ConstSmall { dst, val } => {
                self.u8(0);
                self.val(*dst);
                self.i64(*val);
            }
            I::ConstAtom { dst, atom_id } => {
                self.u8(1);
                self.val(*dst);
                self.atom(*atom_id);
            }
            I::ConstNil { dst } => {
                self.u8(2);
                self.val(*dst);
            }
            I::ConstFloatBits { dst, bits } => {
                self.u8(3);
                self.val(*dst);
                self.u64(*bits);
            }
            I::BoxI64 { dst, src } => {
                self.u8(4);
                self.val(*dst);
                self.val(*src);
            }
            I::UnboxI64 { dst, src, fail } => {
                self.u8(5);
                self.val(*dst);
                self.val(*src);
                self.block(*fail);
            }
            I::Add { dst, lhs, rhs, overflow } => {
                self.u8(6);
                self.val(*dst);
                self.val(*lhs);
                self.val(*rhs);
                self.opt_block(*overflow);
            }
            I::Sub { dst, lhs, rhs, overflow } => {
                self.u8(7);
                self.val(*dst);
                self.val(*lhs);
                self.val(*rhs);
                self.opt_block(*overflow);
            }
            I::Mul { dst, lhs, rhs, overflow } => {
                self.u8(8);
                self.val(*dst);
                self.val(*lhs);
                self.val(*rhs);
                self.opt_block(*overflow);
            }
            I::IntDiv { dst, lhs, rhs, fail } => {
                self.u8(9);
                self.val(*dst);
                self.val(*lhs);
                self.val(*rhs);
                self.block(*fail);
            }
            I::IntRem { dst, lhs, rhs, fail } => {
                self.u8(10);
                self.val(*dst);
                self.val(*lhs);
                self.val(*rhs);
                self.block(*fail);
            }
            I::CmpEq { dst, lhs, rhs } => {
                self.u8(11);
                self.val(*dst);
                self.val(*lhs);
                self.val(*rhs);
            }
            I::CmpLt { dst, lhs, rhs } => {
                self.u8(12);
                self.val(*dst);
                self.val(*lhs);
                self.val(*rhs);
            }
            I::MakeTuple { dst, elems, stack_alloc } => {
                self.u8(13);
                self.val(*dst);
                self.vals(elems);
                self.bool(*stack_alloc);
            }
            I::TupleGet { dst, tuple, idx } => {
                self.u8(14);
                self.val(*dst);
                self.val(*tuple);
                self.u32(*idx);
            }
            I::MakeCons { dst, head, tail } => {
                self.u8(15);
                self.val(*dst);
                self.val(*head);
                self.val(*tail);
            }
            I::ConsHead { dst, list } => {
                self.u8(16);
                self.val(*dst);
                self.val(*list);
            }
            I::ConsTail { dst, list } => {
                self.u8(17);
                self.val(*dst);
                self.val(*list);
            }
            I::CallDirect { dsts, callee, args, exc } => {
                self.u8(18);
                self.vals(dsts);
                self.func(*callee);
                self.vals(args);
                self.opt_block(*exc);
            }
            I::CallBif { dst, mod_atom, fun_atom, args, exc } => {
                self.u8(19);
                self.val(*dst);
                self.atom(*mod_atom);
                self.atom(*fun_atom);
                self.vals(args);
                self.opt_block(*exc);
            }
            I::CallApply { dst, mod_val, fun_val, args, exc } => {
                self.u8(20);
                self.val(*dst);
                self.val(*mod_val);
                self.val(*fun_val);
                self.vals(args);
                self.opt_block(*exc);
            }
            I::Send { dst, pid, msg, move_unique } => {
                self.u8(21);
                self.val(*dst);
                self.val(*pid);
                self.val(*msg);
                self.bool(*move_unique);
            }
            I::RecvPeek { dst, has_msg } => {
                self.u8(22);
                self.val(*dst);
                self.val(*has_msg);
            }
            I::RecvWait { timeout, timeout_bb } => {
                self.u8(23);
                match timeout {
                    None => self.u8(0),
                    Some(v) => {
                        self.u8(1);
                        self.val(*v);
                    }
                }
                self.opt_block(*timeout_bb);
            }
            I::RecvRemove => self.u8(24),
            I::RedsCheck { cost } => {
                self.u8(25);
                self.u32(*cost);
            }
            I::HeapCheck { words } => {
                self.u8(26);
                self.u32(*words);
            }
            I::Line { line } => {
                self.u8(27);
                self.u32(*line);
            }
            I::ConstLiteral { dst, lit } => {
                self.u8(28);
                self.val(*dst);
                self.lit(*lit);
            }
            I::MakeFun { dst, callee, free } => {
                self.u8(29);
                self.val(*dst);
                self.func(*callee);
                self.vals(free);
            }
            I::CallFun { dst, fun_val, args, exc } => {
                self.u8(30);
                self.val(*dst);
                self.val(*fun_val);
                self.vals(args);
                self.opt_block(*exc);
            }
            I::Prim { dsts, op, args, fail } => {
                self.u8(31);
                self.vals(dsts);
                self.prim(op);
                self.vals(args);
                self.opt_block(*fail);
            }
        }
    }

    fn term(&mut self, t: &SsaTerm) {
        match t {
            SsaTerm::Return(vs) => {
                self.u8(0);
                self.vals(vs);
            }
            SsaTerm::Jump { target, args } => {
                self.u8(1);
                self.block(*target);
                self.vals(args);
            }
            SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                self.u8(2);
                self.val(*cond);
                self.block(*then_bb);
                self.vals(then_args);
                self.block(*else_bb);
                self.vals(else_args);
            }
            SsaTerm::TailCallDirect { callee, args } => {
                self.u8(3);
                self.func(*callee);
                self.vals(args);
            }
            SsaTerm::Raise { class, reason } => {
                self.u8(4);
                self.u64(*class);
                self.val(*reason);
            }
            SsaTerm::Unreachable => self.u8(5),
            SsaTerm::Switch { val, kind, cases, default, default_args } => {
                self.u8(6);
                self.val(*val);
                self.u8(match kind {
                    SwitchKind::Exact => 0,
                    SwitchKind::TupleArity => 1,
                });
                self.len(cases.len());
                for c in cases {
                    let SwitchCase { key, target, args } = c;
                    match *key {
                        SwitchKey::Small(v) => {
                            self.u8(0);
                            self.i64(v);
                        }
                        SwitchKey::Atom(a) => {
                            self.u8(1);
                            self.atom(a);
                        }
                    }
                    self.block(*target);
                    self.vals(args);
                }
                self.block(*default);
                self.vals(default_args);
            }
            SsaTerm::TailCallApply { mod_val, fun_val, args } => {
                self.u8(7);
                self.val(*mod_val);
                self.val(*fun_val);
                self.vals(args);
            }
            SsaTerm::TailCallFun { fun_val, args } => {
                self.u8(8);
                self.val(*fun_val);
                self.vals(args);
            }
            SsaTerm::TailCallBif { mod_atom, fun_atom, args } => {
                self.u8(9);
                self.atom(*mod_atom);
                self.atom(*fun_atom);
                self.vals(args);
            }
        }
    }

    fn prim(&mut self, op: &PrimOp) {
        encode_prim(self, op);
    }

    pub fn fact(&mut self, f: ValFact) {
        match f {
            ValFact::Any => self.u8(0),
            ValFact::SmallInt { lo, hi } => {
                self.u8(1);
                self.i64(lo);
                self.i64(hi);
            }
            ValFact::Atom { id } => {
                self.u8(2);
                self.atom(id);
            }
            ValFact::Boolean => self.u8(3),
            ValFact::Nil => self.u8(4),
            ValFact::Tuple { arity } => {
                self.u8(5);
                self.u32(arity);
            }
            ValFact::Float => self.u8(6),
        }
    }

    pub fn facts(&mut self, fs: &[ValFact]) {
        self.len(fs.len());
        for f in fs {
            self.fact(*f);
        }
    }

    pub fn bitset(&mut self, b: &BitSet) {
        self.len(b.words.len());
        for w in &b.words {
            self.u64(*w);
        }
    }

    /// One literal node (its children by index; atoms recorded).
    pub fn lit_node(&mut self, n: &LitNode) {
        match n {
            LitNode::Small(v) => {
                self.u8(0);
                self.i64(*v);
            }
            LitNode::BigInt { negative, magnitude_le } => {
                self.u8(1);
                self.bool(*negative);
                self.bytes(magnitude_le);
            }
            LitNode::Atom(a) => {
                self.u8(2);
                self.atom(*a);
            }
            LitNode::Nil => self.u8(3),
            LitNode::FloatBits(b) => {
                self.u8(4);
                self.u64(*b);
            }
            LitNode::Tuple(es) => {
                self.u8(5);
                self.lit_list(es);
            }
            LitNode::Cons { head, tail } => {
                self.u8(6);
                self.lit(*head);
                self.lit(*tail);
            }
            LitNode::Binary { bytes, bit_size } => {
                self.u8(7);
                self.bytes(bytes);
                self.u64(*bit_size);
            }
            LitNode::Map { keys, values } => {
                self.u8(8);
                self.lit_list(keys);
                self.lit_list(values);
            }
            LitNode::ExternalFun { mod_atom, fun_atom, arity } => {
                self.u8(9);
                self.atom(*mod_atom);
                self.atom(*fun_atom);
                self.u32(*arity);
            }
            LitNode::NativeRecord { mod_atom, name_atom, exported, field_atoms, values } => {
                self.u8(10);
                self.atom(*mod_atom);
                self.atom(*name_atom);
                self.bool(*exported);
                self.atoms_list(field_atoms);
                self.lit_list(values);
            }
        }
    }

    fn lit_list(&mut self, v: &[u32]) {
        self.len(v.len());
        for x in v {
            self.lit(*x);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Decoding (any malformed input is `None`).
// ---------------------------------------------------------------------------------------------

pub(crate) struct Dec<'a> {
    pub(crate) b: &'a [u8],
    pub(crate) at: usize,
}

impl<'a> Dec<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let s = self.b.get(self.at..end)?;
        self.at = end;
        Some(s)
    }
    pub(crate) fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    pub(crate) fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    pub(crate) fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    pub(crate) fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    pub(crate) fn i64(&mut self) -> Option<i64> {
        Some(self.u64()? as i64)
    }
    pub(crate) fn bool(&mut self) -> Option<bool> {
        match self.u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
    /// A length, bounded by the bytes left (every element takes at least one byte).
    pub(crate) fn len(&mut self) -> Option<usize> {
        let n = self.u32()? as usize;
        (n <= self.b.len() - self.at).then_some(n)
    }
    fn val(&mut self) -> Option<ValId> {
        Some(ValId(self.u32()?))
    }
    fn vals(&mut self) -> Option<Vec<ValId>> {
        let n = self.len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.val()?);
        }
        Some(v)
    }
    fn block(&mut self) -> Option<BlockId> {
        Some(BlockId(self.u32()?))
    }
    fn opt_block(&mut self) -> Option<Option<BlockId>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(self.block()?)),
            _ => None,
        }
    }
    pub(crate) fn bytes(&mut self) -> Option<Vec<u8>> {
        let n = self.len()?;
        Some(self.take(n)?.to_vec())
    }
    pub(crate) fn u32s(&mut self) -> Option<Vec<u32>> {
        let n = self.len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.u32()?);
        }
        Some(v)
    }
    fn ty(&mut self) -> Option<ValType> {
        Some(match self.u8()? {
            0 => ValType::Term,
            1 => ValType::I64,
            2 => ValType::F64,
            3 => ValType::Bool,
            4 => ValType::RawHeapPtr,
            _ => return None,
        })
    }
    pub fn tys(&mut self) -> Option<Vec<ValType>> {
        let n = self.len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.ty()?);
        }
        Some(v)
    }

    pub(crate) fn function(&mut self) -> Option<SsaFunction> {
        let id = FuncId(self.u32()?);
        let mod_atom = self.u32()?;
        let fun_atom = self.u32()?;
        let arity = self.u16()?;
        let conv = match self.u8()? {
            0 => CallConv::Boxed,
            1 => CallConv::UnboxedWorker,
            _ => return None,
        };
        let param_types = self.tys()?;
        let ret_types = self.tys()?;
        let val_types = self.tys()?;
        let nb = self.len()?;
        let mut blocks = Vec::with_capacity(nb);
        for _ in 0..nb {
            let bid = self.block()?;
            let params = self.vals()?;
            let ni = self.len()?;
            let mut instrs = Vec::with_capacity(ni);
            for _ in 0..ni {
                instrs.push(self.instr()?);
            }
            let term = self.term()?;
            blocks.push(SsaBlock { id: bid, params, instrs, term });
        }
        Some(SsaFunction {
            id,
            mod_atom,
            fun_atom,
            arity,
            conv,
            param_types,
            ret_types,
            blocks,
            val_types,
        })
    }

    fn instr(&mut self) -> Option<SsaInstr> {
        use SsaInstr as I;
        Some(match self.u8()? {
            0 => I::ConstSmall { dst: self.val()?, val: self.i64()? },
            1 => I::ConstAtom { dst: self.val()?, atom_id: self.u32()? },
            2 => I::ConstNil { dst: self.val()? },
            3 => I::ConstFloatBits { dst: self.val()?, bits: self.u64()? },
            4 => I::BoxI64 { dst: self.val()?, src: self.val()? },
            5 => I::UnboxI64 { dst: self.val()?, src: self.val()?, fail: self.block()? },
            6 => I::Add {
                dst: self.val()?,
                lhs: self.val()?,
                rhs: self.val()?,
                overflow: self.opt_block()?,
            },
            7 => I::Sub {
                dst: self.val()?,
                lhs: self.val()?,
                rhs: self.val()?,
                overflow: self.opt_block()?,
            },
            8 => I::Mul {
                dst: self.val()?,
                lhs: self.val()?,
                rhs: self.val()?,
                overflow: self.opt_block()?,
            },
            9 => I::IntDiv {
                dst: self.val()?,
                lhs: self.val()?,
                rhs: self.val()?,
                fail: self.block()?,
            },
            10 => I::IntRem {
                dst: self.val()?,
                lhs: self.val()?,
                rhs: self.val()?,
                fail: self.block()?,
            },
            11 => I::CmpEq { dst: self.val()?, lhs: self.val()?, rhs: self.val()? },
            12 => I::CmpLt { dst: self.val()?, lhs: self.val()?, rhs: self.val()? },
            13 => I::MakeTuple {
                dst: self.val()?,
                elems: self.vals()?,
                stack_alloc: self.bool()?,
            },
            14 => I::TupleGet { dst: self.val()?, tuple: self.val()?, idx: self.u32()? },
            15 => I::MakeCons { dst: self.val()?, head: self.val()?, tail: self.val()? },
            16 => I::ConsHead { dst: self.val()?, list: self.val()? },
            17 => I::ConsTail { dst: self.val()?, list: self.val()? },
            18 => I::CallDirect {
                dsts: self.vals()?,
                callee: FuncId(self.u32()?),
                args: self.vals()?,
                exc: self.opt_block()?,
            },
            19 => I::CallBif {
                dst: self.val()?,
                mod_atom: self.u32()?,
                fun_atom: self.u32()?,
                args: self.vals()?,
                exc: self.opt_block()?,
            },
            20 => I::CallApply {
                dst: self.val()?,
                mod_val: self.val()?,
                fun_val: self.val()?,
                args: self.vals()?,
                exc: self.opt_block()?,
            },
            21 => I::Send {
                dst: self.val()?,
                pid: self.val()?,
                msg: self.val()?,
                move_unique: self.bool()?,
            },
            22 => I::RecvPeek { dst: self.val()?, has_msg: self.val()? },
            23 => {
                let timeout = match self.u8()? {
                    0 => None,
                    1 => Some(self.val()?),
                    _ => return None,
                };
                I::RecvWait { timeout, timeout_bb: self.opt_block()? }
            }
            24 => I::RecvRemove,
            25 => I::RedsCheck { cost: self.u32()? },
            26 => I::HeapCheck { words: self.u32()? },
            27 => I::Line { line: self.u32()? },
            28 => I::ConstLiteral { dst: self.val()?, lit: self.u32()? },
            29 => I::MakeFun {
                dst: self.val()?,
                callee: FuncId(self.u32()?),
                free: self.vals()?,
            },
            30 => I::CallFun {
                dst: self.val()?,
                fun_val: self.val()?,
                args: self.vals()?,
                exc: self.opt_block()?,
            },
            31 => I::Prim {
                dsts: self.vals()?,
                op: self.prim()?,
                args: self.vals()?,
                fail: self.opt_block()?,
            },
            _ => return None,
        })
    }

    fn term(&mut self) -> Option<SsaTerm> {
        Some(match self.u8()? {
            0 => SsaTerm::Return(self.vals()?),
            1 => SsaTerm::Jump { target: self.block()?, args: self.vals()? },
            2 => SsaTerm::Branch {
                cond: self.val()?,
                then_bb: self.block()?,
                then_args: self.vals()?,
                else_bb: self.block()?,
                else_args: self.vals()?,
            },
            3 => SsaTerm::TailCallDirect { callee: FuncId(self.u32()?), args: self.vals()? },
            4 => SsaTerm::Raise { class: self.u64()?, reason: self.val()? },
            5 => SsaTerm::Unreachable,
            6 => {
                let val = self.val()?;
                let kind = match self.u8()? {
                    0 => SwitchKind::Exact,
                    1 => SwitchKind::TupleArity,
                    _ => return None,
                };
                let nc = self.len()?;
                let mut cases = Vec::with_capacity(nc);
                for _ in 0..nc {
                    let key = match self.u8()? {
                        0 => SwitchKey::Small(self.i64()?),
                        1 => SwitchKey::Atom(self.u32()?),
                        _ => return None,
                    };
                    cases.push(SwitchCase { key, target: self.block()?, args: self.vals()? });
                }
                SsaTerm::Switch {
                    val,
                    kind,
                    cases,
                    default: self.block()?,
                    default_args: self.vals()?,
                }
            }
            7 => SsaTerm::TailCallApply {
                mod_val: self.val()?,
                fun_val: self.val()?,
                args: self.vals()?,
            },
            8 => SsaTerm::TailCallFun { fun_val: self.val()?, args: self.vals()? },
            9 => SsaTerm::TailCallBif {
                mod_atom: self.u32()?,
                fun_atom: self.u32()?,
                args: self.vals()?,
            },
            _ => return None,
        })
    }

    fn prim(&mut self) -> Option<PrimOp> {
        decode_prim(self)
    }

    fn fact(&mut self) -> Option<ValFact> {
        Some(match self.u8()? {
            0 => ValFact::Any,
            1 => ValFact::SmallInt { lo: self.i64()?, hi: self.i64()? },
            2 => ValFact::Atom { id: self.u32()? },
            3 => ValFact::Boolean,
            4 => ValFact::Nil,
            5 => ValFact::Tuple { arity: self.u32()? },
            6 => ValFact::Float,
            _ => return None,
        })
    }

    fn facts(&mut self) -> Option<Vec<ValFact>> {
        let n = self.len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.fact()?);
        }
        Some(v)
    }

    fn bitset(&mut self) -> Option<BitSet> {
        let n = self.len()?;
        let mut words = Vec::with_capacity(n);
        for _ in 0..n {
            words.push(self.u64()?);
        }
        Some(BitSet { words })
    }
}

/// Canonical bytes of `f` (also the IR part of the V3 key).
pub fn encode_function(f: &SsaFunction) -> Vec<u8> {
    let mut e = Enc::default();
    e.function(f);
    e.out
}

/// Inverse of `encode_function` (`None` on malformed or trailing bytes).
pub fn decode_function(bytes: &[u8]) -> Option<SsaFunction> {
    let mut d = Dec { b: bytes, at: 0 };
    let f = d.function()?;
    (d.at == bytes.len()).then_some(f)
}

// ---------------------------------------------------------------------------------------------
// Keyed context (Route B P3): the only context of the function-local V3 runner.
// ---------------------------------------------------------------------------------------------

/// Function `index` at the start of the scalar rounds: its body, value facts and executable
/// set (the runner's working state).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Own<'a> {
    pub index: u32,
    pub f: Cow<'a, SsaFunction>,
    pub vals: Cow<'a, [ValFact]>,
    pub exec: Cow<'a, BitSet>,
}

/// What `redirect_all` reads of a Dual ABI worker when it redirects a call to its wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerView<'a> {
    pub ret_types: Option<Cow<'a, [ValType]>>,
    pub rets: Option<Cow<'a, [ValFact]>>,
    pub accepted: bool,
}

/// One Dual ABI role of a function (0: wrapper, 1: worker, 2: generic clone) with its plan;
/// a wrapper also carries its worker's view.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Role<'a> {
    pub role: u8,
    pub plan: Cow<'a, Spec>,
    pub worker: Option<WorkerView<'a>>,
}

/// A function the body names (`CallDirect`, `TailCallDirect`, `MakeFun`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Callee<'a> {
    pub id: u32,
    pub in_range: bool,
    pub rets: Option<Cow<'a, [ValFact]>>,
    pub accepted: bool,
    pub roles: Vec<Role<'a>>,
}

/// Everything the function-local V3 runner (`run_local`) can read, and the only thing the V3
/// key is computed from (`KeyedContext::key`, one serializer over this struct).
///
/// `run_local` materializes a *neutral shell* from this value alone (every table entry the
/// context does not name is a fixed placeholder; the function table's length is
/// `table_len()`), so its result is a function of the context by construction: a cache hit
/// replays `R(ctx)` for the same `ctx` (`META-V3-RUNNER`), and the key covers every input of
/// `R` because `R` has no other argument. Residual (stated in `META-V3-RUNNER`): the lengths
/// of the shell's atom table and literal pool are this build's, not the context's; the steps
/// read them only as bounds of ids the context names (whose in-range bit is in the context),
/// which `audit_keyed_context` checks by padding both tables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyedContext<'a> {
    /// `compiler_id::compiler_digest()`: the code of `R` (`META-V3-ID`).
    pub compiler: [u8; 32],
    pub own: Own<'a>,
    pub own_rets: Option<Cow<'a, [ValFact]>>,
    pub own_accepted: bool,
    pub own_roles: Vec<Role<'a>>,
    /// Sorted by id, each once.
    pub callees: Vec<Callee<'a>>,
    /// The deep closure of the literal nodes the body names, sorted by id (`None`: out of
    /// range).
    pub literals: Vec<(u32, Option<Cow<'a, LitNode>>)>,
    /// Every atom id the body, the facts above and the literals name, plus the frozen
    /// well-known atoms, sorted (`None`: out of range).
    pub atoms: Vec<(u32, Option<Cow<'a, str>>)>,
}

const CTX_MAGIC: &[u8] = b"beamc-v3-ctx-v2";

fn opt_facts(e: &mut Enc, v: Option<&[ValFact]>) {
    match v {
        None => e.u8(0),
        Some(r) => {
            e.u8(1);
            e.facts(r);
        }
    }
}

fn opt_tys(e: &mut Enc, v: Option<&[ValType]>) {
    match v {
        None => e.u8(0),
        Some(t) => {
            e.u8(1);
            e.tys(t);
        }
    }
}

fn spec_bytes(e: &mut Enc, sp: &Spec) {
    let Spec { wrapper, worker, params, rets, orig_params, orig_rets, generic } = sp;
    e.u64(*wrapper as u64);
    e.u64(*worker as u64);
    e.tys(params);
    e.tys(rets);
    e.tys(orig_params);
    e.tys(orig_rets);
    match generic {
        None => e.u8(0),
        Some(g) => {
            e.u8(1);
            e.u64(*g as u64);
        }
    }
}

fn roles_bytes(e: &mut Enc, rs: &[Role<'_>]) {
    e.len(rs.len());
    for r in rs {
        let Role { role, plan, worker } = r;
        e.u8(*role);
        spec_bytes(e, plan);
        match worker {
            None => e.u8(0),
            Some(WorkerView { ret_types, rets, accepted }) => {
                e.u8(1);
                opt_tys(e, ret_types.as_deref());
                opt_facts(e, rets.as_deref());
                e.bool(*accepted);
            }
        }
    }
}

impl KeyedContext<'_> {
    /// The single serializer of the context: tagged, length-prefixed, every field (the
    /// destructuring below has no `..`, so a new field does not compile until it is encoded).
    /// `decode` is its left inverse, hence it is injective (`META-V3-SER`).
    pub fn serialize(&self, e: &mut Enc) {
        let KeyedContext { compiler, own, own_rets, own_accepted, own_roles, callees, literals, atoms } =
            self;
        e.out.extend_from_slice(CTX_MAGIC);
        e.out.extend_from_slice(compiler);
        let Own { index, f, vals, exec } = own;
        e.u32(*index);
        e.function(f);
        e.facts(vals);
        e.bitset(exec);
        opt_facts(e, own_rets.as_deref());
        e.bool(*own_accepted);
        roles_bytes(e, own_roles);
        e.len(callees.len());
        for c in callees {
            let Callee { id, in_range, rets, accepted, roles } = c;
            e.u32(*id);
            e.bool(*in_range);
            opt_facts(e, rets.as_deref());
            e.bool(*accepted);
            roles_bytes(e, roles);
        }
        e.len(literals.len());
        for (l, node) in literals {
            e.u32(*l);
            match node {
                None => e.u8(0),
                Some(n) => {
                    e.u8(1);
                    e.lit_node(n);
                }
            }
        }
        e.len(atoms.len());
        for (a, name) in atoms {
            e.u32(*a);
            match name {
                None => e.u8(0),
                Some(s) => {
                    e.u8(1);
                    e.bytes(s.as_bytes());
                }
            }
        }
    }

    /// The serialized context.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut e = Enc::default();
        self.serialize(&mut e);
        e.out
    }

    /// The V3 key: `SHA-256(schema ‖ serialize(self))` (length-prefixed parts); `None` when a
    /// length does not fit its `u32` prefix (the encoding would not be injective: the function
    /// is then not cached).
    pub fn key(&self) -> Option<CacheKey> {
        let mut e = Enc::default();
        self.serialize(&mut e);
        if e.overflow {
            return None;
        }
        let mut h = Sha256::new();
        put_part(&mut h, V3_CAS_SCHEMA.as_bytes());
        // Validated and unvalidated runs may differ (a rejection keeps a pass's input).
        put_part(&mut h, if crate::pipeline::opt_verify_enabled() { b"opt-verify" } else { b"" });
        put_part(&mut h, &e.out);
        Some(CacheKey(h.finish()))
    }

    /// Left inverse of `serialize` (`None` on malformed or trailing bytes).
    pub fn decode(bytes: &[u8]) -> Option<KeyedContext<'static>> {
        let mut d = Dec { b: bytes, at: 0 };
        if d.take(CTX_MAGIC.len())? != CTX_MAGIC {
            return None;
        }
        let compiler: [u8; 32] = d.take(32)?.try_into().ok()?;
        let index = d.u32()?;
        let f = d.function()?;
        let vals = d.facts()?;
        let exec = d.bitset()?;
        let own_rets = d.opt_facts()?;
        let own_accepted = d.bool()?;
        let own_roles = d.roles()?;
        let n = d.len()?;
        let mut callees = Vec::with_capacity(n);
        for _ in 0..n {
            callees.push(Callee {
                id: d.u32()?,
                in_range: d.bool()?,
                rets: d.opt_facts()?,
                accepted: d.bool()?,
                roles: d.roles()?,
            });
        }
        let n = d.len()?;
        let mut literals = Vec::with_capacity(n);
        for _ in 0..n {
            let l = d.u32()?;
            let node = match d.u8()? {
                0 => None,
                1 => Some(Cow::Owned(d.lit_node()?)),
                _ => return None,
            };
            literals.push((l, node));
        }
        let n = d.len()?;
        let mut atoms = Vec::with_capacity(n);
        for _ in 0..n {
            let a = d.u32()?;
            let name = match d.u8()? {
                0 => None,
                1 => Some(Cow::Owned(String::from_utf8(d.bytes()?).ok()?)),
                _ => return None,
            };
            atoms.push((a, name));
        }
        let ctx = KeyedContext {
            compiler,
            own: Own {
                index,
                f: Cow::Owned(f),
                vals: Cow::Owned(vals),
                exec: Cow::Owned(exec),
            },
            own_rets,
            own_accepted,
            own_roles,
            callees,
            literals,
            atoms,
        };
        (d.at == bytes.len()).then_some(ctx)
    }

    /// Length of the shell's function table: one past the largest function id the context
    /// names (itself, its callees, and the wrapper / worker / generic clone of every plan).
    pub fn table_len(&self) -> usize {
        let mut m = self.own.index as usize;
        for c in &self.callees {
            m = m.max(c.id as usize);
        }
        for r in self.own_roles.iter().chain(self.callees.iter().flat_map(|c| c.roles.iter())) {
            m = m.max(r.plan.wrapper).max(r.plan.worker);
            if let Some(g) = r.plan.generic {
                m = m.max(g);
            }
        }
        m + 1
    }

    /// Whether the shell reproduces the program exactly where the context speaks (every named
    /// function in range with its facts present). Otherwise the function runs on the global
    /// path and is never cached.
    fn faithful(&self) -> bool {
        let roles_ok = |rs: &[Role<'_>]| {
            rs.iter().all(|r| match (&r.worker, r.role) {
                (Some(w), 0) => w.ret_types.is_some() && w.rets.is_some(),
                (None, 0) => false,
                _ => true,
            })
        };
        self.own.f.id.0 == self.own.index
            && self.own_rets.is_some()
            && roles_ok(&self.own_roles)
            && self
                .callees
                .iter()
                .all(|c| c.in_range && c.rets.is_some() && roles_ok(&c.roles))
            // Function ids are `u32`: a plan naming a larger index has no slot to stand for.
            && self.table_len() <= u32::MAX as usize
    }
}

impl Dec<'_> {
    fn opt_facts(&mut self) -> Option<Option<Cow<'static, [ValFact]>>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(Cow::Owned(self.facts()?))),
            _ => None,
        }
    }

    fn opt_tys(&mut self) -> Option<Option<Cow<'static, [ValType]>>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(Cow::Owned(self.tys()?))),
            _ => None,
        }
    }

    fn spec(&mut self) -> Option<Spec> {
        let wrapper = usize::try_from(self.u64()?).ok()?;
        let worker = usize::try_from(self.u64()?).ok()?;
        let params = self.tys()?;
        let rets = self.tys()?;
        let orig_params = self.tys()?;
        let orig_rets = self.tys()?;
        let generic = match self.u8()? {
            0 => None,
            1 => Some(usize::try_from(self.u64()?).ok()?),
            _ => return None,
        };
        Some(Spec { wrapper, worker, params, rets, orig_params, orig_rets, generic })
    }

    fn roles(&mut self) -> Option<Vec<Role<'static>>> {
        let n = self.len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            let role = self.u8()?;
            let plan = Cow::Owned(self.spec()?);
            let worker = match self.u8()? {
                0 => None,
                1 => Some(WorkerView {
                    ret_types: self.opt_tys()?,
                    rets: self.opt_facts()?,
                    accepted: self.bool()?,
                }),
                _ => return None,
            };
            v.push(Role { role, plan, worker });
        }
        Some(v)
    }

    fn lit_list(&mut self) -> Option<Vec<u32>> {
        self.u32s()
    }

    pub(crate) fn lit_node(&mut self) -> Option<LitNode> {
        Some(match self.u8()? {
            0 => LitNode::Small(self.i64()?),
            1 => LitNode::BigInt { negative: self.bool()?, magnitude_le: self.bytes()? },
            2 => LitNode::Atom(self.u32()?),
            3 => LitNode::Nil,
            4 => LitNode::FloatBits(self.u64()?),
            5 => LitNode::Tuple(self.lit_list()?),
            6 => LitNode::Cons { head: self.u32()?, tail: self.u32()? },
            7 => LitNode::Binary { bytes: self.bytes()?, bit_size: self.u64()? },
            8 => LitNode::Map { keys: self.lit_list()?, values: self.lit_list()? },
            9 => LitNode::ExternalFun {
                mod_atom: self.u32()?,
                fun_atom: self.u32()?,
                arity: self.u32()?,
            },
            10 => LitNode::NativeRecord {
                mod_atom: self.u32()?,
                name_atom: self.u32()?,
                exported: self.bool()?,
                field_atoms: self.u32s()?,
                values: self.lit_list()?,
            },
            _ => return None,
        })
    }
}

/// The program state the contexts are taken from (the start of the scalar rounds).
pub struct ProgramView<'a> {
    pub p: &'a SsaProgram,
    pub fx: &'a Facts,
    pub specs: &'a [Spec],
    pub roles: &'a SpecRoles,
    pub compiler: [u8; 32],
}

fn roles_of<'a>(v: &ProgramView<'a>, x: usize, e: &mut Enc) -> Vec<Role<'a>> {
    v.roles
        .of(x)
        .iter()
        .map(|&(role, s)| {
            let plan = &v.specs[s as usize];
            let worker = (role == 0).then(|| {
                let w = plan.worker;
                let rets = v.fx.rets.get(w).map(|r| {
                    e.facts(r);
                    Cow::Borrowed(r.as_slice())
                });
                WorkerView {
                    ret_types: v.p.functions.get(w).map(|g| Cow::Borrowed(g.ret_types.as_slice())),
                    rets,
                    accepted: v.fx.accepted.contains(w),
                }
            });
            Role { role, plan: Cow::Borrowed(plan), worker }
        })
        .collect()
}

/// The keyed context of function `i` (borrowing the program state).
pub fn keyed_context<'a>(v: &ProgramView<'a>, i: usize) -> KeyedContext<'a> {
    let p = v.p;
    let fx = v.fx;
    let n = p.functions.len();
    let f = &p.functions[i];
    // `e` only collects the ids the encoded data names; its bytes are discarded.
    let mut e = Enc::default();
    e.function(f);
    let vals: Cow<'a, [ValFact]> = match fx.vals.get(i) {
        Some(v) => Cow::Borrowed(v.as_slice()),
        None => Cow::Owned(Vec::new()),
    };
    e.facts(&vals);
    let exec: Cow<'a, BitSet> = match fx.exec.get(i) {
        Some(x) => Cow::Borrowed(x),
        None => Cow::Owned(BitSet::new(0)),
    };
    let own_rets = fx.rets.get(i).map(|r| {
        e.facts(r);
        Cow::Borrowed(r.as_slice())
    });
    let own_roles = roles_of(v, i, &mut e);
    let mut funcs = std::mem::take(&mut e.funcs);
    funcs.sort_unstable();
    funcs.dedup();
    let callees: Vec<Callee<'a>> = funcs
        .iter()
        .map(|&c| {
            let cu = c as usize;
            let rets = fx.rets.get(cu).map(|r| {
                e.facts(r);
                Cow::Borrowed(r.as_slice())
            });
            Callee {
                id: c,
                in_range: cu < n,
                rets,
                accepted: fx.accepted.contains(cu),
                roles: roles_of(v, cu, &mut e),
            }
        })
        .collect();
    // Literals: the deep closure of the referenced nodes.
    let mut seen: std::collections::HashSet<u32> = std::collections::HashSet::new();
    let mut literals: Vec<(u32, Option<Cow<'a, LitNode>>)> = Vec::new();
    let mut work = std::mem::take(&mut e.lits);
    while let Some(l) = work.pop() {
        if !seen.insert(l) {
            continue;
        }
        e.lits.clear();
        match p.literals.get(l as usize) {
            Some(node) => {
                e.lit_node(node);
                literals.push((l, Some(Cow::Borrowed(node))));
            }
            None => literals.push((l, None)),
        }
        work.extend_from_slice(&e.lits);
        e.out.clear();
    }
    literals.sort_unstable_by_key(|(l, _)| *l);
    let mut atoms = std::mem::take(&mut e.atoms);
    atoms.extend(0..beamc_core::abi::WELL_KNOWN_ATOM_COUNT);
    atoms.sort_unstable();
    atoms.dedup();
    let atoms = atoms
        .into_iter()
        .map(|a| (a, p.atom_table.get(a as usize).map(|s| Cow::Borrowed(s.as_str()))))
        .collect();
    KeyedContext {
        compiler: v.compiler,
        own: Own {
            index: i as u32,
            f: Cow::Borrowed(f),
            vals,
            exec,
        },
        own_rets,
        own_accepted: fx.accepted.contains(i),
        own_roles,
        callees,
        literals,
        atoms,
    }
}

/// Dual ABI roles of the functions at the start of the rounds: `(role, spec index)` per
/// function (role 0: wrapper, 1: worker, 2: generic clone).
pub struct SpecRoles {
    by_fn: Vec<Vec<(u8, u32)>>,
}

impl SpecRoles {
    pub fn new(n: usize, specs: &[Spec]) -> SpecRoles {
        let mut by_fn: Vec<Vec<(u8, u32)>> = vec![Vec::new(); n];
        for (s, sp) in specs.iter().enumerate() {
            for (role, x) in [(0u8, Some(sp.wrapper)), (1, Some(sp.worker)), (2, sp.generic)] {
                if let Some(x) = x.filter(|&x| x < n) {
                    by_fn[x].push((role, s as u32));
                }
            }
        }
        SpecRoles { by_fn }
    }

    fn of(&self, f: usize) -> &[(u8, u32)] {
        self.by_fn.get(f).map(|v| v.as_slice()).unwrap_or(&[])
    }
}

fn put_part(h: &mut Sha256, b: &[u8]) {
    h.update(&(b.len() as u64).to_le_bytes());
    h.update(b);
}

// ---------------------------------------------------------------------------------------------
// The function-local runner.
// ---------------------------------------------------------------------------------------------

fn empty_function() -> SsaFunction {
    SsaFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity: 0,
        conv: CallConv::Boxed,
        param_types: Vec::new(),
        ret_types: Vec::new(),
        blocks: Vec::new(),
        val_types: Vec::new(),
    }
}

/// How many local runs reached each whole-program step (corpus coverage evidence).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct LocalCounts {
    /// `spec_loops` ran (the function has natural loops in round 1) and created no clone.
    pub spec_tried: usize,
    /// `redirect_all` ran (the function calls a Dual ABI wrapper).
    pub redirected: usize,
    /// A Dual ABI worker's `spec_return` candidacy was checked (and declined).
    pub worker_checked: usize,
}

impl LocalCounts {
    pub fn add(&mut self, o: &LocalCounts) {
        self.spec_tried += o.spec_tried;
        self.redirected += o.redirected;
        self.worker_checked += o.worker_checked;
    }
}

/// Whether `f` calls (directly or in tail position) the wrapper of a plan in `specs`, other
/// than itself: otherwise `redirect_all` leaves it unchanged.
fn calls_wrapper(f: &SsaFunction, specs: &[Spec]) -> bool {
    let is_w = |c: FuncId| c != f.id && specs.iter().any(|s| s.wrapper == c.0 as usize);
    f.blocks.iter().any(|b| {
        b.instrs.iter().any(|ins| matches!(ins, SsaInstr::CallDirect { callee, .. } if is_w(*callee)))
            || matches!(b.term, SsaTerm::TailCallDirect { callee, .. } if is_w(callee))
    })
}

/// The V3 scalar rounds and `finish_one` of function `i` in the global order
/// (`opt::optimize_program_with_stats`): per round `scalar_pre`, in round 1 `spec_loops` (only
/// on a function with natural loops, as the driver's sequential step), `scalar_post`, then the
/// round end's `redirect_all` and, after round 0, the `spec_return` candidacy of a worker.
/// `None` when the function leaves the function-local fragment (`spec_loops` created clones,
/// or `spec_return` would apply): it then runs on the global path.
fn local_steps(
    p: &mut SsaProgram,
    fx: &mut Facts,
    no_spec: &BitSet,
    specs: &[Spec],
    i: usize,
    is_worker: bool,
    counts: &mut LocalCounts,
) -> Option<OptStats> {
    use beamc_core::opt::{self, cfg, dualabi, spec, specret};
    let mut st = crate::pipeline::local_stats();
    for round in 0..opt::SCALAR_ROUNDS {
        opt::scalar_pre(p, fx, i, &mut st);
        if round == 1 {
            let f = &p.functions[i];
            if !cfg::natural_loops(f, &cfg::build(f)).headers.is_empty() {
                let created = spec::spec_loops(p, i, fx, no_spec);
                if !created.is_empty() {
                    return None;
                }
                counts.spec_tried += 1;
            }
        }
        opt::scalar_post(p, fx, i, &mut st);
        if calls_wrapper(&p.functions[i], specs) {
            counts.redirected += 1;
            dualabi::redirect_all(p, fx, specs);
        }
        if round == 0 && is_worker {
            if specret::candidate(p, i) {
                return None;
            }
            counts.worker_checked += 1;
        }
    }
    opt::finish_one(&mut p.functions[i], &mut st);
    Some(st)
}

/// A worker's private program, holding nothing but placeholders between runs (atom names
/// `""`, literal nodes `Nil`, empty function stubs, facts and plans).
pub struct NeutralShell {
    p: SsaProgram,
    fx: Facts,
    no_spec: BitSet,
    specs: Vec<Spec>,
    atoms: usize,
    lits: usize,
}

impl NeutralShell {
    /// A shell whose atom table and literal pool have `atoms` / `lits` entries (this build's).
    pub fn new(atoms: usize, lits: usize) -> NeutralShell {
        NeutralShell {
            p: SsaProgram {
                atom_table: vec![String::new(); atoms],
                literals: vec![LitNode::Nil; lits],
                ..SsaProgram::default()
            },
            fx: Facts {
                vals: Vec::new(),
                rets: Vec::new(),
                exec: Vec::new(),
                accepted: BitSet::new(0),
            },
            no_spec: BitSet::new(0),
            specs: Vec::new(),
            atoms,
            lits,
        }
    }

    fn set_len(&mut self, n: usize) {
        self.p.functions.resize_with(n, empty_function);
        self.fx.vals.resize_with(n, Vec::new);
        self.fx.rets.resize_with(n, Vec::new);
        self.fx.exec.resize_with(n, || BitSet::new(0));
        let w = n.div_ceil(64);
        self.fx.accepted.words.resize(w, 0);
        self.no_spec.words.resize(w, 0);
    }

    fn install_roles(&mut self, rs: &[Role<'_>], own: usize, touched: &mut Vec<usize>) {
        for r in rs {
            if !self.specs.iter().any(|s| s == r.plan.as_ref()) {
                self.specs.push(r.plan.clone().into_owned());
            }
            if let (0, Some(w)) = (r.role, &r.worker) {
                let wi = r.plan.worker;
                if wi != own {
                    if let Some(t) = &w.ret_types {
                        self.p.functions[wi].ret_types = t.to_vec();
                    }
                    if let Some(x) = &w.rets {
                        self.fx.rets[wi] = x.to_vec();
                    }
                    if w.accepted {
                        self.fx.accepted.insert(wi);
                    }
                    touched.push(wi);
                }
            }
        }
    }

    /// Restore the placeholders (`touched`: the function slots written).
    fn reset(&mut self, ctx: &KeyedContext<'_>, touched: &[usize], len: usize) {
        for &x in touched {
            if x < self.p.functions.len() {
                self.p.functions[x] = empty_function();
                self.fx.vals[x] = Vec::new();
                self.fx.rets[x] = Vec::new();
                self.fx.exec[x] = BitSet::new(0);
            }
        }
        // Drop anything a step appended, then clear the bit sets entirely.
        self.set_len(len);
        self.fx.accepted.words.iter_mut().for_each(|w| *w = 0);
        self.no_spec.words.iter_mut().for_each(|w| *w = 0);
        self.specs.clear();
        self.p.literals.truncate(self.lits);
        self.p.atom_table.truncate(self.atoms);
        for (l, _) in &ctx.literals {
            if let Some(slot) = self.p.literals.get_mut(*l as usize) {
                *slot = LitNode::Nil;
            }
        }
        for (a, _) in &ctx.atoms {
            if let Some(s) = self.p.atom_table.get_mut(*a as usize) {
                s.clear();
            }
        }
        debug_assert!(self.is_neutral(), "a V3 step wrote outside its function in the shell");
    }

    /// Whether every slot holds its placeholder again (a full scan: function table, facts,
    /// plans, atom table, literal pool). The driver runs it once per worker after its batch:
    /// a step that wrote outside its own function would have left something behind, and then
    /// none of that worker's results is used (`META-V3-RUNNER` in release builds, not only
    /// under `debug_assert!`).
    pub fn is_neutral(&self) -> bool {
        let e = empty_function();
        self.p.functions.iter().all(|f| *f == e)
            && self.fx.vals.iter().all(|v| v.is_empty())
            && self.fx.rets.iter().all(|v| v.is_empty())
            && self.fx.exec.iter().all(|x| x.words.is_empty())
            && self.fx.accepted.words.iter().all(|&w| w == 0)
            && self.no_spec.words.iter().all(|&w| w == 0)
            && self.specs.is_empty()
            && self.p.atom_table.iter().all(|s| s.is_empty())
            && self.p.literals.iter().all(|l| *l == LitNode::Nil)
            && self.p.exports.is_empty()
            && self.p.on_load.is_empty()
            && self.p.records.is_empty()
    }
}

/// What `run_local` produced for one function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// The function's rounds are function-local: its final body, facts and counters.
    Local(Box<V3Entry>),
    /// It leaves the function-local fragment: run it on the global path (never cached).
    Global,
}

/// The function-local V3 runner `R`: the scalar rounds and `finish_one` of `ctx.own`, run in
/// `sh` after materializing `ctx` there (and nothing else), so the result is a function of
/// `ctx` alone.
pub fn run_local(sh: &mut NeutralShell, ctx: &KeyedContext<'_>, counts: &mut LocalCounts) -> Outcome {
    if !ctx.faithful() {
        return Outcome::Global;
    }
    let i = ctx.own.index as usize;
    let len = ctx.table_len();
    sh.set_len(len);
    let mut touched: Vec<usize> = vec![i];
    sh.p.functions[i] = ctx.own.f.clone().into_owned();
    sh.fx.vals[i] = ctx.own.vals.to_vec();
    sh.fx.exec[i] = ctx.own.exec.clone().into_owned();
    if let Some(r) = &ctx.own_rets {
        sh.fx.rets[i] = r.to_vec();
    }
    if ctx.own_accepted {
        sh.fx.accepted.insert(i);
    }
    let mut is_worker = false;
    for r in &ctx.own_roles {
        match r.role {
            1 => is_worker = true,
            2 => {
                sh.no_spec.insert(i);
            }
            _ => {}
        }
    }
    sh.install_roles(&ctx.own_roles, i, &mut touched);
    for c in &ctx.callees {
        let ci = c.id as usize;
        if ci != i {
            if let Some(r) = &c.rets {
                sh.fx.rets[ci] = r.to_vec();
            }
            if c.accepted {
                sh.fx.accepted.insert(ci);
            }
            touched.push(ci);
        }
        sh.install_roles(&c.roles, i, &mut touched);
    }
    for (l, node) in &ctx.literals {
        if let (Some(n), Some(slot)) = (node, sh.p.literals.get_mut(*l as usize)) {
            *slot = n.clone().into_owned();
        }
    }
    for (a, name) in &ctx.atoms {
        if let (Some(n), Some(slot)) = (name, sh.p.atom_table.get_mut(*a as usize)) {
            slot.push_str(n);
        }
    }
    let specs = std::mem::take(&mut sh.specs);
    let st = local_steps(&mut sh.p, &mut sh.fx, &sh.no_spec, &specs, i, is_worker, counts);
    sh.specs = specs;
    let out = match st {
        Some(stats) => {
            let f = std::mem::replace(&mut sh.p.functions[i], empty_function());
            let vals = std::mem::take(&mut sh.fx.vals[i]);
            let exec = std::mem::replace(&mut sh.fx.exec[i], BitSet::new(0));
            Outcome::Local(Box::new(V3Entry { f, vals, exec, stats }))
        }
        None => Outcome::Global,
    };
    sh.reset(ctx, &touched, len);
    out
}

// ---------------------------------------------------------------------------------------------
// Entries.
// ---------------------------------------------------------------------------------------------

/// What a V3 entry replays: the function after the rounds and `finish_one`, its final value
/// facts and executable-block set, and the counters its rounds added.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V3Entry {
    pub f: SsaFunction,
    pub vals: Vec<ValFact>,
    pub exec: BitSet,
    pub stats: OptStats,
}

const ENTRY_MAGIC: &[u8] = b"v3e2";
/// A stored `Outcome::Global`: the function leaves the function-local fragment, so a later
/// build runs it on the global path without first running `run_local` (whatever such a marker
/// says, the global path computes from the real program: it can only cost a recomputation).
const GLOBAL_MAGIC: &[u8] = b"v3g2";
const ENTRY_DIGEST_TAG: &[u8] = b"beamc-v3-entry-v2";

fn stats_bytes(e: &mut Enc, s: &OptStats) {
    let OptStats {
        facts_accepted,
        facts_rejected,
        inlined,
        tco_loops,
        sroa_sites,
        dual_abi,
        gvn_removed,
        licm_hoisted,
        unboxed,
        sroa_phis,
        spec_loops,
        escape,
        flags_cleared,
        bs_starts_hoisted,
        spec_returns,
        boxes_sunk,
        fell_back,
        opt_verify_on,
        opt_verify_validated,
        opt_verify_rejected,
        opt_verify_reject_fn,
        opt_verify_reject_pass,
        opt_verify_reject_code,
    } = s;
    for x in [
        facts_accepted,
        facts_rejected,
        inlined,
        tco_loops,
        sroa_sites,
        dual_abi,
        gvn_removed,
        licm_hoisted,
        unboxed,
        sroa_phis,
        spec_loops,
        flags_cleared,
        bs_starts_hoisted,
        spec_returns,
        boxes_sunk,
    ] {
        e.u32(*x);
    }
    let beamc_core::opt::escape::EscapeStats { stack_alloc, move_on_send, inplace_reuse_verified, rejected } =
        escape;
    for x in [stack_alloc, move_on_send, inplace_reuse_verified, rejected] {
        e.u32(*x);
    }
    e.bool(*fell_back);
    e.bool(*opt_verify_on);
    e.u32(*opt_verify_validated);
    e.u32(*opt_verify_rejected);
    e.u32(*opt_verify_reject_fn);
    e.u32(u32::from(*opt_verify_reject_pass));
    e.u32(u32::from(*opt_verify_reject_code));
}

impl Dec<'_> {
    fn stats(&mut self) -> Option<OptStats> {
        // Field order of `stats_bytes`; a struct literal, so a new counter does not compile
        // until it is decoded too.
        let facts_accepted = self.u32()?;
        let facts_rejected = self.u32()?;
        let inlined = self.u32()?;
        let tco_loops = self.u32()?;
        let sroa_sites = self.u32()?;
        let dual_abi = self.u32()?;
        let gvn_removed = self.u32()?;
        let licm_hoisted = self.u32()?;
        let unboxed = self.u32()?;
        let sroa_phis = self.u32()?;
        let spec_loops = self.u32()?;
        let flags_cleared = self.u32()?;
        let bs_starts_hoisted = self.u32()?;
        let spec_returns = self.u32()?;
        let boxes_sunk = self.u32()?;
        let escape = beamc_core::opt::escape::EscapeStats {
            stack_alloc: self.u32()?,
            move_on_send: self.u32()?,
            inplace_reuse_verified: self.u32()?,
            rejected: self.u32()?,
        };
        let fell_back = self.bool()?;
        let opt_verify_on = self.bool()?;
        let opt_verify_validated = self.u32()?;
        let opt_verify_rejected = self.u32()?;
        let opt_verify_reject_fn = self.u32()?;
        let opt_verify_reject_pass = u8::try_from(self.u32()?).ok()?;
        let opt_verify_reject_code = u8::try_from(self.u32()?).ok()?;
        Some(OptStats {
            facts_accepted,
            facts_rejected,
            inlined,
            tco_loops,
            sroa_sites,
            dual_abi,
            gvn_removed,
            licm_hoisted,
            unboxed,
            sroa_phis,
            spec_loops,
            escape,
            flags_cleared,
            bs_starts_hoisted,
            spec_returns,
            boxes_sunk,
            fell_back,
            opt_verify_on,
            opt_verify_validated,
            opt_verify_rejected,
            opt_verify_reject_fn,
            opt_verify_reject_pass,
            opt_verify_reject_code,
        })
    }
}

/// Add every counter of `src` into `dst` (`fell_back` is or-ed; exhaustive, so a new counter
/// does not compile until it is merged here and stored by `stats_bytes`).
pub fn add_stats(dst: &mut OptStats, src: &OptStats) {
    let OptStats {
        facts_accepted,
        facts_rejected,
        inlined,
        tco_loops,
        sroa_sites,
        dual_abi,
        gvn_removed,
        licm_hoisted,
        unboxed,
        sroa_phis,
        spec_loops,
        escape,
        flags_cleared,
        bs_starts_hoisted,
        spec_returns,
        boxes_sunk,
        fell_back,
        opt_verify_on,
        opt_verify_validated,
        opt_verify_rejected,
        opt_verify_reject_fn,
        opt_verify_reject_pass,
        opt_verify_reject_code,
    } = *src;
    dst.facts_accepted += facts_accepted;
    dst.facts_rejected += facts_rejected;
    dst.inlined += inlined;
    dst.tco_loops += tco_loops;
    dst.sroa_sites += sroa_sites;
    dst.dual_abi += dual_abi;
    dst.gvn_removed += gvn_removed;
    dst.licm_hoisted += licm_hoisted;
    dst.unboxed += unboxed;
    dst.sroa_phis += sroa_phis;
    dst.spec_loops += spec_loops;
    dst.flags_cleared += flags_cleared;
    dst.bs_starts_hoisted += bs_starts_hoisted;
    dst.spec_returns += spec_returns;
    dst.boxes_sunk += boxes_sunk;
    let beamc_core::opt::escape::EscapeStats { stack_alloc, move_on_send, inplace_reuse_verified, rejected } =
        escape;
    dst.escape.stack_alloc += stack_alloc;
    dst.escape.move_on_send += move_on_send;
    dst.escape.inplace_reuse_verified += inplace_reuse_verified;
    dst.escape.rejected += rejected;
    dst.fell_back |= fell_back;
    beamc_core::opt::add_verify_stats(
        dst,
        &OptStats {
            opt_verify_validated,
            opt_verify_rejected,
            opt_verify_reject_fn,
            opt_verify_reject_pass,
            opt_verify_reject_code,
            opt_verify_on,
            ..OptStats::default()
        },
    );
}

fn entry_digest(key: &CacheKey, body: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    put_part(&mut h, ENTRY_DIGEST_TAG);
    put_part(&mut h, &key.0);
    put_part(&mut h, body);
    h.finish()
}

/// The stored bytes of `R(ctx)` under `key`: the outcome (an entry, or the global marker),
/// then `SHA-256(key ‖ outcome)` (`META-V3-BIND`); `None` when a length does not fit its
/// `u32` prefix (not stored).
pub fn encode_outcome(key: &CacheKey, o: &Outcome) -> Option<Vec<u8>> {
    let mut x = Enc::default();
    match o {
        Outcome::Local(e) => {
            let V3Entry { f, vals, exec, stats } = e.as_ref();
            x.out.extend_from_slice(ENTRY_MAGIC);
            x.function(f);
            x.facts(vals);
            x.bitset(exec);
            stats_bytes(&mut x, stats);
        }
        Outcome::Global => x.out.extend_from_slice(GLOBAL_MAGIC),
    }
    if x.overflow {
        return None;
    }
    let d = entry_digest(key, &x.out);
    x.out.extend_from_slice(&d);
    Some(x.out)
}

/// Why stored bytes were not used.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryError {
    /// The trailing digest is not `SHA-256(key ‖ entry)`: torn, tampered or foreign bytes.
    Digest,
    /// The digest matches but the entry does not decode for this slot.
    Malformed,
}

/// Decode the bytes stored under `key` for function slot `i`; anything but an intact outcome
/// of slot `i` is an error (the caller treats it as a miss).
pub fn decode_outcome(bytes: &[u8], key: &CacheKey, i: usize) -> Result<Outcome, EntryError> {
    let body_len = bytes.len().checked_sub(32).ok_or(EntryError::Digest)?;
    let (body, digest) = bytes.split_at(body_len);
    if entry_digest(key, body) != digest {
        return Err(EntryError::Digest);
    }
    if body == GLOBAL_MAGIC {
        return Ok(Outcome::Global);
    }
    let rest = body.strip_prefix(ENTRY_MAGIC).ok_or(EntryError::Malformed)?;
    let mut d = Dec { b: rest, at: 0 };
    let decoded = (|| {
        let f = d.function()?;
        let vals = d.facts()?;
        let exec = d.bitset()?;
        let stats = d.stats()?;
        Some(V3Entry { f, vals, exec, stats })
    })();
    match decoded {
        Some(e) if d.at == rest.len() && e.f.id.0 as usize == i => Ok(Outcome::Local(Box::new(e))),
        _ => Err(EntryError::Malformed),
    }
}

// ---------------------------------------------------------------------------------------------
// Key audit (tests).
// ---------------------------------------------------------------------------------------------

/// Checks on a real program that function `i`'s runner result depends on its keyed context
/// only, and equals the global path's:
/// * `run_local` in a neutral shell, and again in one whose atom table and literal pool are
///   padded (the `META-V3-RUNNER` residual), give the same outcome;
/// * the same step sequence run in a shell holding the *real* context (real atom names,
///   literal nodes, return facts, accepted bits, plans, `no_spec`, the real function count
///   and signatures) gives the same outcome;
/// * the context's serializer round-trips (`decode` is its left inverse).
///
/// `Err` names the first difference.
pub fn audit_keyed_context(run: &beamc_core::opt::OptRun, i: usize) -> Result<(), String> {
    let n = run.p.functions.len();
    let roles = SpecRoles::new(n, &run.specs);
    let view = ProgramView { p: &run.p, fx: &run.fx, specs: &run.specs, roles: &roles, compiler: [7; 32] };
    let ctx = keyed_context(&view, i);
    let bytes = ctx.to_bytes();
    if KeyedContext::decode(&bytes).as_ref() != Some(&ctx) {
        return Err(format!("function {i}: keyed context does not round-trip"));
    }
    let mut c = LocalCounts::default();
    let mut sh = NeutralShell::new(run.p.atom_table.len(), run.p.literals.len());
    let a = run_local(&mut sh, &ctx, &mut c);
    let mut padded = NeutralShell::new(run.p.atom_table.len() + 7, run.p.literals.len() + 7);
    let b = run_local(&mut padded, &ctx, &mut c);
    // The shortest tables production can build for this context: one past the largest
    // in-range id it names (`pipeline::v3_local_phase` sizes a batch's shells that way).
    let min_atoms = ctx.atoms.iter().filter(|(_, n)| n.is_some()).map(|(a, _)| *a as usize + 1).max();
    let min_lits = ctx.literals.iter().filter(|(_, n)| n.is_some()).map(|(l, _)| *l as usize + 1).max();
    let mut minimal = NeutralShell::new(min_atoms.unwrap_or(0), min_lits.unwrap_or(0));
    let m = run_local(&mut minimal, &ctx, &mut c);
    if a != b || a != m {
        return Err(format!("function {i}: outcome depends on the shell's table lengths"));
    }
    if !(sh.is_neutral() && padded.is_neutral() && minimal.is_neutral()) {
        return Err(format!("function {i}: the shell is not neutral after the run"));
    }
    // The real context: every function's signature, the real tables, facts and plans.
    let mut p = SsaProgram {
        atom_table: run.p.atom_table.clone(),
        functions: run
            .p
            .functions
            .iter()
            .map(|g| SsaFunction { blocks: Vec::new(), val_types: Vec::new(), ..g.clone() })
            .collect(),
        exports: run.p.exports.clone(),
        literals: run.p.literals.clone(),
        on_load: run.p.on_load.clone(),
        records: run.p.records.clone(),
    };
    p.functions[i] = run.p.functions[i].clone();
    let mut vals = vec![Vec::new(); n];
    vals[i] = run.fx.vals[i].clone();
    let mut exec = vec![BitSet::new(0); n];
    exec[i] = run.fx.exec[i].clone();
    let mut fx = Facts { vals, rets: run.fx.rets.clone(), exec, accepted: run.fx.accepted.clone() };
    let is_worker = run.specs.iter().any(|s| s.worker == i);
    let real = if ctx.faithful() {
        match local_steps(&mut p, &mut fx, &run.no_spec, &run.specs, i, is_worker, &mut c) {
            Some(stats) => Outcome::Local(Box::new(V3Entry {
                f: std::mem::replace(&mut p.functions[i], empty_function()),
                vals: std::mem::take(&mut fx.vals[i]),
                exec: std::mem::replace(&mut fx.exec[i], BitSet::new(0)),
                stats,
            })),
            None => Outcome::Global,
        }
    } else {
        Outcome::Global
    };
    if a != real {
        return Err(format!("function {i}: neutral shell and real context disagree"));
    }
    Ok(())
}


// ---------------------------------------------------------------------------------------------
// Shared PrimOp wire codec for `v3_cache` and `backend_cache`.
// Both caches traverse the exact same `PrimOp` / `TypeTest` / `BsKind` / `CmpOp` / `FloatOp` /
// `InlineBif` / `IntBitOp` / `Record*` variants while preserving their own wire tag numbering
// (`v3_to_backend_prim_tag` + const-derived inverse table) and atom/length handling.
// ---------------------------------------------------------------------------------------------

const V3_PRIM_TYPE_TEST: u8 = 0;
const V3_PRIM_IS_FUNCTION_ARITY: u8 = 1;
const V3_PRIM_TEST_ARITY: u8 = 2;
const V3_PRIM_IS_TAGGED_TUPLE: u8 = 3;
const V3_PRIM_IS_NATIVE_RECORD: u8 = 4;
const V3_PRIM_IS_RECORD_ACCESSIBLE: u8 = 5;
const V3_PRIM_CMP: u8 = 6;
const V3_PRIM_HAS_MAP_FIELDS: u8 = 7;
const V3_PRIM_TUPLE_SET_ELEMENT: u8 = 8;
const V3_PRIM_UPDATE_RECORD: u8 = 9;
const V3_PRIM_MAP_GET_ELEMENTS: u8 = 10;
const V3_PRIM_MAP_PUT_ASSOC: u8 = 11;
const V3_PRIM_MAP_PUT_EXACT: u8 = 12;
const V3_PRIM_PUT_RECORD: u8 = 13;
const V3_PRIM_GET_RECORD_ELEMENTS: u8 = 14;
const V3_PRIM_GET_RECORD_FIELD: u8 = 15;
const V3_PRIM_GET_EXCEPTION: u8 = 16;
const V3_PRIM_CATCH_VALUE: u8 = 17;
const V3_PRIM_BUILD_STACKTRACE: u8 = 18;
const V3_PRIM_RAW_RAISE: u8 = 19;
const V3_PRIM_RE_RAISE: u8 = 20;
const V3_PRIM_RAISE: u8 = 21;
const V3_PRIM_FLOAT_FROM_TERM: u8 = 22;
const V3_PRIM_FLOAT_UNBOX: u8 = 23;
const V3_PRIM_FLOAT_BOX: u8 = 24;
const V3_PRIM_FLOAT_ARITH: u8 = 25;
const V3_PRIM_FLOAT_CMP: u8 = 26;
const V3_PRIM_FLOAT_TRUNC: u8 = 27;
const V3_PRIM_BIF: u8 = 28;
const V3_PRIM_CHECK_TIMEOUT: u8 = 29;
const V3_PRIM_RECV_NEXT: u8 = 30;
const V3_PRIM_RECV_TIMEOUT: u8 = 31;
const V3_PRIM_RECV_MARKER_RESERVE: u8 = 32;
const V3_PRIM_RECV_MARKER_BIND: u8 = 33;
const V3_PRIM_RECV_MARKER_USE: u8 = 34;
const V3_PRIM_RECV_MARKER_CLEAR: u8 = 35;
const V3_PRIM_BS_START_MATCH: u8 = 36;
const V3_PRIM_BS_GET_POSITION: u8 = 37;
const V3_PRIM_BS_SET_POSITION: u8 = 38;
const V3_PRIM_BS_GET_TAIL: u8 = 39;
const V3_PRIM_BS_TEST_TAIL: u8 = 40;
const V3_PRIM_BS_TEST_UNIT: u8 = 41;
const V3_PRIM_BS_ENSURE_AT_LEAST: u8 = 42;
const V3_PRIM_BS_ENSURE_EXACTLY: u8 = 43;
const V3_PRIM_BS_MATCH_STRING: u8 = 44;
const V3_PRIM_BS_EQUAL: u8 = 45;
const V3_PRIM_BS_GET: u8 = 46;
const V3_PRIM_BS_SKIP: u8 = 47;
const V3_PRIM_BS_INIT_WRITABLE: u8 = 48;
const V3_PRIM_BS_CREATE_BIN: u8 = 49;
const V3_PRIM_NIF_START: u8 = 50;
const V3_PRIM_FLOAT_ARITH_UNCHECKED: u8 = 51;
const V3_PRIM_INT_BIT_OP: u8 = 52;

const REC_REF_ANY: u8 = 0;
const REC_REF_LOCAL: u8 = 1;
const REC_REF_EXTERNAL: u8 = 2;

const REC_SCOPE_EXTERNAL: u8 = 0;
const REC_SCOPE_MODULE: u8 = 1;

const INT_BIT_BAND: u8 = 0;
const INT_BIT_BOR: u8 = 1;
const INT_BIT_BXOR: u8 = 2;
const INT_BIT_BNOT: u8 = 3;
const INT_BIT_SHL: u8 = 4;
const INT_BIT_SAR: u8 = 5;

pub(crate) const fn v3_to_backend_prim_tag(tag: u8) -> u8 {
    match tag {
        V3_PRIM_FLOAT_CMP => 49,
        V3_PRIM_FLOAT_TRUNC => 50,
        V3_PRIM_BIF => 48,
        V3_PRIM_CHECK_TIMEOUT..=V3_PRIM_NIF_START => tag - 3,
        _ => tag,
    }
}

const BACKEND_TO_V3_PRIM_TAG: [u8; 256] = {
    let mut inv = [0u8; 256];
    let mut seen = [false; 256];
    let mut src = 0usize;
    while src < 256 {
        let dst = v3_to_backend_prim_tag(src as u8) as usize;
        assert!(!seen[dst], "duplicate backend prim tag mapping");
        seen[dst] = true;
        inv[dst] = src as u8;
        src += 1;
    }
    inv
};

pub(crate) const fn backend_to_v3_prim_tag(tag: u8) -> u8 {
    BACKEND_TO_V3_PRIM_TAG[tag as usize]
}

pub(crate) trait PrimWireEnc {
    fn enc_u8(&mut self, v: u8);
    fn enc_u32(&mut self, v: u32);
    fn enc_u64(&mut self, v: u64);
    fn enc_bool(&mut self, v: bool);
    fn enc_len(&mut self, n: usize);
    fn enc_bytes(&mut self, b: &[u8]);
    fn enc_u32s(&mut self, v: &[u32]);
    fn enc_atom(&mut self, a: u32);
    fn enc_atoms_list(&mut self, v: &[u32]);
    fn enc_prim_tag(&mut self, v3_tag: u8) {
        self.enc_u8(v3_tag);
    }
}

pub(crate) trait PrimWireDec {
    fn dec_u8(&mut self) -> Option<u8>;
    fn dec_u32(&mut self) -> Option<u32>;
    fn dec_u64(&mut self) -> Option<u64>;
    fn dec_bool(&mut self) -> Option<bool>;
    fn dec_len(&mut self) -> Option<usize>;
    fn dec_bytes(&mut self) -> Option<Vec<u8>>;
    fn dec_u32s(&mut self) -> Option<Vec<u32>>;
    fn dec_prim_tag(&mut self) -> Option<u8> {
        self.dec_u8()
    }
}

impl PrimWireEnc for Enc {
    fn enc_u8(&mut self, v: u8) { self.u8(v); }
    fn enc_u32(&mut self, v: u32) { self.u32(v); }
    fn enc_u64(&mut self, v: u64) { self.u64(v); }
    fn enc_bool(&mut self, v: bool) { self.bool(v); }
    fn enc_len(&mut self, n: usize) { self.len(n); }
    fn enc_bytes(&mut self, b: &[u8]) { self.bytes(b); }
    fn enc_u32s(&mut self, v: &[u32]) { self.u32s(v); }
    fn enc_atom(&mut self, a: u32) { self.atom(a); }
    fn enc_atoms_list(&mut self, v: &[u32]) { self.atoms_list(v); }
}

impl<'a> PrimWireDec for Dec<'a> {
    fn dec_u8(&mut self) -> Option<u8> { self.u8() }
    fn dec_u32(&mut self) -> Option<u32> { self.u32() }
    fn dec_u64(&mut self) -> Option<u64> { self.u64() }
    fn dec_bool(&mut self) -> Option<bool> { self.bool() }
    fn dec_len(&mut self) -> Option<usize> { self.len() }
    fn dec_bytes(&mut self) -> Option<Vec<u8>> { self.bytes() }
    fn dec_u32s(&mut self) -> Option<Vec<u32>> { self.u32s() }
}

fn enc_cmp<E: PrimWireEnc>(e: &mut E, c: CmpOp) {
    e.enc_u8(beamc_core::ssa::cmp_op_code(c) as u8);
}

fn dec_cmp<D: PrimWireDec>(d: &mut D) -> Option<CmpOp> {
    beamc_core::ssa::cmp_op_from_code(u32::from(d.dec_u8()?))
}

fn enc_float_op<E: PrimWireEnc>(e: &mut E, o: FloatOp) {
    e.enc_u8(beamc_core::ssa::float_op_code(o) as u8);
}

fn dec_float_op<D: PrimWireDec>(d: &mut D) -> Option<FloatOp> {
    beamc_core::ssa::float_op_from_code(u32::from(d.dec_u8()?))
}

fn enc_record_name<E: PrimWireEnc>(e: &mut E, r: RecordName) {
    let RecordName { mod_atom, name_atom } = r;
    e.enc_atom(mod_atom);
    e.enc_atom(name_atom);
}

fn dec_record_name<D: PrimWireDec>(d: &mut D) -> Option<RecordName> {
    Some(RecordName { mod_atom: d.dec_u32()?, name_atom: d.dec_u32()? })
}

fn enc_record_ref<E: PrimWireEnc>(e: &mut E, r: RecordRef) {
    match r {
        RecordRef::Any => e.enc_u8(REC_REF_ANY),
        RecordRef::Local(r) => {
            e.enc_u8(REC_REF_LOCAL);
            enc_record_name(e, r);
        }
        RecordRef::External(r) => {
            e.enc_u8(REC_REF_EXTERNAL);
            enc_record_name(e, r);
        }
    }
}

fn dec_record_ref<D: PrimWireDec>(d: &mut D) -> Option<RecordRef> {
    match d.dec_u8()? {
        REC_REF_ANY => Some(RecordRef::Any),
        REC_REF_LOCAL => Some(RecordRef::Local(dec_record_name(d)?)),
        REC_REF_EXTERNAL => Some(RecordRef::External(dec_record_name(d)?)),
        _ => None,
    }
}

fn enc_record_scope<E: PrimWireEnc>(e: &mut E, s: RecordScope) {
    match s {
        RecordScope::External => e.enc_u8(REC_SCOPE_EXTERNAL),
        RecordScope::Module { mod_atom } => {
            e.enc_u8(REC_SCOPE_MODULE);
            e.enc_atom(mod_atom);
        }
    }
}

fn dec_record_scope<D: PrimWireDec>(d: &mut D) -> Option<RecordScope> {
    match d.dec_u8()? {
        REC_SCOPE_EXTERNAL => Some(RecordScope::External),
        REC_SCOPE_MODULE => Some(RecordScope::Module { mod_atom: d.dec_u32()? }),
        _ => None,
    }
}

fn enc_bs_kind<E: PrimWireEnc>(e: &mut E, k: BsKind) {
    e.enc_u8(beamc_core::ssa::bs_kind_code(k) as u8);
}

fn dec_bs_kind<D: PrimWireDec>(d: &mut D) -> Option<BsKind> {
    beamc_core::ssa::bs_kind_from_code(u32::from(d.dec_u8()?))
}

fn enc_type_test<E: PrimWireEnc>(e: &mut E, t: TypeTest) {
    e.enc_u8(beamc_core::ssa::type_test_code(t) as u8);
}

fn dec_type_test<D: PrimWireDec>(d: &mut D) -> Option<TypeTest> {
    beamc_core::ssa::type_test_from_code(u32::from(d.dec_u8()?))
}

pub(crate) fn encode_prim<E: PrimWireEnc>(e: &mut E, op: &PrimOp) {
    use PrimOp as P;
    match op {
        P::TypeTest(t) => {
            e.enc_prim_tag(V3_PRIM_TYPE_TEST);
            enc_type_test(e, *t);
        }
        P::IsFunctionArity => e.enc_prim_tag(V3_PRIM_IS_FUNCTION_ARITY),
        P::TestArity(a) => {
            e.enc_prim_tag(V3_PRIM_TEST_ARITY);
            e.enc_u32(*a);
        }
        P::IsTaggedTuple { arity, tag_atom } => {
            e.enc_prim_tag(V3_PRIM_IS_TAGGED_TUPLE);
            e.enc_u32(*arity);
            e.enc_atom(*tag_atom);
        }
        P::IsNativeRecord(r) => {
            e.enc_prim_tag(V3_PRIM_IS_NATIVE_RECORD);
            enc_record_name(e, *r);
        }
        P::IsRecordAccessible(s) => {
            e.enc_prim_tag(V3_PRIM_IS_RECORD_ACCESSIBLE);
            enc_record_scope(e, *s);
        }
        P::Cmp(c) => {
            e.enc_prim_tag(V3_PRIM_CMP);
            enc_cmp(e, *c);
        }
        P::HasMapFields => e.enc_prim_tag(V3_PRIM_HAS_MAP_FIELDS),
        P::TupleSetElement { idx } => {
            e.enc_prim_tag(V3_PRIM_TUPLE_SET_ELEMENT);
            e.enc_u32(*idx);
        }
        P::UpdateRecord { size, idxs, inplace } => {
            e.enc_prim_tag(V3_PRIM_UPDATE_RECORD);
            e.enc_u32(*size);
            e.enc_u32s(idxs);
            e.enc_bool(*inplace);
        }
        P::MapGetElements => e.enc_prim_tag(V3_PRIM_MAP_GET_ELEMENTS),
        P::MapPutAssoc => e.enc_prim_tag(V3_PRIM_MAP_PUT_ASSOC),
        P::MapPutExact => e.enc_prim_tag(V3_PRIM_MAP_PUT_EXACT),
        P::PutRecord { record, create, keys } => {
            e.enc_prim_tag(V3_PRIM_PUT_RECORD);
            enc_record_ref(e, *record);
            e.enc_bool(*create);
            e.enc_atoms_list(keys);
        }
        P::GetRecordElements { keys } => {
            e.enc_prim_tag(V3_PRIM_GET_RECORD_ELEMENTS);
            e.enc_atoms_list(keys);
        }
        P::GetRecordField { record, field } => {
            e.enc_prim_tag(V3_PRIM_GET_RECORD_FIELD);
            enc_record_ref(e, *record);
            e.enc_atom(*field);
        }
        P::GetException => e.enc_prim_tag(V3_PRIM_GET_EXCEPTION),
        P::CatchValue => e.enc_prim_tag(V3_PRIM_CATCH_VALUE),
        P::BuildStacktrace => e.enc_prim_tag(V3_PRIM_BUILD_STACKTRACE),
        P::RawRaise => e.enc_prim_tag(V3_PRIM_RAW_RAISE),
        P::ReRaise => e.enc_prim_tag(V3_PRIM_RE_RAISE),
        P::Raise { class } => {
            e.enc_prim_tag(V3_PRIM_RAISE);
            e.enc_u64(*class);
        }
        P::FloatFromTerm => e.enc_prim_tag(V3_PRIM_FLOAT_FROM_TERM),
        P::FloatUnbox => e.enc_prim_tag(V3_PRIM_FLOAT_UNBOX),
        P::FloatBox => e.enc_prim_tag(V3_PRIM_FLOAT_BOX),
        P::FloatArith(o) => {
            e.enc_prim_tag(V3_PRIM_FLOAT_ARITH);
            enc_float_op(e, *o);
        }
        P::FloatArithUnchecked(o) => {
            e.enc_prim_tag(V3_PRIM_FLOAT_ARITH_UNCHECKED);
            enc_float_op(e, *o);
        }
        P::FloatCmp(c) => {
            e.enc_prim_tag(V3_PRIM_FLOAT_CMP);
            enc_cmp(e, *c);
        }
        P::FloatTrunc { mod_atom, fun_atom } => {
            e.enc_prim_tag(V3_PRIM_FLOAT_TRUNC);
            e.enc_atom(*mod_atom);
            e.enc_atom(*fun_atom);
        }
        P::Bif { bif, mod_atom, fun_atom } => {
            e.enc_prim_tag(V3_PRIM_BIF);
            e.enc_u8(beamc_core::ssa::inline_bif_code(*bif) as u8);
            e.enc_atom(*mod_atom);
            e.enc_atom(*fun_atom);
        }
        P::CheckTimeout => e.enc_prim_tag(V3_PRIM_CHECK_TIMEOUT),
        P::RecvNext => e.enc_prim_tag(V3_PRIM_RECV_NEXT),
        P::RecvTimeout => e.enc_prim_tag(V3_PRIM_RECV_TIMEOUT),
        P::RecvMarkerReserve => e.enc_prim_tag(V3_PRIM_RECV_MARKER_RESERVE),
        P::RecvMarkerBind => e.enc_prim_tag(V3_PRIM_RECV_MARKER_BIND),
        P::RecvMarkerUse => e.enc_prim_tag(V3_PRIM_RECV_MARKER_USE),
        P::RecvMarkerClear => e.enc_prim_tag(V3_PRIM_RECV_MARKER_CLEAR),
        P::BsStartMatch => e.enc_prim_tag(V3_PRIM_BS_START_MATCH),
        P::BsGetPosition => e.enc_prim_tag(V3_PRIM_BS_GET_POSITION),
        P::BsSetPosition => e.enc_prim_tag(V3_PRIM_BS_SET_POSITION),
        P::BsGetTail => e.enc_prim_tag(V3_PRIM_BS_GET_TAIL),
        P::BsTestTail { bits } => {
            e.enc_prim_tag(V3_PRIM_BS_TEST_TAIL);
            e.enc_u64(*bits);
        }
        P::BsTestUnit { unit } => {
            e.enc_prim_tag(V3_PRIM_BS_TEST_UNIT);
            e.enc_u32(*unit);
        }
        P::BsEnsureAtLeast { bits, unit } => {
            e.enc_prim_tag(V3_PRIM_BS_ENSURE_AT_LEAST);
            e.enc_u64(*bits);
            e.enc_u32(*unit);
        }
        P::BsEnsureExactly { bits } => {
            e.enc_prim_tag(V3_PRIM_BS_ENSURE_EXACTLY);
            e.enc_u64(*bits);
        }
        P::BsMatchString { bits, bytes } => {
            e.enc_prim_tag(V3_PRIM_BS_MATCH_STRING);
            e.enc_u64(*bits);
            e.enc_bytes(bytes);
        }
        P::BsEqual { bits, value } => {
            e.enc_prim_tag(V3_PRIM_BS_EQUAL);
            e.enc_u32(*bits);
            e.enc_u64(*value);
        }
        P::BsGet { kind, unit, flags } => {
            e.enc_prim_tag(V3_PRIM_BS_GET);
            enc_bs_kind(e, *kind);
            e.enc_u32(*unit);
            e.enc_u32(*flags);
        }
        P::BsSkip { kind, unit, flags } => {
            e.enc_prim_tag(V3_PRIM_BS_SKIP);
            enc_bs_kind(e, *kind);
            e.enc_u32(*unit);
            e.enc_u32(*flags);
        }
        P::BsInitWritable => e.enc_prim_tag(V3_PRIM_BS_INIT_WRITABLE),
        P::BsCreateBin { unit, segments } => {
            e.enc_prim_tag(V3_PRIM_BS_CREATE_BIN);
            e.enc_u32(*unit);
            e.enc_len(segments.len());
            for s in segments {
                let BsSegment { kind, unit, flags, bytes } = s;
                enc_bs_kind(e, *kind);
                e.enc_u32(*unit);
                e.enc_u32(*flags);
                e.enc_bytes(bytes);
            }
        }
        P::NifStart => e.enc_prim_tag(V3_PRIM_NIF_START),
        P::IntBitOp(bop) => {
            e.enc_prim_tag(V3_PRIM_INT_BIT_OP);
            match bop {
                beamc_core::ssa::IntBitOp::Band => e.enc_u8(INT_BIT_BAND),
                beamc_core::ssa::IntBitOp::Bor => e.enc_u8(INT_BIT_BOR),
                beamc_core::ssa::IntBitOp::Bxor => e.enc_u8(INT_BIT_BXOR),
                beamc_core::ssa::IntBitOp::Bnot => e.enc_u8(INT_BIT_BNOT),
                beamc_core::ssa::IntBitOp::Shl(k) => {
                    e.enc_u8(INT_BIT_SHL);
                    e.enc_u8(*k);
                }
                beamc_core::ssa::IntBitOp::Sar(k) => {
                    e.enc_u8(INT_BIT_SAR);
                    e.enc_u8(*k);
                }
            }
        }
    }
}

pub(crate) fn decode_prim<D: PrimWireDec>(d: &mut D) -> Option<PrimOp> {
    use PrimOp as P;
    Some(match d.dec_prim_tag()? {
        V3_PRIM_TYPE_TEST => P::TypeTest(dec_type_test(d)?),
        V3_PRIM_IS_FUNCTION_ARITY => P::IsFunctionArity,
        V3_PRIM_TEST_ARITY => P::TestArity(d.dec_u32()?),
        V3_PRIM_IS_TAGGED_TUPLE => P::IsTaggedTuple { arity: d.dec_u32()?, tag_atom: d.dec_u32()? },
        V3_PRIM_IS_NATIVE_RECORD => P::IsNativeRecord(dec_record_name(d)?),
        V3_PRIM_IS_RECORD_ACCESSIBLE => P::IsRecordAccessible(dec_record_scope(d)?),
        V3_PRIM_CMP => P::Cmp(dec_cmp(d)?),
        V3_PRIM_HAS_MAP_FIELDS => P::HasMapFields,
        V3_PRIM_TUPLE_SET_ELEMENT => P::TupleSetElement { idx: d.dec_u32()? },
        V3_PRIM_UPDATE_RECORD => P::UpdateRecord {
            size: d.dec_u32()?,
            idxs: d.dec_u32s()?,
            inplace: d.dec_bool()?,
        },
        V3_PRIM_MAP_GET_ELEMENTS => P::MapGetElements,
        V3_PRIM_MAP_PUT_ASSOC => P::MapPutAssoc,
        V3_PRIM_MAP_PUT_EXACT => P::MapPutExact,
        V3_PRIM_PUT_RECORD => P::PutRecord {
            record: dec_record_ref(d)?,
            create: d.dec_bool()?,
            keys: d.dec_u32s()?,
        },
        V3_PRIM_GET_RECORD_ELEMENTS => P::GetRecordElements { keys: d.dec_u32s()? },
        V3_PRIM_GET_RECORD_FIELD => P::GetRecordField { record: dec_record_ref(d)?, field: d.dec_u32()? },
        V3_PRIM_GET_EXCEPTION => P::GetException,
        V3_PRIM_CATCH_VALUE => P::CatchValue,
        V3_PRIM_BUILD_STACKTRACE => P::BuildStacktrace,
        V3_PRIM_RAW_RAISE => P::RawRaise,
        V3_PRIM_RE_RAISE => P::ReRaise,
        V3_PRIM_RAISE => P::Raise { class: d.dec_u64()? },
        V3_PRIM_FLOAT_FROM_TERM => P::FloatFromTerm,
        V3_PRIM_FLOAT_UNBOX => P::FloatUnbox,
        V3_PRIM_FLOAT_BOX => P::FloatBox,
        V3_PRIM_FLOAT_ARITH => P::FloatArith(dec_float_op(d)?),
        V3_PRIM_FLOAT_ARITH_UNCHECKED => P::FloatArithUnchecked(dec_float_op(d)?),
        V3_PRIM_FLOAT_CMP => P::FloatCmp(dec_cmp(d)?),
        V3_PRIM_FLOAT_TRUNC => P::FloatTrunc { mod_atom: d.dec_u32()?, fun_atom: d.dec_u32()? },
        V3_PRIM_BIF => {
            let bif = beamc_core::ssa::inline_bif_from_code(u32::from(d.dec_u8()?))?;
            P::Bif { bif, mod_atom: d.dec_u32()?, fun_atom: d.dec_u32()? }
        }
        V3_PRIM_CHECK_TIMEOUT => P::CheckTimeout,
        V3_PRIM_RECV_NEXT => P::RecvNext,
        V3_PRIM_RECV_TIMEOUT => P::RecvTimeout,
        V3_PRIM_RECV_MARKER_RESERVE => P::RecvMarkerReserve,
        V3_PRIM_RECV_MARKER_BIND => P::RecvMarkerBind,
        V3_PRIM_RECV_MARKER_USE => P::RecvMarkerUse,
        V3_PRIM_RECV_MARKER_CLEAR => P::RecvMarkerClear,
        V3_PRIM_BS_START_MATCH => P::BsStartMatch,
        V3_PRIM_BS_GET_POSITION => P::BsGetPosition,
        V3_PRIM_BS_SET_POSITION => P::BsSetPosition,
        V3_PRIM_BS_GET_TAIL => P::BsGetTail,
        V3_PRIM_BS_TEST_TAIL => P::BsTestTail { bits: d.dec_u64()? },
        V3_PRIM_BS_TEST_UNIT => P::BsTestUnit { unit: d.dec_u32()? },
        V3_PRIM_BS_ENSURE_AT_LEAST => P::BsEnsureAtLeast { bits: d.dec_u64()?, unit: d.dec_u32()? },
        V3_PRIM_BS_ENSURE_EXACTLY => P::BsEnsureExactly { bits: d.dec_u64()? },
        V3_PRIM_BS_MATCH_STRING => P::BsMatchString { bits: d.dec_u64()?, bytes: d.dec_bytes()? },
        V3_PRIM_BS_EQUAL => P::BsEqual { bits: d.dec_u32()?, value: d.dec_u64()? },
        V3_PRIM_BS_GET => P::BsGet { kind: dec_bs_kind(d)?, unit: d.dec_u32()?, flags: d.dec_u32()? },
        V3_PRIM_BS_SKIP => P::BsSkip { kind: dec_bs_kind(d)?, unit: d.dec_u32()?, flags: d.dec_u32()? },
        V3_PRIM_BS_INIT_WRITABLE => P::BsInitWritable,
        V3_PRIM_BS_CREATE_BIN => {
            let unit = d.dec_u32()?;
            let n = d.dec_len()?;
            let mut segments = Vec::with_capacity(n);
            for _ in 0..n {
                segments.push(BsSegment {
                    kind: dec_bs_kind(d)?,
                    unit: d.dec_u32()?,
                    flags: d.dec_u32()?,
                    bytes: d.dec_bytes()?,
                });
            }
            P::BsCreateBin { unit, segments }
        }
        V3_PRIM_NIF_START => P::NifStart,
        V3_PRIM_INT_BIT_OP => P::IntBitOp(match d.dec_u8()? {
            INT_BIT_BAND => beamc_core::ssa::IntBitOp::Band,
            INT_BIT_BOR => beamc_core::ssa::IntBitOp::Bor,
            INT_BIT_BXOR => beamc_core::ssa::IntBitOp::Bxor,
            INT_BIT_BNOT => beamc_core::ssa::IntBitOp::Bnot,
            INT_BIT_SHL => beamc_core::ssa::IntBitOp::Shl(d.dec_u8()?),
            INT_BIT_SAR => beamc_core::ssa::IntBitOp::Sar(d.dec_u8()?),
            _ => return None,
        }),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> SsaFunction {
        SsaFunction {
            id: FuncId(3),
            mod_atom: 30,
            fun_atom: 31,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::I64, ValType::Term, ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![
                        SsaInstr::RedsCheck { cost: 1 },
                        SsaInstr::UnboxI64 { dst: ValId(1), src: ValId(0), fail: BlockId(1) },
                        SsaInstr::ConstLiteral { dst: ValId(2), lit: 4 },
                        SsaInstr::Prim {
                            dsts: vec![ValId(3)],
                            op: PrimOp::BsCreateBin {
                                unit: 8,
                                segments: vec![BsSegment {
                                    kind: BsKind::Utf8,
                                    unit: 1,
                                    flags: 2,
                                    bytes: vec![1, 2, 3],
                                }],
                            },
                            args: vec![ValId(2)],
                            fail: Some(BlockId(1)),
                        },
                    ],
                    term: SsaTerm::TailCallDirect { callee: FuncId(7), args: vec![ValId(3)] },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Switch {
                        val: ValId(0),
                        kind: SwitchKind::Exact,
                        cases: vec![SwitchCase {
                            key: SwitchKey::Atom(9),
                            target: BlockId(0),
                            args: vec![ValId(0)],
                        }],
                        default: BlockId(1),
                        default_args: vec![],
                    },
                },
            ],
        }
    }

    fn sample_entry() -> V3Entry {
        let mut exec = BitSet::new(2);
        exec.insert(1);
        V3Entry {
            f: sample(),
            vals: vec![ValFact::Any, ValFact::SmallInt { lo: -3, hi: 9 }, ValFact::Atom { id: 2 }],
            exec,
            stats: OptStats { gvn_removed: 3, boxes_sunk: 1, ..OptStats::default() },
        }
    }

    #[test]
    fn function_and_entry_codecs_round_trip() {
        let f = sample();
        let b = encode_function(&f);
        assert_eq!(decode_function(&b).as_ref(), Some(&f));
        let key = CacheKey([5; 32]);
        let entry = sample_entry();
        let local = Outcome::Local(Box::new(entry));
        let e = encode_outcome(&key, &local).unwrap();
        assert_eq!(decode_outcome(&e, &key, 3), Ok(local.clone()));
        assert_eq!(decode_outcome(&e, &key, 4), Err(EntryError::Malformed), "foreign slot");
        assert_eq!(decode_outcome(&e, &CacheKey([6; 32]), 3), Err(EntryError::Digest), "other key");
        for cut in 0..e.len() {
            assert!(decode_outcome(&e[..cut], &key, 3).is_err(), "truncated at {cut}");
        }
        for at in 0..e.len() {
            let mut bad = e.clone();
            bad[at] ^= 0x10;
            assert_eq!(decode_outcome(&bad, &key, 3), Err(EntryError::Digest), "flipped byte {at}");
        }
        let g = encode_outcome(&key, &Outcome::Global).unwrap();
        assert_eq!(decode_outcome(&g, &key, 3), Ok(Outcome::Global));
        assert_eq!(decode_outcome(&g, &CacheKey([6; 32]), 3), Err(EntryError::Digest));
    }

    fn plan() -> Spec {
        Spec {
            wrapper: 7,
            worker: 9,
            params: vec![ValType::I64],
            rets: vec![ValType::Term],
            orig_params: vec![ValType::Term],
            orig_rets: vec![ValType::Term],
            generic: Some(10),
        }
    }

    fn worker_view() -> WorkerView<'static> {
        WorkerView {
            ret_types: Some(Cow::Owned(vec![ValType::Term])),
            rets: Some(Cow::Owned(vec![ValFact::Any])),
            accepted: true,
        }
    }

    fn sample_ctx() -> KeyedContext<'static> {
        let e = sample_entry();
        KeyedContext {
            compiler: [1; 32],
            own: Own { index: 3, f: Cow::Owned(e.f), vals: Cow::Owned(e.vals), exec: Cow::Owned(e.exec) },
            own_rets: Some(Cow::Owned(vec![ValFact::Nil])),
            own_accepted: true,
            own_roles: vec![Role { role: 2, plan: Cow::Owned(plan()), worker: None }],
            callees: vec![Callee {
                id: 7,
                in_range: true,
                rets: Some(Cow::Owned(vec![ValFact::Boolean])),
                accepted: false,
                roles: vec![Role { role: 0, plan: Cow::Owned(plan()), worker: Some(worker_view()) }],
            }],
            literals: vec![(4, Some(Cow::Owned(LitNode::Tuple(vec![5])))), (5, None)],
            atoms: vec![(9, Some(Cow::Owned("ok".to_string()))), (30, None)],
        }
    }

    #[test]
    fn keyed_context_round_trips() {
        let ctx = sample_ctx();
        let b = ctx.to_bytes();
        assert_eq!(KeyedContext::decode(&b), Some(ctx.clone()));
        for cut in 0..b.len() {
            assert!(KeyedContext::decode(&b[..cut]).is_none(), "truncated at {cut}");
        }
        let mut longer = b.clone();
        longer.push(0);
        assert!(KeyedContext::decode(&longer).is_none(), "trailing byte");
    }

    fn role_mutations(r: &Role<'static>) -> Vec<Role<'static>> {
        let Role { role, plan, worker } = r.clone();
        let Spec { wrapper, worker: w, params, rets, orig_params, orig_rets, generic } = plan.clone().into_owned();
        let base = Spec { wrapper, worker: w, params, rets, orig_params, orig_rets, generic };
        let with_plan = |f: &dyn Fn(&mut Spec)| {
            let mut s = base.clone();
            f(&mut s);
            Role { role, plan: Cow::Owned(s), worker: worker.clone() }
        };
        let mut out = vec![
            Role { role: role ^ 1, plan: plan.clone(), worker: worker.clone() },
            with_plan(&|s| s.wrapper += 1),
            with_plan(&|s| s.worker += 1),
            with_plan(&|s| s.params.push(ValType::F64)),
            with_plan(&|s| s.rets.push(ValType::F64)),
            with_plan(&|s| s.orig_params.push(ValType::F64)),
            with_plan(&|s| s.orig_rets.push(ValType::F64)),
            with_plan(&|s| s.generic = s.generic.map_or(Some(0), |_| None)),
        ];
        match &worker {
            None => out.push(Role { role, plan: plan.clone(), worker: Some(worker_view()) }),
            Some(wv) => {
                let WorkerView { ret_types, rets, accepted } = wv.clone();
                out.push(Role { role, plan: plan.clone(), worker: None });
                let mk = |wv: WorkerView<'static>| Role { role, plan: plan.clone(), worker: Some(wv) };
                out.push(mk(WorkerView { ret_types: None, rets: rets.clone(), accepted }));
                out.push(mk(WorkerView { ret_types: ret_types.clone(), rets: None, accepted }));
                out.push(mk(WorkerView { ret_types, rets, accepted: !accepted }));
            }
        }
        out
    }

    /// Every field of the context is in the key: each single-field change gives another key.
    /// (The destructurings have no `..`: a new field does not compile until it is mutated here.)
    #[test]
    fn keyed_context_every_field_changes_key() {
        let base = sample_ctx();
        let k0 = base.key().unwrap();
        let KeyedContext { compiler, own, own_rets, own_accepted, own_roles, callees, literals, atoms } =
            base.clone();
        let Own { index, f, vals, exec } = own.clone();
        let mut variants: Vec<(&str, KeyedContext<'static>)> = Vec::new();
        let mut v = |name, edit: &dyn Fn(&mut KeyedContext<'static>)| {
            let mut c = base.clone();
            edit(&mut c);
            variants.push((name, c));
        };
        v("compiler", &|c| c.compiler[31] ^= 1);
        let _ = compiler;
        v("own.index", &|c| c.own.index = index + 1);
        v("own.f", &|c| c.own.f.to_mut().arity += 1);
        v("own.f body", &|c| c.own.f.to_mut().blocks[1].instrs.push(SsaInstr::RedsCheck { cost: 1 }));
        v("own.vals", &|c| c.own.vals.to_mut().push(ValFact::Float));
        v("own.exec", &|c| {
            c.own.exec.to_mut().insert(0);
        });
        let _ = (f, vals, exec);
        v("own_rets None", &|c| c.own_rets = None);
        v("own_rets", &|c| c.own_rets = Some(Cow::Owned(vec![ValFact::Float])));
        let _ = own_rets;
        v("own_accepted", &|c| c.own_accepted = !own_accepted);
        v("own_roles empty", &|c| c.own_roles.clear());
        for (k, r) in role_mutations(&own_roles[0]).into_iter().enumerate() {
            let name: &'static str = Box::leak(format!("own_roles[0] #{k}").into_boxed_str());
            v(name, &move |c| c.own_roles[0] = r.clone());
        }
        let Callee { id, in_range, rets, accepted, roles } = callees[0].clone();
        v("callees empty", &|c| c.callees.clear());
        v("callee.id", &|c| c.callees[0].id = id + 1);
        v("callee.in_range", &|c| c.callees[0].in_range = !in_range);
        v("callee.rets None", &|c| c.callees[0].rets = None);
        v("callee.rets", &|c| c.callees[0].rets = Some(Cow::Owned(vec![ValFact::Nil, ValFact::Nil])));
        let _ = rets;
        v("callee.accepted", &|c| c.callees[0].accepted = !accepted);
        for (k, r) in role_mutations(&roles[0]).into_iter().enumerate() {
            let name: &'static str = Box::leak(format!("callee.roles[0] #{k}").into_boxed_str());
            v(name, &move |c| c.callees[0].roles[0] = r.clone());
        }
        v("literal id", &|c| c.literals[0].0 += 10);
        v("literal node", &|c| c.literals[0].1 = Some(Cow::Owned(LitNode::Small(1))));
        v("literal None", &|c| c.literals[0].1 = None);
        v("literal present", &|c| c.literals[1].1 = Some(Cow::Owned(LitNode::Nil)));
        let _ = literals;
        v("atom id", &|c| c.atoms[0].0 += 1);
        v("atom name", &|c| c.atoms[0].1 = Some(Cow::Owned("error".to_string())));
        v("atom None", &|c| c.atoms[0].1 = None);
        v("atom present", &|c| c.atoms[1].1 = Some(Cow::Owned(String::new())));
        let _ = atoms;
        assert!(variants.len() > 40, "{} variants", variants.len());
        for (name, c) in &variants {
            assert_ne!(c, &base, "{name}: not a change");
            assert_ne!(c.key().unwrap(), k0, "{name}: key unchanged");
            assert_eq!(KeyedContext::decode(&c.to_bytes()).as_ref(), Some(c), "{name}: round trip");
        }
    }

    /// `run_local` on a self-contained function in a neutral shell: the result is the same in
    /// a padded shell, and the shell is neutral again afterwards.
    #[test]
    fn run_local_is_deterministic_in_its_context() {
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 30,
            fun_atom: 31,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstSmall { dst: ValId(1), val: 2 },
                ],
                term: SsaTerm::Return(vec![ValId(0)]),
            }],
        };
        let mut atoms: Vec<String> = (0..40).map(|a| format!("a{a}")).collect();
        atoms[30] = "m".into();
        atoms[31] = "f".into();
        let p = SsaProgram { atom_table: atoms, functions: vec![f.clone()], ..SsaProgram::default() };
        let mut exec = BitSet::new(1);
        exec.insert(0);
        let fx = Facts {
            vals: vec![vec![ValFact::Any, ValFact::Any]],
            rets: vec![vec![ValFact::Any]],
            exec: vec![exec],
            accepted: BitSet::new(1),
        };
        let roles = SpecRoles::new(1, &[]);
        let view = ProgramView { p: &p, fx: &fx, specs: &[], roles: &roles, compiler: [0; 32] };
        let ctx = keyed_context(&view, 0);
        let mut c = LocalCounts::default();
        let mut sh = NeutralShell::new(40, 0);
        let a = run_local(&mut sh, &ctx, &mut c);
        assert!(sh.is_neutral());
        let mut sh2 = NeutralShell::new(50, 5);
        let b = run_local(&mut sh2, &ctx, &mut c);
        assert_eq!(a, b);
        let Outcome::Local(e) = a else { panic!("function-local") };
        assert_eq!(e.f.id, FuncId(0));
    }

    #[test]
    fn encoder_collects_referenced_ids() {
        let mut e = Enc::default();
        e.function(&sample());
        assert_eq!(e.funcs, vec![7]);
        assert_eq!(e.lits, vec![4]);
        assert_eq!(e.atoms, vec![30, 31, 9]);
    }

    #[test]
    fn prim_wire_roundtrip_all_variants_and_tag_bijection() {
        use beamc_core::ssa::InlineBif;
        for t in 0..=255u8 {
            assert_eq!(backend_to_v3_prim_tag(v3_to_backend_prim_tag(t)), t);
            assert_eq!(v3_to_backend_prim_tag(backend_to_v3_prim_tag(t)), t);
        }
        let samples = vec![
            PrimOp::TypeTest(TypeTest::AnyNativeRecord),
            PrimOp::IsFunctionArity,
            PrimOp::TestArity(3),
            PrimOp::IsTaggedTuple { arity: 2, tag_atom: 7 },
            PrimOp::IsNativeRecord(RecordName { mod_atom: 8, name_atom: 9 }),
            PrimOp::IsRecordAccessible(RecordScope::Module { mod_atom: 10 }),
            PrimOp::Cmp(CmpOp::Ge),
            PrimOp::HasMapFields,
            PrimOp::TupleSetElement { idx: 1 },
            PrimOp::UpdateRecord { size: 3, idxs: vec![0, 2], inplace: true },
            PrimOp::MapGetElements,
            PrimOp::MapPutAssoc,
            PrimOp::MapPutExact,
            PrimOp::PutRecord {
                record: RecordRef::Local(RecordName { mod_atom: 11, name_atom: 12 }),
                create: true,
                keys: vec![13, 14],
            },
            PrimOp::GetRecordElements { keys: vec![15] },
            PrimOp::GetRecordField {
                record: RecordRef::External(RecordName { mod_atom: 16, name_atom: 17 }),
                field: 18,
            },
            PrimOp::GetException,
            PrimOp::CatchValue,
            PrimOp::BuildStacktrace,
            PrimOp::RawRaise,
            PrimOp::ReRaise,
            PrimOp::Raise { class: 2 },
            PrimOp::FloatFromTerm,
            PrimOp::FloatUnbox,
            PrimOp::FloatBox,
            PrimOp::FloatArith(FloatOp::Sqrt),
            PrimOp::FloatArithUnchecked(FloatOp::Mul),
            PrimOp::FloatCmp(CmpOp::Lt),
            PrimOp::FloatTrunc { mod_atom: 19, fun_atom: 20 },
            PrimOp::Bif { bif: InlineBif::Bnot, mod_atom: 21, fun_atom: 22 },
            PrimOp::CheckTimeout,
            PrimOp::RecvNext,
            PrimOp::RecvTimeout,
            PrimOp::RecvMarkerReserve,
            PrimOp::RecvMarkerBind,
            PrimOp::RecvMarkerUse,
            PrimOp::RecvMarkerClear,
            PrimOp::BsStartMatch,
            PrimOp::BsGetPosition,
            PrimOp::BsSetPosition,
            PrimOp::BsGetTail,
            PrimOp::BsTestTail { bits: 16 },
            PrimOp::BsTestUnit { unit: 8 },
            PrimOp::BsEnsureAtLeast { bits: 8, unit: 8 },
            PrimOp::BsEnsureExactly { bits: 24 },
            PrimOp::BsMatchString { bits: 16, bytes: vec![0xaa, 0xbb] },
            PrimOp::BsEqual { bits: 8, value: 0x5a },
            PrimOp::BsGet { kind: BsKind::PrivateAppend, unit: 1, flags: 3 },
            PrimOp::BsSkip { kind: BsKind::Utf32, unit: 1, flags: 0 },
            PrimOp::BsInitWritable,
            PrimOp::BsCreateBin {
                unit: 8,
                segments: vec![BsSegment {
                    kind: BsKind::String,
                    unit: 1,
                    flags: 0,
                    bytes: vec![1, 2, 3],
                }],
            },
            PrimOp::NifStart,
            PrimOp::IntBitOp(beamc_core::ssa::IntBitOp::Shl(5)),
        ];
        assert_eq!(samples.len(), 53);
        let mut e = Enc::default();
        for op in &samples {
            encode_prim(&mut e, op);
        }
        assert_eq!(e.atoms, vec![7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]);
        let mut d = Dec { b: &e.out, at: 0 };
        for op in &samples {
            assert_eq!(decode_prim(&mut d).as_ref(), Some(op));
        }
        assert_eq!(d.at, e.out.len());
    }
}
