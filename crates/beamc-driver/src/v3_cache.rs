//! Track 11B: per-function CAS of the V3 scalar rounds + final cleanup.
//!
//! After `opt_sroa_dualabi`, V3 runs three scalar rounds (`scalar_pre` / `scalar_spec` /
//! `scalar_post` per function, `opt_end_round` between rounds) and `finish_one` on every
//! function. For almost every function `i` (see *What is cached*) that whole sequence is a pure,
//! deterministic function of data the key below covers, so a warm rebuild that changed one
//! module replays the post-`finish_one` function (and its final value facts / executable
//! set) of every other function from the `v3` pack instead of recomputing it.
//!
//! # What is cached
//! Every function present at the start of the rounds, except (checked when an entry is
//! *stored*) one whose loops round 1's `scalar_spec` versioned into appended clones, or a
//! Dual ABI worker round 0's `spec_return` gave an unboxed-return clone. For every other
//! function the rounds are function-local:
//! * the scalar steps read and write `p.functions[i]`, `fx.vals[i]`, `fx.exec[i]` and read
//!   the keyed context below (`OptRun`'s function-locality contract);
//! * `spec::spec_loops` without a clone reads `p.functions[i]`, `fx.vals[i]`, `fx.rets[i]`
//!   and `no_spec[i]` (set at that point only for Dual ABI generic clones: a keyed role);
//! * `opt_end_round`'s `redirect_all` rewrites `i`'s calls to Dual ABI wrappers from the
//!   wrapper's plan, the worker's return types and `fx` of `i` (all keyed), skipping a
//!   wrapper's calls to itself (its role is keyed); `spec_return` only touches workers, and
//!   the driver keeps it off cached workers (`opt_end_round_skipping`), which the reference
//!   run declined as well (otherwise the entry would not exist).
//!
//! A cached function keeps its *input* body during the rounds (the steps skip it) and gets
//! its cached final body, facts and executable set after them.
//!
//! # Key (`v3_key`)
//! `(V3_CAS_SCHEMA, build_id, canonical bytes of f, fx.vals[i], fx.exec[i], fx.rets[i],
//! fx.accepted(i), i's Dual ABI roles and plans)`, plus, for every function `c` the body
//! names, `(c, c < n, fx.rets[c], fx.accepted(c), c's Dual ABI roles and plans, and for a
//! wrapper its worker's return types, facts and accepted bit)`, the deep contents of every literal node the body (transitively) names,
//! and the name of every atom id the body, its facts and those literals name. The scalar
//! steps read nothing else of the program (`OptRun`'s function-locality contract: they read
//! `p.functions[i]`, `fx.vals[i]`, `fx.exec[i]`, `p.literals`, `p.atom_table` by the ids an
//! instruction carries, and `fx.rets` by callee). `scalar_steps_read_only_keyed_context`
//! (corpus tests) checks this on real programs by running every eligible function's steps
//! in a shell whose *unkeyed* context is poisoned.
//!
//! # Trust
//! The cache is an untrusted driver speedup: `V3.check_final` (`wf_check_par`,
//! `verify_function`, `soft_rt_ok_one`) still re-checks every function of the output, cached
//! or not, before the backend sees it. Entries are decoded defensively (a malformed entry is
//! a miss).

use beamc_core::opt::dualabi::Spec;
use beamc_core::opt::facts::Facts;
use beamc_core::opt::util::BitSet;
use beamc_core::ssa::{
    BlockId, BsKind, BsSegment, CallConv, CmpOp, FloatOp, FuncId, InlineBif, LitNode, PrimOp,
    RecordRef, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, SwitchCase, SwitchKey,
    SwitchKind, TypeTest, ValId, ValType,
};
use beamc_core::witness::ValFact;

use crate::cas::{CacheKey, Sha256};

/// Bump when the key derivation, the entry codec or the eligibility rules change.
pub const V3_CAS_SCHEMA: &str = "beamc-v3-cas-v1";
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
        self.u32(n as u32);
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
        self.u32(f.id.0);
        self.atom(f.mod_atom);
        self.atom(f.fun_atom);
        self.u16(f.arity);
        self.u8(match f.conv {
            CallConv::Boxed => 0,
            CallConv::UnboxedWorker => 1,
        });
        self.tys(&f.param_types);
        self.tys(&f.ret_types);
        self.tys(&f.val_types);
        self.len(f.blocks.len());
        for b in &f.blocks {
            self.block(b.id);
            self.vals(&b.params);
            self.len(b.instrs.len());
            for ins in &b.instrs {
                self.instr(ins);
            }
            self.term(&b.term);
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
                    match c.key {
                        SwitchKey::Small(v) => {
                            self.u8(0);
                            self.i64(v);
                        }
                        SwitchKey::Atom(a) => {
                            self.u8(1);
                            self.atom(a);
                        }
                    }
                    self.block(c.target);
                    self.vals(&c.args);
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

    fn cmp(&mut self, c: CmpOp) {
        self.u8(match c {
            CmpOp::EqExact => 0,
            CmpOp::NeExact => 1,
            CmpOp::Eq => 2,
            CmpOp::Ne => 3,
            CmpOp::Lt => 4,
            CmpOp::Ge => 5,
        });
    }

    fn float_op(&mut self, o: FloatOp) {
        self.u8(match o {
            FloatOp::Add => 0,
            FloatOp::Sub => 1,
            FloatOp::Mul => 2,
            FloatOp::Div => 3,
            FloatOp::Neg => 4,
            FloatOp::Sqrt => 5,
        });
    }

    fn record(&mut self, r: RecordRef) {
        self.atom(r.mod_atom);
        self.atom(r.name_atom);
    }

    fn opt_record(&mut self, r: Option<RecordRef>) {
        match r {
            None => self.u8(0),
            Some(r) => {
                self.u8(1);
                self.record(r);
            }
        }
    }

    fn bs_kind(&mut self, k: BsKind) {
        self.u8(match k {
            BsKind::Integer => 0,
            BsKind::Float => 1,
            BsKind::Binary => 2,
            BsKind::Utf8 => 3,
            BsKind::Utf16 => 4,
            BsKind::Utf32 => 5,
            BsKind::String => 6,
            BsKind::Append => 7,
            BsKind::PrivateAppend => 8,
        });
    }

    fn prim(&mut self, op: &PrimOp) {
        use PrimOp as P;
        match op {
            P::TypeTest(t) => {
                self.u8(0);
                self.u8(match t {
                    TypeTest::Integer => 0,
                    TypeTest::Float => 1,
                    TypeTest::Number => 2,
                    TypeTest::Atom => 3,
                    TypeTest::Pid => 4,
                    TypeTest::Reference => 5,
                    TypeTest::Port => 6,
                    TypeTest::Nil => 7,
                    TypeTest::Binary => 8,
                    TypeTest::Bitstring => 9,
                    TypeTest::List => 10,
                    TypeTest::NonEmptyList => 11,
                    TypeTest::Tuple => 12,
                    TypeTest::Map => 13,
                    TypeTest::Function => 14,
                    TypeTest::Boolean => 15,
                    TypeTest::AnyNativeRecord => 16,
                });
            }
            P::IsFunctionArity => self.u8(1),
            P::TestArity(a) => {
                self.u8(2);
                self.u32(*a);
            }
            P::IsTaggedTuple { arity, tag_atom } => {
                self.u8(3);
                self.u32(*arity);
                self.atom(*tag_atom);
            }
            P::IsNativeRecord(r) => {
                self.u8(4);
                self.record(*r);
            }
            P::IsRecordAccessible => self.u8(5),
            P::Cmp(c) => {
                self.u8(6);
                self.cmp(*c);
            }
            P::HasMapFields => self.u8(7),
            P::TupleSetElement { idx } => {
                self.u8(8);
                self.u32(*idx);
            }
            P::UpdateRecord { size, idxs, inplace } => {
                self.u8(9);
                self.u32(*size);
                self.u32s(idxs);
                self.bool(*inplace);
            }
            P::MapGetElements => self.u8(10),
            P::MapPutAssoc => self.u8(11),
            P::MapPutExact => self.u8(12),
            P::PutRecord { record, create, keys } => {
                self.u8(13);
                self.opt_record(*record);
                self.bool(*create);
                self.atoms_list(keys);
            }
            P::GetRecordElements { keys } => {
                self.u8(14);
                self.atoms_list(keys);
            }
            P::GetRecordField { record, field } => {
                self.u8(15);
                self.opt_record(*record);
                self.atom(*field);
            }
            P::GetException => self.u8(16),
            P::CatchValue => self.u8(17),
            P::BuildStacktrace => self.u8(18),
            P::RawRaise => self.u8(19),
            P::ReRaise => self.u8(20),
            P::Raise { class } => {
                self.u8(21);
                self.u64(*class);
            }
            P::FloatFromTerm => self.u8(22),
            P::FloatUnbox => self.u8(23),
            P::FloatBox => self.u8(24),
            P::FloatArith(o) => {
                self.u8(25);
                self.float_op(*o);
            }
            P::FloatArithUnchecked(o) => {
                self.u8(51);
                self.float_op(*o);
            }
            P::FloatCmp(c) => {
                self.u8(26);
                self.cmp(*c);
            }
            P::FloatTrunc { mod_atom, fun_atom } => {
                self.u8(27);
                self.atom(*mod_atom);
                self.atom(*fun_atom);
            }
            P::Bif { bif, mod_atom, fun_atom } => {
                self.u8(28);
                self.u8(match bif {
                    InlineBif::Element => 0,
                    InlineBif::TupleSize => 1,
                    InlineBif::Hd => 2,
                    InlineBif::Tl => 3,
                    InlineBif::ByteSize => 4,
                    InlineBif::BitSize => 5,
                    InlineBif::MathSqrt => 6,
                    InlineBif::Trunc => 7,
                    InlineBif::Rem => 8,
                    InlineBif::Div => 9,
                    InlineBif::Band => 10,
                    InlineBif::Bor => 11,
                    InlineBif::Bxor => 12,
                    InlineBif::Bsl => 13,
                    InlineBif::Bsr => 14,
                    InlineBif::Bnot => 15,
                });
                self.atom(*mod_atom);
                self.atom(*fun_atom);
            }
            P::CheckTimeout => self.u8(29),
            P::RecvNext => self.u8(30),
            P::RecvTimeout => self.u8(31),
            P::RecvMarkerReserve => self.u8(32),
            P::RecvMarkerBind => self.u8(33),
            P::RecvMarkerUse => self.u8(34),
            P::RecvMarkerClear => self.u8(35),
            P::BsStartMatch => self.u8(36),
            P::BsGetPosition => self.u8(37),
            P::BsSetPosition => self.u8(38),
            P::BsGetTail => self.u8(39),
            P::BsTestTail { bits } => {
                self.u8(40);
                self.u64(*bits);
            }
            P::BsTestUnit { unit } => {
                self.u8(41);
                self.u32(*unit);
            }
            P::BsEnsureAtLeast { bits, unit } => {
                self.u8(42);
                self.u64(*bits);
                self.u32(*unit);
            }
            P::BsEnsureExactly { bits } => {
                self.u8(43);
                self.u64(*bits);
            }
            P::BsMatchString { bits, bytes } => {
                self.u8(44);
                self.u64(*bits);
                self.bytes(bytes);
            }
            P::BsEqual { bits, value } => {
                self.u8(45);
                self.u32(*bits);
                self.u64(*value);
            }
            P::BsGet { kind, unit, flags } => {
                self.u8(46);
                self.bs_kind(*kind);
                self.u32(*unit);
                self.u32(*flags);
            }
            P::BsSkip { kind, unit, flags } => {
                self.u8(47);
                self.bs_kind(*kind);
                self.u32(*unit);
                self.u32(*flags);
            }
            P::BsInitWritable => self.u8(48),
            P::BsCreateBin { unit, segments } => {
                self.u8(49);
                self.u32(*unit);
                self.len(segments.len());
                for s in segments {
                    self.bs_kind(s.kind);
                    self.u32(s.unit);
                    self.u32(s.flags);
                    self.bytes(&s.bytes);
                }
            }
            P::NifStart => self.u8(50),
            P::IntBitOp(bop) => {
                self.u8(52);
                match bop {
                    beamc_core::ssa::IntBitOp::Band => self.u8(0),
                    beamc_core::ssa::IntBitOp::Bor => self.u8(1),
                    beamc_core::ssa::IntBitOp::Bxor => self.u8(2),
                    beamc_core::ssa::IntBitOp::Bnot => self.u8(3),
                    beamc_core::ssa::IntBitOp::Shl(k) => {
                        self.u8(4);
                        self.u8(*k);
                    }
                    beamc_core::ssa::IntBitOp::Sar(k) => {
                        self.u8(5);
                        self.u8(*k);
                    }
                }
            }
        }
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
            LitNode::NativeRecord { mod_atom, name_atom, field_atoms, values } => {
                self.u8(10);
                self.atom(*mod_atom);
                self.atom(*name_atom);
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

struct Dec<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Dec<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let s = self.b.get(self.at..end)?;
        self.at = end;
        Some(s)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i64(&mut self) -> Option<i64> {
        Some(self.u64()? as i64)
    }
    fn bool(&mut self) -> Option<bool> {
        match self.u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
    /// A length, bounded by the bytes left (every element takes at least one byte).
    fn len(&mut self) -> Option<usize> {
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
    fn bytes(&mut self) -> Option<Vec<u8>> {
        let n = self.len()?;
        Some(self.take(n)?.to_vec())
    }
    fn u32s(&mut self) -> Option<Vec<u32>> {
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

    fn function(&mut self) -> Option<SsaFunction> {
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

    fn cmp(&mut self) -> Option<CmpOp> {
        Some(match self.u8()? {
            0 => CmpOp::EqExact,
            1 => CmpOp::NeExact,
            2 => CmpOp::Eq,
            3 => CmpOp::Ne,
            4 => CmpOp::Lt,
            5 => CmpOp::Ge,
            _ => return None,
        })
    }

    fn float_op(&mut self) -> Option<FloatOp> {
        Some(match self.u8()? {
            0 => FloatOp::Add,
            1 => FloatOp::Sub,
            2 => FloatOp::Mul,
            3 => FloatOp::Div,
            4 => FloatOp::Neg,
            5 => FloatOp::Sqrt,
            _ => return None,
        })
    }

    fn record(&mut self) -> Option<RecordRef> {
        Some(RecordRef { mod_atom: self.u32()?, name_atom: self.u32()? })
    }

    fn opt_record(&mut self) -> Option<Option<RecordRef>> {
        match self.u8()? {
            0 => Some(None),
            1 => Some(Some(self.record()?)),
            _ => None,
        }
    }

    fn bs_kind(&mut self) -> Option<BsKind> {
        Some(match self.u8()? {
            0 => BsKind::Integer,
            1 => BsKind::Float,
            2 => BsKind::Binary,
            3 => BsKind::Utf8,
            4 => BsKind::Utf16,
            5 => BsKind::Utf32,
            6 => BsKind::String,
            7 => BsKind::Append,
            8 => BsKind::PrivateAppend,
            _ => return None,
        })
    }

    fn prim(&mut self) -> Option<PrimOp> {
        use PrimOp as P;
        Some(match self.u8()? {
            0 => P::TypeTest(match self.u8()? {
                0 => TypeTest::Integer,
                1 => TypeTest::Float,
                2 => TypeTest::Number,
                3 => TypeTest::Atom,
                4 => TypeTest::Pid,
                5 => TypeTest::Reference,
                6 => TypeTest::Port,
                7 => TypeTest::Nil,
                8 => TypeTest::Binary,
                9 => TypeTest::Bitstring,
                10 => TypeTest::List,
                11 => TypeTest::NonEmptyList,
                12 => TypeTest::Tuple,
                13 => TypeTest::Map,
                14 => TypeTest::Function,
                15 => TypeTest::Boolean,
                16 => TypeTest::AnyNativeRecord,
                _ => return None,
            }),
            1 => P::IsFunctionArity,
            2 => P::TestArity(self.u32()?),
            3 => P::IsTaggedTuple { arity: self.u32()?, tag_atom: self.u32()? },
            4 => P::IsNativeRecord(self.record()?),
            5 => P::IsRecordAccessible,
            6 => P::Cmp(self.cmp()?),
            7 => P::HasMapFields,
            8 => P::TupleSetElement { idx: self.u32()? },
            9 => P::UpdateRecord {
                size: self.u32()?,
                idxs: self.u32s()?,
                inplace: self.bool()?,
            },
            10 => P::MapGetElements,
            11 => P::MapPutAssoc,
            12 => P::MapPutExact,
            13 => P::PutRecord {
                record: self.opt_record()?,
                create: self.bool()?,
                keys: self.u32s()?,
            },
            14 => P::GetRecordElements { keys: self.u32s()? },
            15 => P::GetRecordField { record: self.opt_record()?, field: self.u32()? },
            16 => P::GetException,
            17 => P::CatchValue,
            18 => P::BuildStacktrace,
            19 => P::RawRaise,
            20 => P::ReRaise,
            21 => P::Raise { class: self.u64()? },
            22 => P::FloatFromTerm,
            23 => P::FloatUnbox,
            24 => P::FloatBox,
            25 => P::FloatArith(self.float_op()?),
            51 => P::FloatArithUnchecked(self.float_op()?),
            26 => P::FloatCmp(self.cmp()?),
            27 => P::FloatTrunc { mod_atom: self.u32()?, fun_atom: self.u32()? },
            28 => {
                let bif = match self.u8()? {
                    0 => InlineBif::Element,
                    1 => InlineBif::TupleSize,
                    2 => InlineBif::Hd,
                    3 => InlineBif::Tl,
                    4 => InlineBif::ByteSize,
                    5 => InlineBif::BitSize,
                    6 => InlineBif::MathSqrt,
                    7 => InlineBif::Trunc,
                    8 => InlineBif::Rem,
                    9 => InlineBif::Div,
                    10 => InlineBif::Band,
                    11 => InlineBif::Bor,
                    12 => InlineBif::Bxor,
                    13 => InlineBif::Bsl,
                    14 => InlineBif::Bsr,
                    15 => InlineBif::Bnot,
                    _ => return None,
                };
                P::Bif { bif, mod_atom: self.u32()?, fun_atom: self.u32()? }
            }
            29 => P::CheckTimeout,
            30 => P::RecvNext,
            31 => P::RecvTimeout,
            32 => P::RecvMarkerReserve,
            33 => P::RecvMarkerBind,
            34 => P::RecvMarkerUse,
            35 => P::RecvMarkerClear,
            36 => P::BsStartMatch,
            37 => P::BsGetPosition,
            38 => P::BsSetPosition,
            39 => P::BsGetTail,
            40 => P::BsTestTail { bits: self.u64()? },
            41 => P::BsTestUnit { unit: self.u32()? },
            42 => P::BsEnsureAtLeast { bits: self.u64()?, unit: self.u32()? },
            43 => P::BsEnsureExactly { bits: self.u64()? },
            44 => P::BsMatchString { bits: self.u64()?, bytes: self.bytes()? },
            45 => P::BsEqual { bits: self.u32()?, value: self.u64()? },
            46 => P::BsGet { kind: self.bs_kind()?, unit: self.u32()?, flags: self.u32()? },
            47 => P::BsSkip { kind: self.bs_kind()?, unit: self.u32()?, flags: self.u32()? },
            48 => P::BsInitWritable,
            49 => {
                let unit = self.u32()?;
                let n = self.len()?;
                let mut segments = Vec::with_capacity(n);
                for _ in 0..n {
                    segments.push(BsSegment {
                        kind: self.bs_kind()?,
                        unit: self.u32()?,
                        flags: self.u32()?,
                        bytes: self.bytes()?,
                    });
                }
                P::BsCreateBin { unit, segments }
            }
            50 => P::NifStart,
            52 => P::IntBitOp(match self.u8()? {
                0 => beamc_core::ssa::IntBitOp::Band,
                1 => beamc_core::ssa::IntBitOp::Bor,
                2 => beamc_core::ssa::IntBitOp::Bxor,
                3 => beamc_core::ssa::IntBitOp::Bnot,
                4 => beamc_core::ssa::IntBitOp::Shl(self.u8()?),
                5 => beamc_core::ssa::IntBitOp::Sar(self.u8()?),
                _ => return None,
            }),
            _ => return None,
        })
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
// Entries.
// ---------------------------------------------------------------------------------------------

/// What a V3 entry replays: the function after the rounds and `finish_one`, with its final
/// value facts and executable-block set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V3Entry {
    pub f: SsaFunction,
    pub vals: Vec<ValFact>,
    pub exec: BitSet,
}

const ENTRY_MAGIC: &[u8] = b"v3e1";

pub fn encode_entry(f: &SsaFunction, vals: &[ValFact], exec: &BitSet) -> Vec<u8> {
    let mut e = Enc::default();
    e.out.extend_from_slice(ENTRY_MAGIC);
    e.function(f);
    e.facts(vals);
    e.bitset(exec);
    e.out
}

/// Decode an entry for function slot `i` (`None` on malformed bytes or a foreign slot).
pub fn decode_entry(bytes: &[u8], i: usize) -> Option<V3Entry> {
    let rest = bytes.strip_prefix(ENTRY_MAGIC)?;
    let mut d = Dec { b: rest, at: 0 };
    let f = d.function()?;
    let vals = d.facts()?;
    let exec = d.bitset()?;
    if d.at != rest.len() || f.id.0 as usize != i {
        return None;
    }
    Some(V3Entry { f, vals, exec })
}

// ---------------------------------------------------------------------------------------------
// Keys.
// ---------------------------------------------------------------------------------------------

fn put_part(h: &mut Sha256, b: &[u8]) {
    h.update(&(b.len() as u64).to_le_bytes());
    h.update(b);
}

/// The V3 key of function `i`: everything its rounds read, gathered from the program and
/// its facts at the start of the scalar rounds (see the module docs).
pub fn v3_key(
    p: &SsaProgram,
    fx: &Facts,
    specs: &[Spec],
    roles: &SpecRoles,
    i: usize,
    build_id: &[u8],
) -> CacheKey {
    v3_key_refs(p, fx, specs, roles, i, build_id).0
}

/// The program context a V3 key covers beyond function `i` itself: the functions, literal
/// nodes (deep closure) and atoms it names (sorted, deduplicated).
#[derive(Debug, Default, Clone)]
pub struct Refs {
    pub funcs: Vec<u32>,
    pub lits: Vec<u32>,
    pub atoms: Vec<u32>,
}

/// `v3_key` and the context it covers.
pub fn v3_key_refs(
    p: &SsaProgram,
    fx: &Facts,
    specs: &[Spec],
    roles: &SpecRoles,
    i: usize,
    build_id: &[u8],
) -> (CacheKey, Refs) {
    let f = &p.functions[i];
    let n = p.functions.len();
    let mut e = Enc::default();
    e.function(f);
    let mut h = Sha256::new();
    put_part(&mut h, V3_CAS_SCHEMA.as_bytes());
    put_part(&mut h, build_id);
    put_part(&mut h, &e.out);
    // Own facts.
    e.out.clear();
    e.facts(fx.vals.get(i).map(|v| v.as_slice()).unwrap_or(&[]));
    match fx.exec.get(i) {
        Some(x) => e.bitset(x),
        None => e.u8(0xff),
    }
    match fx.rets.get(i) {
        Some(r) => e.facts(r),
        None => e.u8(0xff),
    }
    e.bool(fx.accepted.contains(i));
    // Own Dual ABI roles (`redirect_all` skips a wrapper's calls to itself; generic clones
    // are in `no_spec`).
    for &(role, s) in roles.of(i) {
        e.u8(role);
        e.u32(s);
        spec_bytes(&mut e, &specs[s as usize]);
    }
    put_part(&mut h, &e.out);
    // Callees: bounds, return facts, accepted bits, and for a Dual ABI wrapper what
    // `redirect_all` rewrites a call to it with (the plan, the worker's return types,
    // facts and accepted bit).
    let mut funcs = std::mem::take(&mut e.funcs);
    funcs.sort_unstable();
    funcs.dedup();
    e.out.clear();
    for &c in &funcs {
        let c = c as usize;
        e.u32(c as u32);
        e.bool(c < n);
        match fx.rets.get(c) {
            Some(r) => {
                e.u8(1);
                e.facts(r);
            }
            None => e.u8(0),
        }
        e.bool(fx.accepted.contains(c));
        for &(role, s) in roles.of(c) {
            e.u8(role);
            e.u32(s);
            let sp = &specs[s as usize];
            spec_bytes(&mut e, sp);
            if role == 0 {
                let w = sp.worker;
                match p.functions.get(w) {
                    Some(g) => {
                        e.u8(1);
                        e.tys(&g.ret_types);
                    }
                    None => e.u8(0),
                }
                match fx.rets.get(w) {
                    Some(r) => {
                        e.u8(1);
                        e.facts(r);
                    }
                    None => e.u8(0),
                }
                e.bool(fx.accepted.contains(w));
            }
        }
        e.u8(0xfe);
    }
    put_part(&mut h, &e.out);
    // Literals: the closure of the referenced nodes, deep (each node once, in DFS order).
    let mut seen: std::collections::HashSet<u32> = std::collections::HashSet::new();
    let mut work = std::mem::take(&mut e.lits);
    work.reverse();
    e.out.clear();
    while let Some(l) = work.pop() {
        if !seen.insert(l) {
            continue;
        }
        e.lits.clear();
        e.u32(l);
        match p.literals.get(l as usize) {
            Some(node) => {
                e.u8(1);
                e.lit_node(node);
            }
            None => e.u8(0),
        }
        let before = work.len();
        work.extend_from_slice(&e.lits);
        work[before..].reverse();
    }
    put_part(&mut h, &e.out);
    // Atom names; the frozen well-known atoms always (passes may name them by id).
    let mut atoms = std::mem::take(&mut e.atoms);
    atoms.extend(0..beamc_core::abi::WELL_KNOWN_ATOM_COUNT);
    atoms.sort_unstable();
    atoms.dedup();
    e.out.clear();
    for &a in &atoms {
        e.u32(a);
        match p.atom_table.get(a as usize) {
            Some(s) => {
                e.u8(1);
                e.bytes(s.as_bytes());
            }
            None => e.u8(0),
        }
    }
    put_part(&mut h, &e.out);
    let mut lits: Vec<u32> = seen.into_iter().collect();
    lits.sort_unstable();
    (CacheKey(h.finish()), Refs { funcs, lits, atoms })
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

fn spec_bytes(e: &mut Enc, sp: &Spec) {
    e.u64(sp.wrapper as u64);
    e.u64(sp.worker as u64);
    e.tys(&sp.params);
    e.tys(&sp.rets);
    e.tys(&sp.orig_params);
    e.tys(&sp.orig_rets);
    match sp.generic {
        None => e.u8(0),
        Some(g) => {
            e.u8(1);
            e.u64(g as u64);
        }
    }
}
// ---------------------------------------------------------------------------------------------
// Key audit (tests).
// ---------------------------------------------------------------------------------------------

/// Checks on a real program that function `i`'s scalar steps (three rounds of
/// `scalar_pre` / `scalar_post`, then `finish_one`) read nothing outside its V3 key: they
/// are run once in a worker shell holding the real context and once in a shell whose
/// context *not* covered by the key is poisoned (other atoms renamed, other literal nodes
/// replaced, other functions' return facts and accepted bits changed); both must produce
/// the same function, facts and executable set. `Err` names the first difference.
pub fn audit_keyed_context(
    p: &SsaProgram,
    fx: &Facts,
    specs: &[Spec],
    roles: &SpecRoles,
    i: usize,
) -> Result<(), String> {
    use beamc_core::opt::{self, OptStats};
    let (_, refs) = v3_key_refs(p, fx, specs, roles, i, b"audit");
    let n = p.functions.len();
    let empty = || SsaFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity: 0,
        conv: CallConv::Boxed,
        param_types: Vec::new(),
        ret_types: Vec::new(),
        blocks: Vec::new(),
        val_types: Vec::new(),
    };
    let shell = |poison: bool| -> (SsaProgram, Facts) {
        let mut functions: Vec<SsaFunction> = (0..n).map(|_| empty()).collect();
        functions[i] = p.functions[i].clone();
        let mut vals = vec![Vec::new(); n];
        vals[i] = fx.vals[i].clone();
        let mut exec = vec![BitSet::new(0); n];
        exec[i] = fx.exec[i].clone();
        let mut sp = SsaProgram {
            atom_table: p.atom_table.clone(),
            functions,
            exports: p.exports.clone(),
            literals: p.literals.clone(),
            on_load: p.on_load.clone(),
            records: p.records.clone(),
        };
        let mut sfx = Facts {
            vals,
            rets: fx.rets.clone(),
            exec,
            accepted: fx.accepted.clone(),
        };
        if poison {
            for (a, name) in sp.atom_table.iter_mut().enumerate() {
                if refs.atoms.binary_search(&(a as u32)).is_err() {
                    *name = format!("\u{1}poison-{a}");
                }
            }
            for (l, node) in sp.literals.iter_mut().enumerate() {
                if refs.lits.binary_search(&(l as u32)).is_err() {
                    *node = LitNode::BigInt {
                        negative: true,
                        magnitude_le: vec![0xEE, 0xEE, 0xEE, 0x0E],
                    };
                }
            }
            for c in 0..sfx.rets.len() {
                if c != i && refs.funcs.binary_search(&(c as u32)).is_err() {
                    for r in sfx.rets[c].iter_mut() {
                        *r = ValFact::Tuple { arity: 0xDEAD };
                    }
                    if sfx.accepted.contains(c) {
                        sfx.accepted.clear_bit(c);
                    } else {
                        sfx.accepted.insert(c);
                    }
                }
            }
            sp.exports.clear();
            sp.on_load.clear();
            sp.records.clear();
        }
        let mut st = OptStats::default();
        for round in 0..opt::SCALAR_ROUNDS {
            opt::scalar_pre(&mut sp, &mut sfx, i, &mut st);
            opt::scalar_post(&mut sp, &mut sfx, i, &mut st);
            let _ = round;
        }
        opt::finish_one(&mut sp.functions[i], &mut st);
        (sp, sfx)
    };
    let (a, afx) = shell(false);
    let (b, bfx) = shell(true);
    if a.functions[i] != b.functions[i] {
        return Err(format!("function {i}: body differs with unkeyed context poisoned"));
    }
    if afx.vals[i] != bfx.vals[i] || afx.exec[i] != bfx.exec[i] {
        return Err(format!("function {i}: facts differ with unkeyed context poisoned"));
    }
    Ok(())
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

    #[test]
    fn function_and_entry_codecs_round_trip() {
        let f = sample();
        let b = encode_function(&f);
        assert_eq!(decode_function(&b).as_ref(), Some(&f));
        let vals = vec![ValFact::Any, ValFact::SmallInt { lo: -3, hi: 9 }, ValFact::Atom { id: 2 }];
        let mut exec = BitSet::new(2);
        exec.insert(1);
        let e = encode_entry(&f, &vals, &exec);
        let d = decode_entry(&e, 3).expect("decodes");
        assert_eq!(d, V3Entry { f: f.clone(), vals, exec });
        assert!(decode_entry(&e, 4).is_none(), "foreign slot");
        for cut in 0..e.len() {
            assert!(decode_entry(&e[..cut], 3).is_none(), "truncated at {cut}");
        }
    }

    #[test]
    fn encoder_collects_referenced_ids() {
        let mut e = Enc::default();
        e.function(&sample());
        assert_eq!(e.funcs, vec![7]);
        assert_eq!(e.lits, vec![4]);
        assert_eq!(e.atoms, vec![30, 31, 9]);
    }
}
