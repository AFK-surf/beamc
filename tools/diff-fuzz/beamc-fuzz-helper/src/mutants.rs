//! Changed inputs of the certified checks, for `stage-trace` (`U-AENEAS-BREADTH`): programs the compiler itself never
//! makes, each made from a seed, so that the refusals of the strict linear check and of the encoding validator run too.

use beamc_core::Target;
use beamc_core::abi::{GcLocKind, GcRootKind};
use beamc_core::beam::{BeamArg, BeamInstr, BeamModule, BeamProgram};
use beamc_core::certcheck_derive::{Step, AX_HDR, AX_IMM_NE, AX_SATURATE, AX_SEED, AX_TERMCMP, AX_TYPE, AX_TYPE_INV, AX_WEQ, AX_W_FWD};
use beamc_core::certfmt::{Cert, Decision, LocMeaning, ValExpr};
use beamc_core::encode::{verify, CompiledProgram, EncodeWitness};
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{AluOp, Cond, FloatBin, MachOp, PhysMachFunction, PhysMachProgram, RtSym, ShiftOp, SymRef};
use beamc_core::mach_verify::segprod;
use beamc_core::ssa::{
    BlockId, BsKind, BsSegment, CmpOp, FloatOp, FuncId, InlineBif, IntBitOp, LitNode, PrimOp, RecordName, RecordRef, RecordScope, SsaBlock, SsaInstr, SsaProgram, SsaTerm,
    SwitchCase, SwitchKey, SwitchKind, TypeTest, ValId, ValType,
};
use beamc_core::ssa_sym::sym::{shift_code, Arena, Node, NONE};
use beamc_core::witness::ValFact;

pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Self {
        Random(seed.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15))
    }
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 16) % n.max(1) as u64) as usize
    }
    fn of<T: Clone>(&mut self, v: &[T]) -> T {
        v[self.below(v.len())].clone()
    }
}

const CONDS: [Cond; 13] = [
    Cond::Eq, Cond::Ne, Cond::Lt, Cond::Le, Cond::Gt, Cond::Ge, Cond::Ult, Cond::Ule, Cond::Ugt, Cond::Uge, Cond::Ovf, Cond::NoOvf, Cond::MulOvf,
];

/// Any op, with registers, offsets and immediates of every size class.
fn any_op(r: &mut Random, labels: u32, funcs: u32, safepoints: u32) -> MachOp {
    let g = |r: &mut Random| r.below(16) as u8;
    let f = |r: &mut Random| 32 + r.below(16) as u8;
    let off = |r: &mut Random| r.of(&[0, 8, -8, 16, 120, 128, 1024, 4096, -4096, 40000, 1, 3]);
    let imm = |r: &mut Random| r.of(&[0, 1, -1, 7, 63, 127, 128, -128, 255, 256, 65535, 1 << 20, i32::MAX, i32::MIN]);
    let label = r.below(labels as usize + 1) as u32;
    let safepoint = r.below(safepoints as usize + 1) as u32;
    let func = r.below(funcs as usize + 1) as u32;
    let alu = r.of(&[AluOp::Add, AluOp::Sub, AluOp::And, AluOp::Or, AluOp::Xor, AluOp::Mul]);
    let shift = r.of(&[ShiftOp::Shl, ShiftOp::Sar, ShiftOp::Shr]);
    match r.below(36) {
        0 => MachOp::MovRR { dst: g(r), src: g(r) },
        1 => MachOp::MovRR { dst: f(r), src: g(r) },
        2 => MachOp::MovRR { dst: g(r), src: f(r) },
        3 => MachOp::MovRR { dst: f(r), src: f(r) },
        4 => MachOp::MovRI { dst: g(r), imm: r.of(&[0, 1, 127, 0xFFFF_FFFF, 1 << 40, u64::MAX, 0x7FFF_FFFF, 0xFFFF_FFFF_8000_0000, 59]) },
        5 | 6 => MachOp::Load { dst: g(r), base: g(r), off: off(r) },
        7 => MachOp::Load { dst: f(r), base: g(r), off: off(r) },
        8 | 9 => MachOp::Store { src: g(r), base: g(r), off: off(r) },
        10 => MachOp::Store { src: f(r), base: g(r), off: off(r) },
        11 => MachOp::Lea { dst: g(r), base: g(r), off: off(r) },
        12 => MachOp::AluRR { op: alu, dst: g(r), src: g(r) },
        13 => MachOp::AluRI { op: alu, dst: g(r), imm: imm(r) },
        14 => MachOp::MulOvf { dst: g(r), src: g(r) },
        15 => MachOp::Shift { op: shift, dst: g(r), amt: r.below(64) as u8 },
        16 => MachOp::CmpRR { a: g(r), b: g(r) },
        17 => MachOp::CmpRI { a: g(r), imm: imm(r) },
        18 => MachOp::SetCC { cond: r.of(&CONDS), dst: g(r) },
        19 => MachOp::Jmp { label },
        20 => MachOp::Jcc { cond: r.of(&CONDS), label },
        21 => MachOp::DivRem { rem: r.below(2) == 0 },
        22 => MachOp::CallFunc { func, safepoint },
        23 => MachOp::CallRt { sym: r.of(&[RtSym::Yield, RtSym::GcAlloc, RtSym::GrowStack, RtSym::Raise, RtSym::ApplyMfa, RtSym::Send, RtSym::BifAdd]), safepoint },
        24 => MachOp::TailJmpFunc { func },
        25 => r.of(&[MachOp::Ret, MachOp::Trap]),
        26 => MachOp::LeaSym { dst: g(r), sym: r.of(&[SymRef::Literal(0), SymRef::Literal(1), SymRef::XEntry(0), SymRef::XRet]) },
        27 => MachOp::PrimDesc { dst: g(r), local: r.below(3) as u32 },
        28 => MachOp::CallInd { reg: g(r), safepoint },
        29 => MachOp::TailJmpInd { reg: g(r) },
        30 => MachOp::LoadIdx { dst: g(r), base: g(r), index: g(r), size: r.of(&[1, 2, 4, 8]) },
        31 => r.of(&[MachOp::Bswap { dst: 0, wide: true }, MachOp::Bswap { dst: 9, wide: false }, MachOp::RorRI { dst: 3, amt: 8 }, MachOp::RorRI { dst: 12, amt: 1 }]),
        32 => MachOp::FloatBin { op: r.of(&[FloatBin::Add, FloatBin::Sub, FloatBin::Mul, FloatBin::Div]), dst: f(r), lhs: f(r), rhs: f(r) },
        33 => r.of(&[MachOp::FloatSqrt { dst: 33, src: 41 }, MachOp::FloatNeg { dst: 32, src: 32 }, MachOp::FloatNeg { dst: 42, src: 35 }]),
        34 => r.of(&[MachOp::IntToFloat { dst: 34, src: 9 }, MachOp::FloatToInt { dst: 1, src: 44 }]),
        _ => MachOp::FloatCmp { a: f(r), b: f(r) },
    }
}

/// Puts the stack check at the entry of `f`, as the selector gives it to a function that needs one: the checks accept it.
fn stack_check(f: &mut PhysMachFunction) {
    let x86 = beamc_core::mach::X86_REGS;
    let (frame, labels) = (f.frame_size, f.num_labels);
    let probe = [
        MachOp::Lea { dst: x86.s0, base: x86.sp, off: -(frame as i32 + x86.stack_slack) },
        MachOp::Load { dst: x86.s1, base: x86.ctx, off: beamc_core::abi::CTX_OFF_STACK_LIMIT },
        MachOp::CmpRR { a: x86.s0, b: x86.s1 },
        MachOp::Jcc { cond: Cond::Ult, label: labels },
        MachOp::Label(labels + 1),
    ];
    f.ops.splice(0..0, probe);
    f.ops.extend([MachOp::Label(labels), MachOp::GrowStack { frame }, MachOp::Jmp { label: labels + 1 }]);
    f.num_labels += 2;
}

/// `m` with one to four ops of one function put in, taken out, replaced or exchanged; seed 0 is a stack check put in, and a
/// seed from a million on that many more slots in every frame, which makes the strict check run out of its work budget. Every fourth seed only puts in ops
/// that need no relocation, which the validator then follows to the end.
pub fn program(m: &PhysMachProgram, seed: u64) -> PhysMachProgram {
    let mut r = Random::new(seed);
    let mut m = m.clone();
    let funcs = m.functions.len();
    if funcs == 0 {
        return m;
    }
    if seed >= 1_000_000 {
        let more = 8 * (seed - 1_000_000) as u32;
        for f in m.functions.iter_mut().filter(|f| f.frame_size > 0) {
            f.frame_size += more;
            for op in &mut f.ops {
                match op {
                    MachOp::FrameEnter { frame } | MachOp::FrameExit { frame } | MachOp::GrowStack { frame } => *frame += more,
                    _ => {}
                }
            }
            stack_check(f);
        }
        return m;
    }
    let at = r.below(funcs);
    let f = &mut m.functions[at];
    let (labels, safepoints) = (f.num_labels, f.safepoints.len() as u32);
    if seed == 0 {
        stack_check(f);
        return m;
    }
    for _ in 0..1 + r.below(4) {
        let n = f.ops.len();
        let i = r.below(n);
        let mut op = any_op(&mut r, labels, funcs as u32, safepoints);
        if seed % 4 == 0 {
            while matches!(op, MachOp::Jmp { .. } | MachOp::Jcc { .. } | MachOp::DivRem { .. } | MachOp::CallFunc { .. } | MachOp::CallRt { .. }
                | MachOp::TailJmpFunc { .. } | MachOp::LeaSym { .. } | MachOp::PrimDesc { .. } | MachOp::CallInd { .. } | MachOp::TailJmpInd { .. } | MachOp::Ret)
            {
                op = any_op(&mut r, labels, funcs as u32, safepoints);
            }
            f.ops.insert(i, op);
            continue;
        }
        match r.below(5) {
            0 => f.ops.insert(i, op),
            1 if n > 1 => {
                f.ops.remove(i);
            }
            2 if n > 0 => f.ops[i] = op,
            3 if n > 1 => f.ops.swap(i, (i + 1) % n),
            _ if n > 0 => {
                let again = f.ops[i].clone();
                f.ops.insert(i, again);
            }
            _ => {}
        }
    }
    m
}

/// A function body being made: the types of its values, and which each block may use.
struct Body {
    types: Vec<ValType>,
    /// The values the current block may use.
    live: Vec<ValId>,
    instrs: Vec<SsaInstr>,
    atoms: usize,
    funcs: Vec<usize>,
    literals: usize,
    /// The block a failing op goes to.
    fail: BlockId,
}

impl Body {
    fn new_val(&mut self, t: ValType) -> ValId {
        self.types.push(t);
        ValId(self.types.len() as u32 - 1)
    }

    /// A value of the type, a constant if there is none.
    fn val(&mut self, r: &mut Random, t: ValType) -> ValId {
        let of: Vec<ValId> = self.live.iter().copied().filter(|v| self.types[v.0 as usize] == t).collect();
        if !of.is_empty() && r.below(6) != 0 {
            return r.of(&of);
        }
        let dst = self.new_val(t);
        let ins = match t {
            ValType::F64 => SsaInstr::ConstFloatBits { dst, bits: r.of(&[0, 1.5f64.to_bits(), (-0.0f64).to_bits(), 1e300f64.to_bits()]) },
            ValType::I64 => {
                let src = self.val(r, ValType::Term);
                SsaInstr::UnboxI64 { dst, src, fail: self.fail }
            }
            ValType::Bool => {
                let (lhs, rhs) = (self.val(r, ValType::I64), self.val(r, ValType::I64));
                SsaInstr::CmpLt { dst, lhs, rhs }
            }
            _ => match r.below(4) {
                0 => SsaInstr::ConstAtom { dst, atom_id: r.below(self.atoms) as u32 },
                1 => SsaInstr::ConstNil { dst },
                2 if self.literals > 0 => SsaInstr::ConstLiteral { dst, lit: r.below(self.literals) as u32 },
                _ => SsaInstr::ConstSmall { dst, val: r.of(&[0, 1, -1, 7, 255, 1 << 31, -(1 << 40), (1 << 59) - 1, -(1 << 59)]) },
            },
        };
        self.instrs.push(ins);
        self.live.push(dst);
        dst
    }

    fn vals(&mut self, r: &mut Random, n: usize) -> Vec<ValId> {
        (0..n).map(|_| self.val(r, ValType::Term)).collect()
    }

    fn prim(&mut self, r: &mut Random, op: PrimOp, args: Vec<ValId>, results: &[ValType], fails: bool) {
        let dsts: Vec<ValId> = results.iter().map(|t| self.new_val(*t)).collect();
        self.live.extend(&dsts);
        let fail = if fails && r.below(4) != 0 { Some(self.fail) } else { None };
        self.instrs.push(SsaInstr::Prim { dsts, op, args, fail });
    }

    /// One op, with operands of the types it takes.
    fn op(&mut self, r: &mut Random) {
        use ValType::{Bool, Term, F64, I64};
        let atom = r.below(self.atoms) as u32;
        let atom2 = r.below(self.atoms) as u32;
        let cmp = r.of(&[CmpOp::EqExact, CmpOp::NeExact, CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Ge]);
        let wide = r.of(&[1, 2, 3, 9, 33, 40]);
        let kind = r.of(&[BsKind::Integer, BsKind::Float, BsKind::Binary, BsKind::Utf8, BsKind::Utf16, BsKind::Utf32]);
        let flags = r.of(&[0, 2, 4, 6, 0x10]);
        let name = RecordName { mod_atom: atom, name_atom: atom2 };
        let over = if r.below(3) == 0 { None } else { Some(self.fail) };
        let keys: Vec<u32> = (0..wide as u32).map(|k| k % self.atoms as u32).collect();
        match r.below(40) {
            0..=2 => {
                let t = r.of(&[Term, I64]);
                let (lhs, rhs) = (self.val(r, t), self.val(r, t));
                let dst = self.new_val(t);
                self.live.push(dst);
                self.instrs.push(match r.below(5) {
                    0 => SsaInstr::Add { dst, lhs, rhs, overflow: over },
                    1 => SsaInstr::Sub { dst, lhs, rhs, overflow: over },
                    2 => SsaInstr::Mul { dst, lhs, rhs, overflow: over },
                    3 => SsaInstr::IntDiv { dst, lhs, rhs, fail: self.fail },
                    _ => SsaInstr::IntRem { dst, lhs, rhs, fail: self.fail },
                });
            }
            3..=5 => {
                let t = r.of(&[Term, I64, Bool, F64]);
                let (lhs, rhs) = (self.val(r, t), self.val(r, t));
                let dst = self.new_val(r.of(&[Bool, Bool, Term]));
                self.live.push(dst);
                self.instrs.push(if r.below(2) == 0 { SsaInstr::CmpEq { dst, lhs, rhs } } else { SsaInstr::CmpLt { dst, lhs, rhs } });
            }
            6 | 7 => {
                let test = r.of(&[
                    TypeTest::Integer, TypeTest::Float, TypeTest::Number, TypeTest::Atom, TypeTest::Pid, TypeTest::Reference, TypeTest::Port, TypeTest::Nil, TypeTest::Binary,
                    TypeTest::Bitstring, TypeTest::List, TypeTest::NonEmptyList, TypeTest::Tuple, TypeTest::Map, TypeTest::Function, TypeTest::Boolean, TypeTest::AnyNativeRecord,
                ]);
                let args = self.vals(r, 1);
                let out = r.of(&[Bool, Term]);
                self.prim(r, PrimOp::TypeTest(test), args, &[out], false);
            }
            8 | 9 => {
                let args = self.vals(r, 2);
                let out = r.of(&[Bool, Term]);
                self.prim(r, PrimOp::Cmp(cmp), args, &[out], false);
            }
            10 => {
                let args = self.vals(r, 1);
                let op = r.of(&[
                    PrimOp::TestArity(0), PrimOp::TestArity(3), PrimOp::IsTaggedTuple { arity: 0, tag_atom: atom }, PrimOp::IsTaggedTuple { arity: 2, tag_atom: atom },
                    PrimOp::IsNativeRecord(name), PrimOp::IsRecordAccessible(RecordScope::External), PrimOp::IsRecordAccessible(RecordScope::Module { mod_atom: atom }),
                ]);
                let out = r.of(&[Bool, Term]);
                self.prim(r, op, args, &[out], false);
            }
            11 => {
                let args = self.vals(r, 2);
                self.prim(r, PrimOp::IsFunctionArity, args, &[Bool], false);
            }
            12 => {
                let args = self.vals(r, 1 + wide);
                let out = r.of(&[Bool, Term]);
                self.prim(r, PrimOp::HasMapFields, args, &[out], false);
            }
            13 => {
                let elems = self.vals(r, wide);
                let dst = self.new_val(Term);
                self.live.push(dst);
                self.instrs.push(SsaInstr::MakeTuple { dst, elems, stack_alloc: false });
            }
            14 => {
                let (head, tail) = (self.val(r, Term), self.val(r, Term));
                let dst = self.new_val(Term);
                self.live.push(dst);
                self.instrs.push(r.of(&[SsaInstr::MakeCons { dst, head, tail }, SsaInstr::ConsHead { dst, list: head }, SsaInstr::ConsTail { dst, list: head }, SsaInstr::TupleGet { dst, tuple: head, idx: 2 }]));
            }
            15 => {
                let args = self.vals(r, 2);
                self.prim(r, PrimOp::TupleSetElement { idx: 1 }, args, &[Term], false);
            }
            16 => {
                let args = self.vals(r, 1 + wide);
                let idxs = (0..wide as u32).collect();
                self.prim(r, PrimOp::UpdateRecord { size: wide as u32 + 1, idxs, inplace: atom % 2 == 0 }, args, &[Term], true);
            }
            17 => {
                let args = self.vals(r, 1 + wide);
                self.prim(r, PrimOp::MapGetElements, args, &vec![Term; wide], true);
            }
            18 => {
                let args = self.vals(r, 1 + 2 * wide);
                let op = r.of(&[PrimOp::MapPutAssoc, PrimOp::MapPutExact]);
                self.prim(r, op, args, &[Term], true);
            }
            19 => {
                let create = r.below(2) == 0;
                let args = self.vals(r, wide + usize::from(!create));
                let record = r.of(&[RecordRef::Any, RecordRef::Local(name), RecordRef::External(name)]);
                self.prim(r, PrimOp::PutRecord { record, create, keys }, args, &[Term], true);
            }
            20 => {
                let args = self.vals(r, 1);
                self.prim(r, PrimOp::GetRecordElements { keys }, args, &vec![Term; wide], true);
            }
            21 => {
                let args = self.vals(r, 1);
                self.prim(r, PrimOp::GetRecordField { record: RecordRef::Local(name), field: atom }, args, &[Term], true);
            }
            22..=24 => {
                let a = self.val(r, Term);
                let (x, y) = (self.val(r, F64), self.val(r, F64));
                let n = self.val(r, I64);
                let bin = r.of(&[FloatOp::Add, FloatOp::Sub, FloatOp::Mul, FloatOp::Div]);
                let trunc = PrimOp::FloatTrunc { mod_atom: atom, fun_atom: atom2 };
                match r.below(9) {
                    0 => self.prim(r, PrimOp::FloatFromTerm, vec![a], &[F64], true),
                    1 => self.prim(r, PrimOp::FloatUnbox, vec![a], &[F64], false),
                    2 => self.prim(r, PrimOp::FloatBox, vec![x], &[Term], false),
                    3 => self.prim(r, PrimOp::FloatArith(bin), vec![x, y], &[F64], true),
                    4 => self.prim(r, PrimOp::FloatArith(FloatOp::Neg), vec![x], &[F64], true),
                    5 => self.prim(r, PrimOp::FloatArith(FloatOp::Sqrt), vec![x], &[F64], true),
                    6 => self.prim(r, trunc, vec![x], &[Term], false),
                    7 => {
                        let c = r.of(&[CmpOp::Lt, CmpOp::Ge]);
                        let out = r.of(&[Bool, Term]);
                        self.prim(r, PrimOp::FloatCmp(c), vec![x, y], &[out], false)
                    }
                    _ => {
                        let dst = self.new_val(Term);
                        self.live.push(dst);
                        self.instrs.push(SsaInstr::BoxI64 { dst, src: n });
                    }
                }
            }
            25 => {
                let (a, b) = (self.val(r, I64), self.val(r, I64));
                let (op, args) = r.of(&[
                    (IntBitOp::Band, vec![a, b]), (IntBitOp::Bor, vec![a, b]), (IntBitOp::Bxor, vec![a, b]), (IntBitOp::Bnot, vec![a]), (IntBitOp::Shl(3), vec![a]), (IntBitOp::Sar(9), vec![a]),
                ]);
                self.prim(r, PrimOp::IntBitOp(op), args, &[I64], false);
            }
            26..=28 => {
                let bif = r.of(&[
                    InlineBif::Element, InlineBif::TupleSize, InlineBif::Hd, InlineBif::Tl, InlineBif::ByteSize, InlineBif::BitSize, InlineBif::MathSqrt, InlineBif::Trunc, InlineBif::Rem,
                    InlineBif::Div, InlineBif::Band, InlineBif::Bor, InlineBif::Bxor, InlineBif::Bsl, InlineBif::Bsr, InlineBif::Bnot,
                ]);
                let two = matches!(bif, InlineBif::Element | InlineBif::Rem | InlineBif::Div | InlineBif::Band | InlineBif::Bor | InlineBif::Bxor | InlineBif::Bsl | InlineBif::Bsr);
                let args = self.vals(r, 1 + usize::from(two));
                self.prim(r, PrimOp::Bif { bif, mod_atom: atom, fun_atom: atom2 }, args, &[Term], true);
            }
            29 | 30 => {
                let bin = self.val(r, Term);
                self.prim(r, PrimOp::BsStartMatch, vec![bin], &[Term], true);
                let ctx = *self.live.last().unwrap();
                let size = self.val(r, Term);
                let sized = matches!(kind, BsKind::Integer | BsKind::Float | BsKind::Binary);
                let args = if sized { vec![ctx, size] } else { vec![ctx] };
                match r.below(6) {
                    0 | 1 => self.prim(r, PrimOp::BsGet { kind, unit: 8, flags }, args, &[Term], true),
                    2 => self.prim(r, PrimOp::BsSkip { kind, unit: 1, flags }, args, &[], true),
                    3 => {
                        let (bits, value) = r.of(&[(8, 65), (16, 300), (3, 5), (64, u64::MAX)]);
                        self.prim(r, PrimOp::BsEqual { bits, value }, vec![ctx], &[Bool], false)
                    }
                    4 => self.prim(r, PrimOp::BsGetTail, vec![ctx], &[Term], false),
                    _ => {
                        let op = r.of(&[
                            PrimOp::BsTestTail { bits: 0 }, PrimOp::BsTestUnit { unit: 8 }, PrimOp::BsEnsureAtLeast { bits: 16, unit: 8 }, PrimOp::BsEnsureExactly { bits: 24 },
                            PrimOp::BsMatchString { bits: 16, bytes: vec![1, 2] },
                        ]);
                        self.prim(r, op, vec![ctx], &[Bool], false)
                    }
                }
            }
            31 => {
                let args = self.vals(r, 2);
                let segments = vec![BsSegment { kind, unit: 8, flags, bytes: Vec::new() }, BsSegment { kind: BsKind::String, unit: 8, flags: 0, bytes: vec![1, 2, 3] }];
                self.prim(r, PrimOp::BsCreateBin { unit: 1, segments }, args, &[Term], true);
            }
            32 => {
                let callee = r.below(self.funcs.len());
                let args = self.vals(r, self.funcs[callee]);
                let dst = self.new_val(Term);
                self.live.push(dst);
                self.instrs.push(SsaInstr::CallDirect { dsts: vec![dst], callee: FuncId(callee as u32), args, exc: over });
            }
            33 => {
                let callee = r.below(self.funcs.len());
                let free = r.below(self.funcs[callee] + 1);
                let free = self.vals(r, free);
                let dst = self.new_val(Term);
                self.live.push(dst);
                self.instrs.push(SsaInstr::MakeFun { dst, callee: FuncId(callee as u32), free });
            }
            34 => {
                let (a, b) = (self.val(r, Term), self.val(r, Term));
                let n = r.below(8);
                let args = self.vals(r, n);
                let dst = self.new_val(Term);
                self.live.push(dst);
                self.instrs.push(r.of(&[
                    SsaInstr::CallFun { dst, fun_val: a, args: args.clone(), exc: over },
                    SsaInstr::CallApply { dst, mod_val: a, fun_val: b, args: args.clone(), exc: over },
                    SsaInstr::CallBif { dst, mod_atom: atom, fun_atom: atom2, args, exc: over },
                    SsaInstr::Send { dst, pid: a, msg: b, move_unique: false },
                ]));
            }
            35 => {
                let (dst, has_msg) = (self.new_val(Term), self.new_val(Bool));
                self.live.extend([dst, has_msg]);
                self.instrs.push(SsaInstr::RecvPeek { dst, has_msg });
                self.instrs.push(r.of(&[SsaInstr::RecvRemove, SsaInstr::RecvWait { timeout: None, timeout_bb: None }, SsaInstr::RecvWait { timeout: Some(dst), timeout_bb: Some(self.fail) }]));
            }
            36 => {
                let args = self.vals(r, 3);
                let (op, n, results) = r.of(&[
                    (PrimOp::GetException, 0, vec![Term; 3]), (PrimOp::CatchValue, 0, vec![Term]), (PrimOp::BuildStacktrace, 1, vec![Term]), (PrimOp::RawRaise, 3, vec![Term]),
                    (PrimOp::ReRaise, 2, vec![]), (PrimOp::Raise { class: 1 }, 1, vec![]), (PrimOp::CheckTimeout, 1, vec![]), (PrimOp::RecvNext, 0, vec![]), (PrimOp::RecvTimeout, 0, vec![]),
                    (PrimOp::RecvMarkerReserve, 0, vec![Term]), (PrimOp::RecvMarkerBind, 2, vec![]), (PrimOp::RecvMarkerUse, 1, vec![]), (PrimOp::RecvMarkerClear, 1, vec![]),
                    (PrimOp::BsInitWritable, 1, vec![Term]), (PrimOp::NifStart, 3, vec![Bool]),
                ]);
                self.prim(r, op, args[..n].to_vec(), &results, true);
            }
            37 => self.instrs.push(r.of(&[SsaInstr::RedsCheck { cost: 1 }, SsaInstr::Line { line: 7 }, SsaInstr::HeapCheck { words: 9 }])),
            _ => {
                let t = r.of(&[Term, I64, F64, Bool]);
                self.val(r, t);
            }
        }
    }

    fn term(&mut self, r: &mut Random, to: BlockId) -> SsaTerm {
        let v = self.val(r, ValType::Term);
        match r.below(9) {
            0..=2 => {
                let cond = self.val(r, ValType::Bool);
                SsaTerm::Branch { cond, then_bb: to, then_args: vec![v], else_bb: self.fail, else_args: Vec::new() }
            }
            3 | 4 => {
                let kind = r.of(&[SwitchKind::Exact, SwitchKind::Exact, SwitchKind::TupleArity]);
                let (n, step) = r.of(&[(1, 1), (3, 1), (9, 1), (6, 1000), (4, -70_000_000_000)]);
                let atoms = kind == SwitchKind::Exact && r.below(2) == 0;
                let cases = (0..n)
                    .map(|i| SwitchCase {
                        key: if atoms { SwitchKey::Atom(i as u32 % self.atoms as u32) } else { SwitchKey::Small(i * step) },
                        target: self.fail,
                        args: Vec::new(),
                    })
                    .collect();
                SsaTerm::Switch { val: v, kind, cases, default: to, default_args: vec![v] }
            }
            5 => SsaTerm::Jump { target: to, args: vec![v] },
            6 => {
                let callee = r.below(self.funcs.len());
                let args = self.vals(r, self.funcs[callee]);
                SsaTerm::TailCallDirect { callee: FuncId(callee as u32), args }
            }
            7 => {
                let n = r.below(7);
                let args = self.vals(r, n);
                let (mod_atom, fun_atom) = (r.below(self.atoms) as u32, r.below(self.atoms) as u32);
                r.of(&[
                    SsaTerm::TailCallFun { fun_val: v, args: args.clone() },
                    SsaTerm::TailCallApply { mod_val: v, fun_val: v, args: args.clone() },
                    SsaTerm::TailCallBif { mod_atom, fun_atom, args },
                    SsaTerm::Raise { class: 1, reason: v },
                    SsaTerm::Unreachable,
                ])
            }
            _ => SsaTerm::Return(vec![v]),
        }
    }
}

/// `p` with the body of one function replaced: four blocks of ops the lifter does not give, or not together.
pub fn ssa(p: &SsaProgram, seed: u64) -> SsaProgram {
    let mut r = Random::new(seed);
    let mut p = p.clone();
    if p.functions.is_empty() || p.atom_table.is_empty() {
        return p;
    }
    let at = r.below(p.functions.len());
    let funcs = p.functions.iter().map(|f| f.param_types.len()).collect();
    let f = &mut p.functions[at];
    let types = f.param_types.clone();
    let params: Vec<ValId> = (0..types.len() as u32).map(ValId).collect();
    let mut b = Body { types, live: params.clone(), instrs: Vec::new(), atoms: p.atom_table.len(), funcs, literals: p.literals.len(), fail: BlockId(3) };
    let mut blocks = Vec::new();
    for id in 0..4 {
        let entry = b.live.clone();
        let mut block_params = if id == 0 { params.clone() } else { Vec::new() };
        if id == 1 || id == 2 {
            block_params.push(b.new_val(ValType::Term));
            b.live.push(block_params[0]);
        }
        if id == 3 {
            b.live = params.clone();
        }
        if id == 0 && seed % 4 == 3 {
            // Enough for the selector's form for large cold functions (`COMPACT_COLD_MIN_INSTRS`).
            b.instrs.extend((0..64).map(|line| SsaInstr::Line { line }));
        }
        for _ in 0..1 + r.below(if id == 0 { 6 } else { 3 }) {
            b.op(&mut r);
        }
        // Block 2 goes back to block 1 or itself; the failure block, which any op reaches, returns.
        let to = BlockId([1, 2, 1 + r.below(2) as u32, 3][id as usize]);
        let term = if id == 3 { SsaTerm::Return(vec![b.val(&mut r, ValType::Term)]) } else { b.term(&mut r, to) };
        blocks.push(SsaBlock { id: BlockId(id), params: block_params, instrs: std::mem::take(&mut b.instrs), term });
        // What a block defines, the blocks after it may use: 0 dominates 1, and 1 dominates 2.
        if id == 3 {
            b.live = entry;
        }
    }
    f.blocks = blocks;
    f.val_types = b.types;
    if seed % 5 == 0 {
        // a value used where it may not be, or a block made twice
        let b = r.below(4);
        let n = f.val_types.len();
        match r.below(3) {
            0 => f.blocks[b].term = SsaTerm::Return(vec![ValId(r.below(n + 1) as u32)]),
            1 => f.blocks[b].instrs.insert(0, SsaInstr::BoxI64 { dst: ValId(r.below(n) as u32), src: ValId(r.below(n) as u32) }),
            _ => f.blocks[b].term = SsaTerm::Jump { target: BlockId(r.below(5) as u32), args: Vec::new() },
        }
    }
    p
}

/// `p` with more nodes in its literal pool, among them maps with a key twice.
pub fn pool(p: &SsaProgram, seed: u64) -> SsaProgram {
    let mut r = Random::new(seed);
    let mut p = p.clone();
    let big = |negative: bool, n: u8| LitNode::BigInt { negative, magnitude_le: vec![n; 9] };
    for _ in 0..2 + r.below(8) {
        let n = p.literals.len();
        let some = |r: &mut Random| r.below(n) as u32;
        let node = match r.below(if n == 0 { 4 } else { 11 }) {
            0 => big(r.below(2) == 0, 1 + r.below(2) as u8),
            1 => LitNode::FloatBits(r.of(&[0, 1 << 63, 1.5f64.to_bits()])),
            2 => LitNode::Binary { bytes: vec![1, 2, r.below(2) as u8], bit_size: r.of(&[24, 24, 17, 25]) },
            3 => LitNode::ExternalFun { mod_atom: 0, fun_atom: r.below(2) as u32, arity: r.below(2) as u32 },
            9 => LitNode::Atom(r.below(p.atom_table.len()) as u32),
            10 => LitNode::Small(r.below(3) as i64),
            4 => LitNode::Cons { head: some(&mut r), tail: some(&mut r) },
            5 => LitNode::Tuple((0..r.below(4)).map(|_| some(&mut r)).collect()),
            _ => {
                let keys: Vec<u32> = (0..2 + r.below(3)).map(|_| some(&mut r)).collect();
                LitNode::Map { values: keys.clone(), keys }
            }
        };
        p.literals.push(node);
    }
    p
}

/// `p` with every function's body made of what the strict linear check follows: constants, closures, reduction checks and tail
/// calls, with up to twenty parameters, and with the admitted builtins' names in the atom table.
pub fn small_ssa(p: &SsaProgram, seed: u64) -> SsaProgram {
    let mut r = Random::new(seed);
    let mut p = p.clone();
    let mut atom = |name: &str| {
        p.atom_table.iter().position(|a| a == name).unwrap_or_else(|| {
            p.atom_table.push(name.into());
            p.atom_table.len() - 1
        }) as u32
    };
    let erlang = atom("erlang");
    let bifs: Vec<(u32, usize)> =
        [("display", 1), ("halt", 2), ("load_nif", 2), ("nif_error", 1), ("exit", 1), ("monotonic_time", 1), ("get_module_info", 1), ("length", 1)].map(|(f, n)| (atom(f), n)).to_vec();
    p.exports = Vec::new();
    p.on_load = Vec::new();
    let arities: Vec<usize> = p.functions.iter().map(|_| r.of(&[0, 1, 2, 3, 5, 7, 12, 17, 20, 40])).collect();
    // A long run of literals, each used far from where it is made (`lower_rt::literal_placement`).
    let long_one = seed % 8 == 1 && !p.literals.is_empty();
    // One run of blocks, all reached, and only forms the strict check has: what it accepts, for the checks after it.
    let plain = seed % 4 == 2;
    for (at, f) in p.functions.iter_mut().enumerate() {
        let n = arities[at];
        let long = long_one && at == 0;
        let mut b = Body {
            types: vec![ValType::Term; n], live: (0..n as u32).map(ValId).collect(), instrs: Vec::new(), atoms: p.atom_table.len(), funcs: arities.clone(),
            literals: p.literals.len(), fail: BlockId(0),
        };
        let blocks = if long { 36 } else { 1 + r.below(4) };
        // How many parameters the blocks after the first have: at times more than fit the registers, which makes a large frame.
        let wide = if long { 1 } else if plain { 30 } else { r.of(&[1, 1, 1, 24]) };
        let back = !plain && r.below(3) == 0;
        let mut out = Vec::new();
        for id in 0..blocks {
            let mut params: Vec<ValId> = if id == 0 { b.live.clone() } else { Vec::new() };
            if id > 0 {
                params.extend((0..id % 3 * wide).map(|_| b.new_val(ValType::Term)));
                b.live.extend(&params);
            }
            if id == 0 || back {
                b.instrs.push(SsaInstr::RedsCheck { cost: r.of(&[1, 1, 1, 2, 4000]) });
            }
            if long && id == 0 {
                for _ in 0..70 {
                    let dst = b.new_val(ValType::Term);
                    b.live.push(dst);
                    b.instrs.push(SsaInstr::ConstLiteral { dst, lit: r.below(b.literals) as u32 });
                }
            }
            for _ in 0..r.below(5) {
                match r.below(9) {
                    0 if id > 1 && !plain => {
                        let callee = r.below(b.funcs.len());
                        let free = r.below(b.funcs[callee] + 1);
                        let free = b.vals(&mut r, free.min(17));
                        let dst = b.new_val(ValType::Term);
                        b.live.push(dst);
                        b.instrs.push(SsaInstr::MakeFun { dst, callee: FuncId(callee as u32), free });
                    }
                    1 | 2 => b.instrs.push(SsaInstr::Line { line: 3 }),
                    3 => b.instrs.push(SsaInstr::RedsCheck { cost: 1 }),
                    _ => {
                        b.val(&mut r, ValType::Term);
                    }
                }
            }
            let v = b.val(&mut r, ValType::Term);
            let term = match r.below(9) {
                0 | 1 | 8 if !((long || plain) && id + 1 < blocks) && (id + 1 < blocks || back) => {
                    let target = if back && r.below(2) == 0 { r.below(id + 1) } else { (id + 1).min(blocks - 1) };
                    let args = b.vals(&mut r, if target == 0 { n } else { target % 3 * wide });
                    SsaTerm::Jump { target: BlockId(target as u32), args }
                }
                _ if (long || plain) && id + 1 < blocks => {
                    let k = (id + 1) % 3 * wide;
                    SsaTerm::Jump { target: BlockId(id as u32 + 1), args: b.vals(&mut r, k) }
                }
                2 => {
                    let (fun_atom, k) = r.of(&bifs);
                    SsaTerm::TailCallBif { mod_atom: erlang, fun_atom, args: b.vals(&mut r, k) }
                }
                3 if id > 0 && !plain => {
                    let k = r.below(8);
                    SsaTerm::TailCallFun { fun_val: v, args: b.vals(&mut r, k) }
                }
                4 | 5 if !plain => {
                    let callee = if r.below(3) == 0 { at } else { r.below(b.funcs.len()) };
                    SsaTerm::TailCallDirect { callee: FuncId(callee as u32), args: b.vals(&mut r, b.funcs[callee]) }
                }
                6 => SsaTerm::Raise { class: if plain { 1 } else { r.of(&[0, 1, 2]) }, reason: v },
                _ => SsaTerm::Return(vec![v]),
            };
            out.push(SsaBlock { id: BlockId(id as u32), params, instrs: std::mem::take(&mut b.instrs), term });
        }
        f.arity = n as u16;
        f.param_types = vec![ValType::Term; n];
        f.ret_types = vec![ValType::Term];
        f.blocks = out;
        f.val_types = b.types;
    }
    p
}

/// `p` with one function's code no longer what the lowering gives: an instruction twice, taken out or moved, a value's type
/// changed, or a root added, dropped or of the other kind.
pub fn low(p: &LowProgram, seed: u64) -> LowProgram {
    let mut r = Random::new(seed);
    let mut p = p.clone();
    if p.functions.is_empty() {
        return p;
    }
    let at = r.below(p.functions.len());
    let f = &mut p.functions[at];
    let b = r.below(f.ssa.blocks.len());
    let instrs = &mut f.ssa.blocks[b].instrs;
    let k = r.below(instrs.len());
    match r.below(6) {
        0 | 1 if !instrs.is_empty() => {
            let again = instrs[k].clone();
            instrs.insert(k, again);
        }
        2 if !instrs.is_empty() => {
            instrs.remove(k);
        }
        3 if instrs.len() > 1 => instrs.swap(0, k),
        4 if !f.ssa.val_types.is_empty() => {
            let v = r.below(f.ssa.val_types.len());
            f.ssa.val_types[v] = r.of(&[ValType::I64, ValType::Bool, ValType::RawHeapPtr]);
        }
        _ if !f.safepoints.is_empty() => {
            let s = r.below(f.safepoints.len());
            let roots = &mut f.safepoints[s].roots;
            if roots.is_empty() || r.below(2) == 0 {
                roots.push((ValId(0), GcRootKind::TaggedTerm));
            } else {
                roots.pop();
            }
        }
        _ => {}
    }
    p
}

fn arg(r: &mut Random, m: &BeamModule, deep: bool) -> BeamArg {
    let reg = r.of(&[0, 1, 2, 5, 15, 16, 1023, 1024, 5000]);
    match r.below(if deep { 14 } else { 12 }) {
        0 => BeamArg::XReg(reg),
        1 => BeamArg::YReg(r.below(4) as u32),
        2 => BeamArg::Atom(r.below(m.atoms.len()) as u32),
        3 => BeamArg::Nil,
        4 => BeamArg::LiteralInt(r.of(&[0, 1, -1, 1 << 40, i64::MAX])),
        5 => BeamArg::Label(r.below(m.label_count as usize) as u32),
        6 => BeamArg::LiteralRef(r.below(m.literals.len()) as u32),
        7 | 8 => BeamArg::Unsigned(r.of(&[0, 1, 2, 3, 255, 256, 1 << 33])),
        9 => BeamArg::TypedReg { reg, is_y: r.below(2) == 0, type_idx: 0 },
        10 => BeamArg::BigInt(vec![1, 2, 3, 4, 5, 6, 7, 8, 9]),
        11 => r.of(&[BeamArg::FloatBits(1), BeamArg::Char(65), BeamArg::FReg(1), BeamArg::AllocList(vec![(0, 2), (1, 1), (2, 1)])]),
        _ => BeamArg::List((0..r.below(5)).map(|_| arg(r, m, false)).collect()),
    }
}

/// `p` with an operand, an instruction or a table row changed to one the loader's decoder may also give.
pub fn beam(p: &BeamProgram, seed: u64) -> BeamProgram {
    let mut r = Random::new(seed);
    let mut p = p.clone();
    let at = r.below(p.modules.len());
    let old = p.modules[at].clone();
    let m = &mut p.modules[at];
    for _ in 0..1 + r.below(2) {
        let i = r.below(m.code.len());
        match r.below(8) {
            0..=2 if !m.code[i].args.is_empty() => {
                let k = r.below(m.code[i].args.len());
                m.code[i].args[k] = arg(&mut r, &old, true);
            }
            3 | 4 => {
                let opcode = r.of(&[1, 2, 3, 4, 5, 6, 12, 13, 16, 18, 19, 43, 61, 64, 75, 78, 153, 162, 169, 171, 172, 178]);
                let args = (0..r.below(5)).map(|_| arg(&mut r, &old, true)).collect();
                m.code.insert(i, BeamInstr { opcode, args });
            }
            5 => {
                // the instructions with a list or a closure operand, and the ones OTP no longer writes
                let x = BeamArg::XReg(0);
                let list = BeamArg::List((0..r.below(4)).map(|_| arg(&mut r, &old, false)).collect());
                let (opcode, args) = r.of(&[
                    (171, vec![BeamArg::Unsigned(0), x.clone(), list.clone()]), (172, vec![list.clone()]), (172, vec![BeamArg::List(vec![BeamArg::YReg(0)])]), (59, vec![x.clone(), BeamArg::Label(1), list.clone()]),
                    (60, vec![x.clone(), BeamArg::Label(1), list.clone()]), (182, vec![BeamArg::Label(0), x.clone(), list]),
                    (178, vec![BeamArg::Unsigned(0), BeamArg::Unsigned(1), x]), (14, vec![BeamArg::Unsigned(2), BeamArg::Unsigned(0)]),
                    (15, vec![BeamArg::Unsigned(2), BeamArg::Unsigned(3), BeamArg::Unsigned(0)]),
                ]);
                m.code.insert(i, BeamInstr { opcode, args });
            }
            6 if !m.exports.is_empty() => {
                let k = r.below(m.exports.len());
                m.exports[k].arity = r.of(&[0, 255, 256, 300]);
            }
            7 if !m.imports.is_empty() => {
                let k = r.below(m.imports.len());
                m.imports[k].arity = r.of(&[0, 2, 256, 300]);
            }
            _ if m.code.len() > 1 => {
                m.code.remove(i);
            }
            _ => {}
        }
    }
    p
}

/// `p` with its first `select_val` changed in one place, for what `ssa::program::select_val_narrow` and `select_pairs_narrow` ask: each
/// by the condition it breaks, and `key_unsigned`, `subject_y`, `subject_typed` and `subject_typed_y`, which break none.
pub fn odd_selects(p: &BeamProgram) -> Vec<(String, BeamProgram)> {
    let places = p.modules.iter().enumerate().flat_map(|(m, x)| (0..x.code.len()).map(move |i| (m, i)));
    let Some((m, i)) = places.into_iter().find(|(m, i)| p.modules[*m].code[*i].opcode == 59) else { return Vec::new() };
    let with = |what: &str, change: &dyn Fn(&mut Vec<BeamArg>)| {
        let mut p = p.clone();
        change(&mut p.modules[m].code[i].args);
        (what.to_string(), p)
    };
    let list = |what: &str, change: &dyn Fn(&mut Vec<BeamArg>)| {
        with(what, &|args| match &mut args[2] {
            BeamArg::List(items) => change(items),
            other => panic!("select_val with {other:?}"),
        })
    };
    vec![
        list("key_unsigned", &|l| l[2] = BeamArg::Unsigned((1 << 59) - 1)),
        list("key_unsigned_wide", &|l| l[2] = BeamArg::Unsigned(1 << 59)),
        list("key_int_wide", &|l| l[2] = BeamArg::LiteralInt(1 << 59)),
        list("key_literal", &|l| l[2] = BeamArg::LiteralRef(0)),
        list("label_zero", &|l| l[3] = BeamArg::Label(0)),
        list("label_kind", &|l| l[3] = BeamArg::Atom(1)),
        list("no_pair", &|l| l.truncate(0)),
        list("one_pair", &|l| l.truncate(2)),
        list("odd_items", &|l| l.truncate(5)),
        with("fail_zero", &|args| args[1] = BeamArg::Label(0)),
        with("subject_y", &|args| args[0] = BeamArg::YReg(0)),
        with("subject_typed", &|args| args[0] = BeamArg::TypedReg { reg: 0, is_y: false, type_idx: 0 }),
        with("subject_typed_y", &|args| args[0] = BeamArg::TypedReg { reg: 0, is_y: true, type_idx: 0 }),
        with("subject_constant", &|args| args[0] = BeamArg::Atom(1)),
        with("no_list", &|args| args[2] = BeamArg::Atom(1)),
        with("two_operands", &|args| args.truncate(2)),
    ]
}

/// zlib streams of every kind of block, each also with bytes changed or cut off, and how long an answer may be.
pub fn streams() -> Vec<(Vec<u8>, usize)> {
    use std::io::Write;
    let mut r = Random::new(7);
    let noise: Vec<u8> = (0..700).map(|_| r.below(256) as u8).collect();
    let words: Vec<u8> = (0..400).flat_map(|_| r.of(&[&b"alpha "[..], b"beta ", b"gamma,", b"\0\0\0\0\0\0\0\0", b"x"]).to_vec()).collect();
    let mut out = Vec::new();
    for text in [&b""[..], b"a", b"hello, hello, hello", &[0; 1500], &noise, &words] {
        for level in [0, 1, 6, 9] {
            let mut z = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::new(level));
            z.write_all(text).unwrap();
            let z = z.finish().unwrap();
            for most in [text.len(), text.len() + 1, text.len() / 2] {
                out.push((z.clone(), most));
            }
            for _ in 0..12 {
                let mut bad = z.clone();
                let i = r.below(bad.len().min(120));
                match r.below(4) {
                    0 => bad.truncate(i),
                    1 => bad.push(0),
                    _ => bad[i] ^= 1 << r.below(8),
                }
                out.push((bad, text.len() + 300));
            }
        }
    }
    out
}

/// `w` with one step of another kind, length or place; seed 0 changes nothing. `STEP_SITES` is left out: its rule is an encoder function Lean only declares.
pub fn witness(w: &EncodeWitness, seed: u64) -> EncodeWitness {
    let mut r = Random::new(seed);
    let mut w = w.clone();
    let of: Vec<usize> = (0..w.steps.len()).filter(|f| !w.steps[*f].is_empty()).collect();
    if of.is_empty() || seed == 0 {
        return w;
    }
    let steps = &mut w.steps[r.of(&of)];
    let k = r.below(steps.len());
    match r.below(6) {
        0 | 1 => steps[k].kind = r.of(&[verify::STEP_OP, verify::STEP_PRIM, verify::STEP_TABLE, verify::STEP_RT, verify::STEP_GROW, verify::STEP_GROW_CALL, 77]),
        2 | 3 => {
            steps[k].out = r.of(&[verify::OUT_CALL_FIRST, verify::OUT_CALL_NEXT, verify::OUT_TAIL_FIRST, verify::OUT_TAIL_NEXT]);
            steps[k].aux ^= r.of(&[0, 1, 16]);
        }
        4 => steps[k].count = r.of(&[0, 2, 3]),
        _ => {
            steps.remove(k);
        }
    }
    w
}

/// `p` with its line table packed as `beamc-driver`'s `obj_pcln.rs` packs it, which it does only to tables of over 128 KB: the
/// rows and the functions delta coded, then every array deflated. `None` where `p` has no program descriptor or no paged
/// line table.
pub fn packed_lines(p: &CompiledProgram) -> Option<CompiledProgram> {
    use beamc_core::abi_names::tables::{COMPACT_PCLN, PACKED_PCLN, PAGED_PCLN, PCLN_BLOCK_BYTES, PCLN_DELTA_BLOCK, PCLN_LINE_BITS, PCLN_LINE_MASK, PCLN_PC_MASK, PROGRAM_DESC_FLAG_MASK, PROGRAM_DESC_MAGIC_DELTA_PCLN};
    use std::io::Write;
    let word = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    let leb = |mut v: u32, out: &mut Vec<u8>| {
        while v >= 128 {
            out.push(v as u8 | 128);
            v >>= 7;
        }
        out.push(v as u8);
    };
    let mut p = p.clone();
    let at = p.symbols.iter().position(|s| s.name == beamc_core::abi::SYM_PCLN_TABLE)?;
    let desc = p.symbols.iter().find(|s| s.name == beamc_core::abi_names::PROGRAM_DESC_SYMBOL)?.offset as usize;
    let (start, size) = (p.symbols[at].offset as usize, p.symbols[at].size as usize);
    let t = p.rodata[start..start + size].to_vec();
    let flags = COMPACT_PCLN | PAGED_PCLN;
    if word(&t, 4) & flags != flags {
        return None;
    }
    let (count, functions, parents, pages) = (word(&t, 0), word(&t, 8), word(&t, 12), word(&t, 16));
    let lengths = [4 * (pages + 1), 4 * count, 16 * functions, 8 * parents].map(|n| n as usize);
    if lengths.iter().any(|n| *n > PCLN_BLOCK_BYTES) {
        return None;
    }
    let (mut blocks, mut payload, mut from) = (Vec::new(), Vec::new(), 20);
    for (a, len) in lengths.into_iter().enumerate().filter(|(_, len)| *len > 0) {
        let raw = &t[from..from + len];
        from += len;
        let mut coded = Vec::new();
        if a == 1 {
            let mut previous = 0;
            for row in raw.chunks(4) {
                let pc = word(row, 0) >> PCLN_LINE_BITS;
                leb(pc.wrapping_sub(previous) & PCLN_PC_MASK, &mut coded);
                previous = pc;
            }
            raw.chunks(4).for_each(|row| leb(word(row, 0) & PCLN_LINE_MASK, &mut coded));
        } else if a == 2 {
            for column in [0, 4, 8, 12] {
                let mut previous = 0;
                for row in raw.chunks(16) {
                    let value = word(row, column);
                    let delta = value.wrapping_sub(previous);
                    previous = value;
                    leb(if column == 12 { value } else { (delta << 1) ^ ((delta as i32 >> 31) as u32) }, &mut coded);
                }
            }
        } else {
            coded.extend(raw);
        }
        let mut z = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::new(6));
        z.write_all(&coded).ok()?;
        let coded = z.finish().ok()?;
        let flag = if a == 1 || a == 2 { PCLN_DELTA_BLOCK } else { 0 };
        blocks.extend([payload.len() as u32, coded.len() as u32 | flag, if a >= 2 { word(raw, 0) } else { 0 }]);
        payload.extend(coded);
    }
    let owners = verify::objtab::owner_runs(&p.pcln);
    let modules = &t[from..];
    let mut head = vec![count, PACKED_PCLN | (modules.len() / 4) as u32, 0, payload.len() as u32, pages, functions, parents, owners.len() as u32];
    head.extend(modules.chunks(4).map(|m| word(m, 0)));
    head.extend(owners.iter().flat_map(|o| [o.0, o.1]));
    head.extend(blocks);
    head[2] = 4 * head.len() as u32;
    p.rodata.resize(p.rodata.len().next_multiple_of(8), 0);
    p.symbols[at].offset = p.rodata.len() as _;
    p.rodata.extend(head.iter().flat_map(|w| w.to_le_bytes()));
    p.rodata.extend(payload);
    p.symbols[at].size = (p.rodata.len() - p.symbols[at].offset as usize) as _;
    let features = u64::from_le_bytes(p.relro[desc..desc + 8].try_into().unwrap()) & PROGRAM_DESC_FLAG_MASK;
    p.relro[desc..desc + 8].copy_from_slice(&(PROGRAM_DESC_MAGIC_DELTA_PCLN | features).to_le_bytes());
    Some(p)
}

/// `w` with one step that `verify_encoded_layout_certified` refuses before any rule sees it, for each reason stage-guarded.tsv gives.
pub fn refused_steps(m: &PhysMachProgram, w: &EncodeWitness) -> Vec<(&'static str, EncodeWitness)> {
    let with = |what, at: &dyn Fn(&MachOp) -> bool, change: &dyn Fn(&mut verify::Step)| {
        let mut w = w.clone();
        let (f, k) = (0..w.steps.len()).find_map(|f| Some((f, w.steps[f].iter().position(|s| at(&m.functions[f].ops[s.first as usize]))?)))?;
        change(&mut w.steps[f][k]);
        Some((what, w))
    };
    [
        with("sites", &|_| true, &|s| s.kind = verify::STEP_SITES),
        with("table", &|_| true, &|s| s.kind = verify::STEP_TABLE),
        with("outlined", &|_| true, &|s| s.out = verify::OUT_CALL_FIRST),
        with("jcc", &|op| matches!(op, MachOp::Jcc { .. }), &|s| s.kind = verify::STEP_RT),
    ]
    .into_iter()
    .flatten()
    .collect()
}

/// `m` with one dead op put in, at each place: ops whose registers or kind the certificate's check of register classes
/// (`cert.rs`'s `op_class_ok`) is about, for `stage-guarded.tsv`. With each the message it is to be refused with: a caller takes the first place that
/// gives it.
pub fn odd_ops(m: &PhysMachProgram) -> Vec<(&'static str, &'static str, Vec<PhysMachProgram>)> {
    let scratch = beamc_core::mach::X86_REGS.s0;
    let ops = [
        ("float", "op does not match the template", MachOp::FloatBin { op: FloatBin::Add, dst: 33, lhs: 33, rhs: 34 }),
        ("setcc", "op does not match the template", MachOp::SetCC { cond: Cond::Eq, dst: scratch }),
        // no register of x86-64, and below 32, so a general one to the check of the moves
        ("register", "register class", MachOp::MovRR { dst: scratch, src: 20 }),
    ];
    let places: Vec<(usize, usize)> = m.functions.iter().enumerate().flat_map(|(f, x)| (0..x.ops.len()).map(move |k| (f, k))).collect();
    let with = |op: &MachOp, (f, k): (usize, usize)| {
        let mut m = m.clone();
        m.functions[f].ops.insert(k, op.clone());
        m
    };
    ops.into_iter().map(|(what, why, op)| (what, why, places.iter().map(|at| with(&op, *at)).collect())).collect()
}

/// `object`, whose stack maps the driver packed compactly, with their byte stream deflated in its place: `obj_stackmap.rs` deflates
/// one only from 8 KB on. `None` where the table is not packed so.
pub fn deflated_stream(object: &[u8]) -> Option<Vec<u8>> {
    use beamc_core::abi_names::tables::{COMPACT_STACK_MAPS, COMPACT_STACK_MAP_DEFLATED, PACKED_STACK_MAPS, PACKED_STACK_MAP_WORD_PCS};
    use std::io::Write;
    let verify::objfile::Find::Found(at) = verify::objfile::locate(object, beamc_core::abi::SYM_STACKMAP_TABLE) else { return None };
    let t = &at.section[at.offset..];
    let word = |at: usize| u32::from_le_bytes(t[at..at + 4].try_into().unwrap());
    if word(4) & (COMPACT_STACK_MAPS | PACKED_STACK_MAPS) != PACKED_STACK_MAPS || word(36) & COMPACT_STACK_MAP_DEFLATED != 0 {
        return None;
    }
    let (pages, blocks, len) = (word(8) as usize, (word(12) & !PACKED_STACK_MAP_WORD_PCS) as usize, word(16) as usize);
    let stream = 40 + 4 * (pages + 1) + 8 * blocks;
    let mut z = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::new(9));
    z.write_all(&t[stream..stream + len]).ok()?;
    let z = z.finish().ok()?;
    // one chunk: its start, then its length, its place and its deflated length
    let mut blob: Vec<u8> = [1, 0, len as u32, 0, z.len() as u32].iter().flat_map(|w| w.to_le_bytes()).collect();
    blob.extend(z);
    if blob.len() > len {
        return None;
    }
    blob.resize(len, 0);
    let from = object.windows(stream + len).position(|w| *w == t[..stream + len])?;
    let mut object = object.to_vec();
    object[from + 36] |= COMPACT_STACK_MAP_DEFLATED as u8;
    object[from + stream..from + stream + len].copy_from_slice(&blob);
    Some(object)
}

/// `image` with one part changed.
pub fn image(image: &CompiledProgram, seed: u64) -> CompiledProgram {
    let mut r = Random::new(seed);
    let mut p = image.clone();
    let flip = |r: &mut Random, v: &mut Vec<u8>| {
        if !v.is_empty() {
            let i = r.below(v.len());
            v[i] ^= 1 << r.below(8);
        }
    };
    match r.below(14) {
        0..=2 => flip(&mut r, &mut p.text),
        12 if !p.relocs.is_empty() => {
            let i = r.below(p.relocs.len());
            p.relocs[i].offset = r.below(p.text.len()) as _;
        }
        13 if !p.relocs.is_empty() => {
            // one more, where the bytes are not all code
            let mut more = r.of(&p.relocs);
            p.text.extend([0; 16]);
            more.offset = p.text.len() as u32 - 12;
            p.relocs.push(more);
        }
        3 => flip(&mut r, &mut p.rodata),
        4 => flip(&mut r, &mut p.relro),
        5 if !p.relocs.is_empty() => {
            let i = r.below(p.relocs.len());
            p.relocs.remove(i);
        }
        6 if !p.relocs.is_empty() => {
            let i = r.below(p.relocs.len());
            let again = p.relocs[i].clone();
            p.relocs.insert(i, again);
        }
        7 if !p.symbols.is_empty() => {
            let i = r.below(p.symbols.len());
            p.symbols.remove(i);
        }
        8 if !p.stack_maps.is_empty() => {
            let i = r.below(p.stack_maps.len());
            p.stack_maps.remove(i);
        }
        9 if !p.pcln.is_empty() => {
            let i = r.below(p.pcln.len());
            p.pcln.remove(i);
        }
        10 if !p.funcs.is_empty() => {
            let i = r.below(p.funcs.len());
            p.funcs.remove(i);
        }
        _ => {
            p.text.pop();
        }
    }
    p
}

/// `m` changed in one place each, for one check of the cut route each. Some program of `scripts/stage-programs.txt` is refused
/// only by that check: without it the changed program is accepted (`f0` for `csr_base`, `jump_table` and `leaf_frame`,
/// `call_exc` for `bif_cmp_raw` and `exc_key`, `oracle_world_info` for the others). The certificates of `m` still fit.
pub fn odd_cuts(m: &PhysMachProgram) -> Vec<(&'static str, PhysMachProgram)> {
    let mut out = Vec::new();
    for (what, change) in [("csr_base", csr_base as fn(&mut PhysMachProgram) -> Option<()>), ("jump_table", jump_table), ("bif_cmp_raw", bif_cmp_raw), ("heap_check", heap_check), ("stub_words", stub_words), ("exc_key", exc_key), ("leaf_frame", leaf_frame)] {
        let mut p = m.clone();
        if change(&mut p).is_some() {
            out.push((what, p));
        }
    }
    out
}

/// One word read twice through a callee-saved register that still holds what the function was entered with, the difference
/// added to the result. Only a check that takes both reads for the same word accepts it (CSR-BASE,
/// `certcheck_mach::runtime_left_leaf`).
fn csr_base(m: &mut PhysMachProgram) -> Option<()> {
    let x86 = beamc_core::mach::X86_REGS;
    let base = beamc_core::mach::X86_CSR[0];
    let f = m.functions.iter_mut().find(|f| f.frame_size == 0 && f.nrets == 1 && f.ops.contains(&MachOp::Ret))?;
    let at = f.ops.iter().position(|o| *o == MachOp::Ret)?;
    f.ops.splice(at..at, [
        MachOp::Load { dst: x86.s0, base, off: 8 },
        MachOp::Load { dst: x86.s1, base, off: 8 },
        MachOp::AluRR { op: AluOp::Sub, dst: x86.s0, src: x86.s1 },
        MachOp::AluRR { op: AluOp::Add, dst: 0, src: x86.s0 },
    ]);
    Some(())
}

/// A jump table nothing dispatches through (MACHEV-JUMP-TABLE, reason 116 of `cert::cut_shape_why`).
fn jump_table(m: &mut PhysMachProgram) -> Option<()> {
    m.functions.first_mut()?.jump_tables.push(beamc_core::mach::JumpTable::dense(0, vec![0]));
    Some(())
}

/// A term comparison of a word that is no term, its result unused (CMP-OPERANDS, `certcheck_mach::cmp_operands_ok`).
fn bif_cmp_raw(m: &mut PhysMachProgram) -> Option<()> {
    for f in m.functions.iter_mut().filter(|f| f.frame_size > 0) {
        let Some(at) = f.ops.windows(3).position(|w| matches!(w, [MachOp::MovRI { dst: 0, .. }, MachOp::FrameExit { .. }, MachOp::Ret])) else { continue };
        let safepoint = f.safepoints.len() as u32;
        f.safepoints.push(beamc_core::mach::MachSafepoint { line: 0, roots: Vec::new() });
        f.ops.splice(at..at, [
            MachOp::MovRR { dst: 7, src: 15 },
            MachOp::MovRI { dst: 6, imm: 0x1234_5678 },
            MachOp::MovRI { dst: 2, imm: beamc_core::abi::TERM_NIL },
            MachOp::MovRI { dst: 1, imm: 0 },
            MachOp::CallRt { sym: beamc_core::mach::RtSym::BifCmp, safepoint },
        ]);
        return Some(());
    }
    None
}

/// An inline heap check that compares the heap limit with itself (`segprod::heap_check_regs`).
fn heap_check(m: &mut PhysMachProgram) -> Option<()> {
    let limit = beamc_core::abi::CTX_OFF_HEAP_LIMIT as i32;
    for f in &mut m.functions {
        for i in 1..f.ops.len().saturating_sub(1) {
            let (MachOp::Lea { dst: top, .. }, MachOp::Load { dst, off, .. }, MachOp::CmpRR { a, b }) = (f.ops[i - 1].clone(), f.ops[i].clone(), f.ops[i + 1].clone()) else { continue };
            if off == limit && a == top && b == dst {
                let MachOp::Load { base, .. } = f.ops[i] else { continue };
                f.ops[i] = MachOp::Load { dst: top, base, off };
                f.ops[i + 1] = MachOp::CmpRR { a: top, b: top };
                return Some(());
            }
        }
    }
    None
}

/// A move into the word count of an allocation stub after its immediate (`segprod::stub_scan_op`).
fn stub_words(m: &mut PhysMachProgram) -> Option<()> {
    let words = beamc_core::mach::X86_ARGS[1];
    let gc_alloc = |o: &MachOp| matches!(o, MachOp::CallRt { sym: beamc_core::mach::RtSym::GcAlloc, .. });
    let f = m.functions.iter_mut().find(|f| f.ops.iter().any(gc_alloc))?;
    let at = f.ops.iter().position(gc_alloc)?;
    f.ops.insert(at, MachOp::MovRR { dst: words, src: beamc_core::mach::X86_ARGS[0] });
    Some(())
}

/// A function that calls no compiled function and does not check the stack, its frame made longer than such a function may have
/// (R-RT-STACK-LIMIT, reason 114 of `cert::cut_shape_why`). The added words are above all it uses.
fn leaf_frame(m: &mut PhysMachProgram) -> Option<()> {
    let more = beamc_core::abi_names::native_thunk::LEAF_MAX_FRAME_NO_GROW;
    let limit = beamc_core::abi::CTX_OFF_STACK_LIMIT as i32;
    let f = m.functions.iter_mut().find(|f| {
        f.ops.iter().any(|o| matches!(o, MachOp::FrameEnter { .. }))
            && !f.ops.iter().any(|o| matches!(o, MachOp::CallFunc { func, .. } if (*func as usize) < 0x8000_0000) || matches!(o, MachOp::CallInd { .. }) || matches!(o, MachOp::Load { off, .. } if *off == limit))
    })?;
    f.frame_size += more;
    for op in &mut f.ops {
        if let MachOp::FrameEnter { frame } | MachOp::FrameExit { frame } = op {
            *frame += more;
        }
    }
    Some(())
}

/// A builtin call in a `try` whose exception leaves the function: before the branch to the handler, one to a block that returns
/// THE_NON_VALUE. The producer folds it, so the steps stay the same, and only the call's barrier key differs (U1-EXC-KEY,
/// `segprod::own_check`).
fn exc_key(m: &mut PhysMachProgram) -> Option<()> {
    let cret = beamc_core::mach::X86_REGS.cret;
    let non_value = beamc_core::abi::TERM_THE_NON_VALUE;
    for f in m.functions.iter_mut().filter(|f| f.frame_size > 0) {
        // Its own check: the branch after a direct builtin call goes to code that does not answer THE_NON_VALUE.
        let own = |w: &[MachOp]| match w {
            [MachOp::CallFunc { func, .. }, MachOp::CmpRI { a, imm }, MachOp::Jcc { cond: Cond::Eq, label }] => {
                let at = f.ops.iter().position(|o| *o == MachOp::Label(*label)).unwrap_or(f.ops.len());
                let first = f.ops[at..].iter().find(|o| !matches!(o, MachOp::Label(_)));
                *func == u32::MAX - 4 && *a == cret && *imm as i64 as u64 == non_value && first != Some(&MachOp::MovRI { dst: cret, imm: non_value })
            }
            _ => false,
        };
        let Some(at) = f.ops.windows(3).position(own) else { continue };
        let Some(exit) = f.ops.iter().find(|o| matches!(o, MachOp::FrameExit { .. })).cloned() else { continue };
        let label = f.num_labels;
        f.num_labels += 1;
        f.ops.insert(at + 2, MachOp::Jcc { cond: Cond::Eq, label });
        f.ops.extend([MachOp::Label(label), MachOp::MovRI { dst: cret, imm: non_value }, exit, MachOp::Ret]);
        return Some(());
    }
    None
}

/// `certs` with every decision of path `path` of the first function justified by a derivation (`Decision::Derive`) of `steps`.
fn derived(certs: &[Cert], path: usize, steps: &[Step]) -> Vec<Cert> {
    let mut out = certs.to_vec();
    let px = &mut out[0].paths[path];
    px.derive_steps = steps.to_vec();
    for d in &mut px.decisions {
        if let Decision::FromTgtWord { step, .. } | Decision::Derive { step, .. } = *d {
            *d = Decision::Derive { step, first: 0, count: steps.len() as u32 };
        }
    }
    out
}

/// `m` with `op` before the first return of its first function: the steps the certificates name keep their numbers.
fn before_ret(m: &PhysMachProgram, op: MachOp) -> Option<PhysMachProgram> {
    let mut p = m.clone();
    let ops = &mut p.functions.first_mut()?.ops;
    ops.insert(ops.iter().position(|o| *o == MachOp::Ret)?, op);
    Some(p)
}

/// A constant in a callee-saved register a collection takes as a root (`certcheck_mach::is_immediate_word`).
fn root_imm(m: &PhysMachProgram) -> Option<PhysMachProgram> {
    let mut p = m.clone();
    let f = p.functions.first_mut()?;
    let saves = |s: &u32| f.safepoints.get(*s as usize).is_some_and(|s| s.roots.iter().any(|r| r.loc_kind == GcLocKind::SavedCsrMask && r.reg_or_slot & 1 == 1));
    let at = f.ops.iter().position(|o| matches!(o, MachOp::CallFunc { safepoint, .. } if saves(safepoint)))?;
    f.ops.insert(at, MachOp::MovRI { dst: beamc_core::mach::X86_CSR[0], imm: beamc_core::abi::TERM_NIL });
    Some(p)
}

/// The selected program `m` and its certificates `certs`, one of the two changed in one place of the first function: what the cut
/// check reads and the search that makes the certificates never writes, and operations no program of the certified build has. A
/// certificate is not trusted, so the check has to refuse or accept each by its own rules.
pub fn odd_certs(low: &LowProgram, m: &PhysMachProgram, certs: &[Cert]) -> Vec<(String, PhysMachProgram, Vec<Cert>)> {
    let mut out = Vec::new();
    let Some(first) = certs.first() else { return out };
    let step = |row: u16, k: u64| Step { row, a: NONE, b: NONE, c: NONE, d: NONE, k };
    let rows = [("type", AX_TYPE), ("type_inv", AX_TYPE_INV), ("hdr", AX_HDR), ("weq", AX_WEQ), ("imm_ne", AX_IMM_NE), ("termcmp", AX_TERMCMP), ("saturate", AX_SATURATE)];
    for path in (0..first.paths.len()).filter(|p| !first.paths[*p].decisions.is_empty()) {
        for (what, row) in rows {
            for k in 0..2 {
                out.push((format!("{what}.{path}.{k}"), m.clone(), derived(certs, path, &[step(AX_SEED, 0), step(row, k)])));
            }
        }
    }
    let r = beamc_core::mach::X86_REGS;
    let ops = [
        ("setcc", MachOp::SetCC { cond: Cond::Ne, dst: r.s0 }),
        ("div", MachOp::DivRem { rem: false }),
        ("to_float", MachOp::IntToFloat { dst: r.fs0, src: r.s0 }),
        ("fmul", MachOp::FloatBin { op: FloatBin::Mul, dst: r.fs1, lhs: r.fs0, rhs: r.fs1 }),
    ];
    out.extend(ops.into_iter().filter_map(|(what, op)| before_ret(m, op).map(|p| (what.into(), p, certs.to_vec()))));
    // The word domain of a shift, which no decision of a program asks for.
    if let Some(p) = before_ret(m, MachOp::Shift { op: ShiftOp::Shl, dst: r.s0, amt: 3 }) {
        let mut ar = Arena::new();
        let sigs: Vec<(u32, u32)> = p.functions.iter().map(|f| (f.nparams, f.nrets)).collect();
        let made = segprod::produce(&mut ar, &p.functions[0], Target::LinuxX86_64, low.functions[0].ssa.blocks.len(), &first.cut.cuts, &sigs, &low.atom_table).is_ok();
        let shift = (0..).take_while(|n| ar.has(*n)).find(|n| matches!(ar.get(*n), Node::Shift(s, ..) if s == shift_code(ShiftOp::Shl)));
        if let (true, Some(n), Some(path)) = (made, shift, first.paths.iter().position(|p| !p.decisions.is_empty())) {
            out.push(("shl".into(), p, derived(certs, path, &[step(AX_SEED, 0), Step { a: n, ..step(AX_W_FWD, 0) }])));
        }
    }
    out.extend(root_imm(m).map(|p| ("root_imm".into(), p, certs.to_vec())));
    // A value the path reads that no contract names; a location said to hold an operation's result; a fact about a value.
    let mut changed = |what: &str, change: fn(&mut Cert)| {
        let mut c = certs.to_vec();
        change(&mut c[0]);
        out.push((what.into(), m.clone(), c));
    };
    changed("unlisted", |c| c.contracts.iter_mut().for_each(|k| k.mach_locs.retain(|l| matches!(l.1, LocMeaning::EntryWord { .. }))));
    changed("operation", |c| {
        for (_, l) in c.contracts.iter_mut().flat_map(|k| k.mach_locs.iter_mut()) {
            if let LocMeaning::Val { e, .. } = l {
                if let ValExpr::Val(v) = *e {
                    *e = ValExpr::UnboxI64(v);
                }
            }
        }
    });
    changed("fact", |c| c.cut.inv.iter_mut().for_each(|i| i.facts.push((0, ValFact::SmallInt { lo: 0, hi: 1 }))));
    out
}
