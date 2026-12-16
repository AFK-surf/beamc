//! V4: Soft-RT reduction enforcement, heap/stack checks, GC StackMap computation, LowSSA (Track 2: opus-backend).
//!
//! This pass is part of the verified kernel. It
//! 1. checks the structural well-formedness of every `SsaFunction` (block ids, value ids,
//!    single definition, edge arities, definite assignment via liveness),
//! 2. enforces BEAM soft real-time: every CFG cycle contains a `RedsCheck`
//!    (`insert_cycle_reductions` + the independent checker `verify_cycle_reductions`),
//!    and every function entry charges one reduction (call-graph cycles),
//! 3. rebuilds `HeapCheck`s so every heap allocation is covered by a bump-pointer reservation
//!    with no intervening safepoint (`rebuild_heap_checks` + `verify_heap_checks`),
//! 4. computes, for every safepoint (call, yield, heap-alloc slow path, runtime helper),
//!    the precise set of GC roots that are live across it (`TaggedTerm`, `RawHeapPtr`;
//!    unboxed `I64`/`F64`/`Bool` scalars are omitted).
//!
//! The stack-limit prologue check is emitted by `mach` (it depends on the final frame size);
//! machine-level `StackMapEntry`/`PclnEntry` records are produced by `encode` once
//! return-address offsets are known, from the `Safepoint`s computed here.

// The Aeneas-extractable subset is written on purpose with explicit `while` loops, `match`
// instead of `Option` combinators, comparisons instead of `Range::contains`, and `Vec::resize`.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_map,
    clippy::manual_filter,
    clippy::manual_is_multiple_of,
    clippy::manual_div_ceil,
    clippy::match_like_matches_macro,
    clippy::collapsible_match,
    clippy::implicit_saturating_add,
    clippy::needless_range_loop,
    clippy::too_many_arguments,
    clippy::vec_init_then_push
)]

use crate::abi::{GcRootKind, CTX_X_REG_COUNT};
use crate::ssa::{
    BlockId, BsKind, BsSegment, CmpOp, FloatOp, FuncId, LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr,
    SsaProgram, SsaRecordDef, SsaTerm, ValId, ValType,
};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

mod literal_placement;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowProgram {
    pub atom_table: Vec<String>,
    pub functions: Vec<LowFunction>,
    pub exports: Vec<(u32, u32, u32, FuncId)>,
    pub literals: Vec<LitNode>,
    pub on_load: Vec<FuncId>,
    pub records: Vec<SsaRecordDef>,
}

/// A GC safepoint inside a lowered function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Safepoint {
    pub block: u32,
    /// Instruction index inside the block; `instrs.len()` designates the terminator.
    pub instr: u32,
    /// Source line of the nearest preceding `Line` marker in the block (0 = unknown).
    pub line: u32,
    /// GC roots live across the safepoint, sorted by `ValId`.
    pub roots: Vec<(ValId, GcRootKind)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowFunction {
    pub ssa: SsaFunction,
    /// Safepoints in (block, instr) order.
    pub safepoints: Vec<Safepoint>,
}

/// Upper bound on the words reserved by a single `HeapCheck` (keeps `8 * words` in imm32 range).
pub const MAX_HEAP_CHECK_WORDS: u32 = 1 << 24;
/// Reduction cost charged by inserted loop-header and function-entry checks.
pub const INSERTED_REDS_COST: u32 = 1;

fn err(msg: &str) -> CompileError {
    CompileError::new("lower_rt", String::from(msg))
}

// ---------------------------------------------------------------------------------------------
// Instruction metadata (shared with `mach`).
// ---------------------------------------------------------------------------------------------

pub fn gc_root_kind(t: ValType) -> Option<GcRootKind> {
    match t {
        ValType::Term => Some(GcRootKind::TaggedTerm),
        ValType::RawHeapPtr => Some(GcRootKind::RawHeapPtr),
        ValType::I64 => None,
        ValType::F64 => None,
        ValType::Bool => None,
    }
}

pub fn val_type(f: &SsaFunction, v: ValId) -> ValType {
    f.val_types[v.0 as usize]
}

fn push_all(out: &mut Vec<ValId>, vs: &[ValId]) {
    let mut i = 0;
    while i < vs.len() {
        out.push(vs[i]);
        i += 1;
    }
}

/// Values defined by an instruction.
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
        SsaInstr::CallDirect { dsts, .. } | SsaInstr::Prim { dsts, .. } => push_all(out, dsts),
        SsaInstr::ConstLiteral { dst, .. }
        | SsaInstr::MakeFun { dst, .. }
        | SsaInstr::CallFun { dst, .. } => out.push(*dst),
        SsaInstr::RecvPeek { dst, has_msg } => {
            out.push(*dst);
            out.push(*has_msg);
        }
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
    }
}

/// Values read by an instruction.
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
        SsaInstr::MakeTuple { elems, .. } => push_all(out, elems),
        SsaInstr::TupleGet { tuple, .. } => out.push(*tuple),
        SsaInstr::MakeCons { head, tail, .. } => {
            out.push(*head);
            out.push(*tail);
        }
        SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => out.push(*list),
        SsaInstr::CallDirect { args, .. } | SsaInstr::CallBif { args, .. } => push_all(out, args),
        SsaInstr::CallApply {
            mod_val,
            fun_val,
            args,
            ..
        } => {
            out.push(*mod_val);
            out.push(*fun_val);
            push_all(out, args);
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
        SsaInstr::ConstLiteral { .. } => {}
        SsaInstr::MakeFun { free, .. } => push_all(out, free),
        SsaInstr::CallFun { fun_val, args, .. } => {
            out.push(*fun_val);
            push_all(out, args);
        }
        SsaInstr::Prim { args, .. } => push_all(out, args),
    }
}

/// Mid-block control-flow edge (failure / overflow / exception / timeout) of an instruction.
/// Targets of such edges must have zero block parameters.
pub fn instr_side_exit(i: &SsaInstr) -> Option<BlockId> {
    match i {
        SsaInstr::UnboxI64 { fail, .. } => Some(*fail),
        SsaInstr::Add { overflow, .. }
        | SsaInstr::Sub { overflow, .. }
        | SsaInstr::Mul { overflow, .. } => *overflow,
        SsaInstr::IntDiv { fail, .. } | SsaInstr::IntRem { fail, .. } => Some(*fail),
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. }
        | SsaInstr::CallFun { exc, .. } => *exc,
        SsaInstr::Prim { fail, .. } => *fail,
        SsaInstr::RecvWait { timeout_bb, .. } => *timeout_bb,
        _ => None,
    }
}

pub fn term_uses(t: &SsaTerm, out: &mut Vec<ValId>) {
    match t {
        SsaTerm::Return(vs) => push_all(out, vs),
        SsaTerm::Jump { args, .. } => push_all(out, args),
        SsaTerm::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            out.push(*cond);
            push_all(out, then_args);
            push_all(out, else_args);
        }
        SsaTerm::TailCallDirect { args, .. } | SsaTerm::TailCallBif { args, .. } => {
            push_all(out, args)
        }
        SsaTerm::Raise { reason, .. } => out.push(*reason),
        SsaTerm::Unreachable => {}
        SsaTerm::Switch {
            val,
            cases,
            default_args,
            ..
        } => {
            out.push(*val);
            let mut c = 0;
            while c < cases.len() {
                push_all(out, &cases[c].args);
                c += 1;
            }
            push_all(out, default_args);
        }
        SsaTerm::TailCallApply {
            mod_val,
            fun_val,
            args,
        } => {
            out.push(*mod_val);
            out.push(*fun_val);
            push_all(out, args);
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            out.push(*fun_val);
            push_all(out, args);
        }
    }
}

pub fn term_succs(t: &SsaTerm, out: &mut Vec<BlockId>) {
    match t {
        SsaTerm::Jump { target, .. } => out.push(*target),
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            out.push(*then_bb);
            out.push(*else_bb);
        }
        SsaTerm::Switch { cases, default, .. } => {
            let mut c = 0;
            while c < cases.len() {
                out.push(cases[c].target);
                c += 1;
            }
            out.push(*default);
        }
        SsaTerm::Return(_)
        | SsaTerm::TailCallDirect { .. }
        | SsaTerm::Raise { .. }
        | SsaTerm::Unreachable
        | SsaTerm::TailCallApply { .. }
        | SsaTerm::TailCallFun { .. }
        | SsaTerm::TailCallBif { .. } => {}
    }
}

/// Does a Term-typed arithmetic / comparison use the generic (runtime BIF) slow path?
pub fn arith_is_term(f: &SsaFunction, i: &SsaInstr) -> bool {
    match i {
        SsaInstr::Add { dst, .. } | SsaInstr::Sub { dst, .. } | SsaInstr::Mul { dst, .. } => {
            val_type(f, *dst) == ValType::Term
        }
        SsaInstr::IntDiv { dst, .. } | SsaInstr::IntRem { dst, .. } => {
            val_type(f, *dst) == ValType::Term
        }
        SsaInstr::CmpEq { lhs, .. } | SsaInstr::CmpLt { lhs, .. } => {
            val_type(f, *lhs) == ValType::Term
        }
        _ => false,
    }
}

/// Register bit pattern of every value defined by a constant instruction (by its `ValType`),
/// `None` for non-constants. Used for immediate folding and pure equality tests.
pub fn const_table(f: &SsaFunction) -> Vec<Option<u64>> {
    let mut t: Vec<Option<u64>> = Vec::new();
    t.resize(f.val_types.len(), None);
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            match &blk.instrs[k] {
                SsaInstr::ConstSmall { dst, val } => {
                    let bits = match val_type(f, *dst) {
                        ValType::Term => crate::abi::encode_small(*val),
                        ValType::I64 | ValType::Bool => Some(*val as u64),
                        _ => None,
                    };
                    t[dst.0 as usize] = bits;
                }
                SsaInstr::ConstAtom { dst, atom_id } => {
                    if val_type(f, *dst) == ValType::Term {
                        t[dst.0 as usize] = Some(crate::abi::encode_atom(*atom_id));
                    }
                }
                SsaInstr::ConstNil { dst } => {
                    if val_type(f, *dst) == ValType::Term {
                        t[dst.0 as usize] = Some(crate::abi::TERM_NIL);
                    }
                }
                _ => {}
            }
            k += 1;
        }
        b += 1;
    }
    t
}

/// The constant as a sign-extended 32-bit immediate, when it fits.
pub fn imm32(c: Option<u64>) -> Option<i32> {
    match c {
        Some(bits) => {
            let v = bits as i64;
            if v >= -(1i64 << 31) && v < (1i64 << 31) {
                Some(v as i32)
            } else {
                None
            }
        }
        None => None,
    }
}

/// An immediate Term constant (atom, small, nil, pid/port immediates) fitting imm32: exact
/// equality against it is a plain bit comparison (no runtime call).
pub fn term_immediate(consts: &[Option<u64>], v: ValId) -> Option<i32> {
    match imm32(consts[v.0 as usize]) {
        Some(x) => {
            if (x as u64 & crate::abi::TAG_PRIMARY_MASK) == crate::abi::TAG_PRIMARY_IMMED {
                Some(x)
            } else {
                None
            }
        }
        None => None,
    }
}

/// A non-numeric immediate Term constant (atom, `[]`, local pid/port) fitting imm32:
/// both exact (`=:=`/`=/=`) and arithmetic (`==`/`/=`) equality against it are plain
/// 64-bit word comparisons, because non-numeric immediates can never equal a float or bignum.
pub fn term_non_numeric_immediate(consts: &[Option<u64>], v: ValId) -> Option<i32> {
    match term_immediate(consts, v) {
        Some(x) => {
            if (x as u64 & crate::abi::TAG_SMALL_MASK) != crate::abi::TAG_SMALL {
                Some(x)
            } else {
                None
            }
        }
        None => None,
    }
}

/// `CmpEq` on Terms where one side is an immediate constant (pure bit comparison).
pub fn term_eq_is_pure(f: &SsaFunction, consts: &[Option<u64>], i: &SsaInstr) -> bool {
    match i {
        SsaInstr::CmpEq { lhs, rhs, .. } => {
            if val_type(f, *lhs) != ValType::Term {
                false
            } else if term_immediate(consts, *rhs).is_some() {
                true
            } else {
                term_immediate(consts, *lhs).is_some()
            }
        }
        _ => false,
    }
}

/// How a `PrimOp` is lowered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimClass {
    /// Inline machine code, no runtime call.
    Pure,
    /// Inline fast path; cold slow path calls the runtime (register-saving cold safepoint).
    Cold,
    /// Always calls the generic runtime helper (`beamrt_prim`).
    Call,
}

/// `PrimOp`s that always go through the generic runtime helper.
pub fn prim_is_call(op: &PrimOp) -> bool {
    match op {
        // Bitstring and binary tests join the other pure type guards.
        PrimOp::TypeTest(_)
        | PrimOp::TestArity(_)
        | PrimOp::IsTaggedTuple { .. }
        | PrimOp::Cmp(_) => false,
        // Inline bump allocation / inline header check (`mach::sel_float_box`, `sel_float_unbox`).
        PrimOp::FloatBox | PrimOp::FloatUnbox => false,
        // Hardware floating point / inline conversion and inline BIF fast paths
        // (`mach::sel_float_arith`, `sel_float_from_term`, `sel_bif`).
        PrimOp::FloatArith(_)
        | PrimOp::FloatArithUnchecked(_)
        | PrimOp::FloatFromTerm
        | PrimOp::Bif { .. } => false,
        // Hardware compare of two unboxed floats (`mach::emit_compare`).
        PrimOp::FloatCmp(_) => false,
        // Inline truncation of an unboxed float, cold bignum path (`mach::sel_float_trunc`).
        PrimOp::FloatTrunc { .. } => false,
        // Hardware bitwise operation on unboxed `I64` values (`mach::sel_int_bitop`).
        PrimOp::IntBitOp(_) => false,
        _ => true,
    }
}

pub fn prim_class(consts: &[Option<u64>], op: &PrimOp, args: &[ValId]) -> PrimClass {
    if prim_is_call(op) {
        PrimClass::Call
    } else {
        match op {
            PrimOp::Cmp(c) => match c {
                CmpOp::EqExact | CmpOp::NeExact => {
                    if args.len() == 2
                        && (term_immediate(consts, args[0]).is_some()
                            || term_immediate(consts, args[1]).is_some())
                    {
                        PrimClass::Pure
                    } else {
                        PrimClass::Cold
                    }
                }
                CmpOp::Eq | CmpOp::Ne => {
                    if args.len() == 2
                        && (term_non_numeric_immediate(consts, args[0]).is_some()
                            || term_non_numeric_immediate(consts, args[1]).is_some())
                    {
                        PrimClass::Pure
                    } else {
                        PrimClass::Cold
                    }
                }
                _ => PrimClass::Cold,
            },
            // Non-float operand: cold `beamrt_prim` call that raises `badarith`.
            PrimOp::FloatUnbox => PrimClass::Cold,
            // `-x` is a sign flip and can never fail.
            PrimOp::FloatArith(FloatOp::Neg) => PrimClass::Pure,
            // No check: hardware arithmetic only (`elide_float_checks`).
            PrimOp::FloatArithUnchecked(_) => PrimClass::Pure,
            // Non-finite result: cold `beamrt_prim` call that raises `badarith` (never returns
            // normally). Bignum / non-number operand of `fconv`: cold generic conversion.
            PrimOp::FloatArith(_) | PrimOp::FloatFromTerm => PrimClass::Cold,
            // Anything the inline fast path rejects calls the BIF on a cold path.
            PrimOp::Bif { .. } => PrimClass::Cold,
            // A bignum result: cold box + `erlang:trunc/1` call.
            PrimOp::FloatTrunc { .. } => PrimClass::Cold,
            _ => PrimClass::Pure,
        }
    }
}

/// Number of GC safepoints (runtime or compiled-code calls) inside one instruction. Dynamic
/// calls have two: the runtime resolver and the indirect call of the resolved entry.
/// Binary-match primitives on inline match-context webs follow `bs_inline_class`.
pub fn instr_safepoint_count(f: &SsaFunction, consts: &[Option<u64>], i: &SsaInstr) -> u32 {
    if is_bs_prim(i) {
        let webs = bs_webs(f);
        instr_safepoint_count_w(f, consts, &webs, i)
    } else {
        instr_safepoint_count_w(f, consts, &BsWebs::empty(), i)
    }
}

/// `instr_safepoint_count` with the function's match-context webs precomputed.
pub fn instr_safepoint_count_w(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    i: &SsaInstr,
) -> u32 {
    if let Some((_, n)) = bs_inline_class(webs, i) {
        return n;
    }
    match i {
        SsaInstr::CallBif { .. } | SsaInstr::CallApply { .. } | SsaInstr::CallFun { .. } => 2,
        SsaInstr::CallDirect { .. }
        | SsaInstr::MakeFun { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. } => 1,
        SsaInstr::Add { overflow, .. }
        | SsaInstr::Sub { overflow, .. }
        | SsaInstr::Mul { overflow, .. } => {
            if overflow.is_none() && arith_is_term(f, i) {
                1
            } else {
                0
            }
        }
        SsaInstr::IntDiv { .. } | SsaInstr::IntRem { .. } | SsaInstr::CmpLt { .. } => {
            if arith_is_term(f, i) {
                1
            } else {
                0
            }
        }
        SsaInstr::CmpEq { .. } => {
            if !term_eq_is_pure(f, consts, i) && arith_is_term(f, i) {
                1
            } else {
                0
            }
        }
        SsaInstr::Prim { op, args, .. } => match prim_class(consts, op, args) {
            PrimClass::Pure => 0,
            // Cold BIF call: the `beamrt_apply_mfa` resolver and the resolved x-entry.
            _ => match op {
                PrimOp::Bif { .. } => 2,
                // `beamrt_prim` (`FloatBox`), the resolver and the resolved x-entry.
                PrimOp::FloatTrunc { .. } => 3,
                _ => 1,
            },
        },
        _ => 0,
    }
}

/// Instructions that may call into compiled code or the runtime (possibly running the GC).
/// Their live-across values are reported in the safepoint's StackMap.
pub fn instr_is_safepoint(f: &SsaFunction, consts: &[Option<u64>], i: &SsaInstr) -> bool {
    instr_safepoint_count(f, consts, i) > 0
}

pub fn instr_is_safepoint_w(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    i: &SsaInstr,
) -> bool {
    instr_safepoint_count_w(f, consts, webs, i) > 0
}

/// Safepoints whose runtime call is on the main path (calls, receives, generic division and
/// primitives, closures): every value live across them must live in a stack slot. The remaining
/// *cold* safepoints (reduction yield, heap-limit GC, Term arithmetic/compare slow paths) save
/// live registers to the frame's register save area on the slow path only.
pub fn instr_forces_spill(f: &SsaFunction, i: &SsaInstr) -> bool {
    if is_bs_prim(i) {
        let webs = bs_webs(f);
        instr_forces_spill_w(f, &webs, i)
    } else {
        instr_forces_spill_w(f, &BsWebs::empty(), i)
    }
}

/// `instr_forces_spill` with the function's match-context webs precomputed.
pub fn instr_forces_spill_w(f: &SsaFunction, webs: &BsWebs, i: &SsaInstr) -> bool {
    if bs_inline_class(webs, i).is_some() {
        return false;
    }
    match i {
        SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::MakeFun { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove => true,
        SsaInstr::IntDiv { .. } | SsaInstr::IntRem { .. } => arith_is_term(f, i),
        SsaInstr::Prim { op, .. } => prim_is_call(op),
        _ => false,
    }
}

/// Instructions inside whose *runtime call* the runtime may run the GC: the BIF / apply / fun
/// resolver entries, and the primitives `beamrt::prim::prim_impl` collects before when the heap
/// or the binary heap is due (`may_create_offheap_binary`: `BsCreateBin`, `GetException`; the
/// two lists are kept equal by `beamrt`'s `collecting_prims_match_the_compiler` test). It only
/// describes collection inside the runtime helper: the callee code of `CallDirect`, `Send` or
/// `Recv*` may collect too, which the forces-spill rule covers for every call. Each of these
/// instructions forces its live-across values into call-preserved locations
/// (`instr_forces_spill_w`; proved in Lean as `instr_may_collect_forces_spill`), and the
/// collection updates the callee-saved ones through `Process::cs_regs`, which the compiled entry
/// thunk filled (README `R-RT-OSBODY`).
pub fn instr_may_collect(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::CallBif { .. } | SsaInstr::CallApply { .. } | SsaInstr::CallFun { .. } => true,
        SsaInstr::Prim { op, .. } => match op {
            PrimOp::BsCreateBin { .. } | PrimOp::GetException => true,
            _ => false,
        },
        _ => false,
    }
}

/// Safepoints of a terminator (runtime raise / dynamic tail-call resolution).
pub fn term_safepoint_count(t: &SsaTerm) -> u32 {
    match t {
        SsaTerm::Raise { .. }
        | SsaTerm::TailCallApply { .. }
        | SsaTerm::TailCallFun { .. }
        | SsaTerm::TailCallBif { .. } => 1,
        _ => 0,
    }
}

pub fn term_is_safepoint(t: &SsaTerm) -> bool {
    term_safepoint_count(t) > 0
}

/// Heap words consumed by the bump-pointer fast path of an instruction.
pub fn alloc_words(f: &SsaFunction, i: &SsaInstr) -> u32 {
    match i {
        SsaInstr::MakeTuple {
            elems, stack_alloc, ..
        } => {
            if *stack_alloc {
                0
            } else {
                (elems.len() as u32) + 1
            }
        }
        SsaInstr::MakeCons { .. } => 2,
        // Boxed float (header + IEEE-754 bits), bump-allocated inline.
        SsaInstr::Prim {
            op: PrimOp::FloatBox,
            ..
        } => 2,
        // Worst case: positive/negative single-limb bignum (header + magnitude).
        SsaInstr::BoxI64 { .. } => 2,
        SsaInstr::ConstFloatBits { dst, .. } => {
            if val_type(f, *dst) == ValType::Term {
                2
            } else {
                0
            }
        }
        _ => 0,
    }
}

// ---------------------------------------------------------------------------------------------
// Bitsets.
// ---------------------------------------------------------------------------------------------

pub fn bs_get(bits: &[u64], base: usize, v: u32) -> bool {
    let w = bits[base + (v as usize) / 64];
    ((w >> (v % 64)) & 1) == 1
}

pub fn bs_set(bits: &mut [u64], base: usize, v: u32) {
    let idx = base + (v as usize) / 64;
    bits[idx] |= 1u64 << (v % 64);
}

pub fn bs_clear(bits: &mut [u64], base: usize, v: u32) {
    let idx = base + (v as usize) / 64;
    bits[idx] &= !(1u64 << (v % 64));
}

fn bs_or_into(dst: &mut [u64], dbase: usize, src: &[u64], sbase: usize, words: usize) {
    let mut i = 0;
    while i < words {
        dst[dbase + i] |= src[sbase + i];
        i += 1;
    }
}

fn zeros(n: usize) -> Vec<u64> {
    let mut v = Vec::new();
    v.resize(n, 0u64);
    v
}

// ---------------------------------------------------------------------------------------------
// Inline binary matching: match-context webs.
// ---------------------------------------------------------------------------------------------

/// No web.
pub const BS_WEB_NONE: u32 = u32::MAX;

/// Match contexts that compiled code keeps in a frame `BsMatchState` slot (one 32-byte slot
/// per web, `beamrt::binary::BsMatchState` layout `{bin, base, offset, end}`, GC root kind
/// `BinaryMatchBase`) instead of runtime match-context terms. A web is a set of `Term`
/// values (a `BsStartMatch` result plus the block params / resumed starts that carry it)
/// that never escapes: every use is a supported binary-match primitive on its context
/// operand or an edge into another web value, and at most one context of the web is alive
/// at a time (no web value is live across a start that creates a new context).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BsWebs {
    /// Web id per `ValId` (`BS_WEB_NONE` when the value is not an inline match context).
    pub web: Vec<u32>,
    pub count: u32,
}

impl BsWebs {
    pub fn empty() -> BsWebs {
        BsWebs {
            web: Vec::new(),
            count: 0,
        }
    }

    pub fn of(&self, v: ValId) -> u32 {
        let i = v.0 as usize;
        if i < self.web.len() {
            self.web[i]
        } else {
            BS_WEB_NONE
        }
    }
}

/// `beamrt::binary` `bs_match` operation codes (`BSM_*`) used by the inline slow paths.
pub const BSM_GET_INTEGER: u32 = 0;
pub const BSM_GET_BINARY: u32 = 2;
pub const BSM_SKIP: u32 = 6;
pub const BSM_GET_TAIL: u32 = 8;

pub fn is_bs_op(op: &PrimOp) -> bool {
    match op {
        PrimOp::BsStartMatch
        | PrimOp::BsGetPosition
        | PrimOp::BsSetPosition
        | PrimOp::BsGetTail
        | PrimOp::BsTestTail { .. }
        | PrimOp::BsTestUnit { .. }
        | PrimOp::BsEnsureAtLeast { .. }
        | PrimOp::BsEnsureExactly { .. }
        | PrimOp::BsMatchString { .. }
        | PrimOp::BsEqual { .. }
        | PrimOp::BsGet { .. }
        | PrimOp::BsSkip { .. } => true,
        _ => false,
    }
}

fn is_bs_prim(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::Prim { op, .. } => is_bs_op(op),
        _ => false,
    }
}

fn pow2_log(u: u64) -> u32 {
    let mut k = 0u32;
    while k < 63 && (1u64 << k) < u {
        k += 1;
    }
    if (1u64 << k) == u {
        k
    } else {
        u32::MAX
    }
}

/// Constant segment size in bits of a `bs_get` / `bs_skip` (`u64::MAX` when not a constant
/// small, or out of range).
pub fn bs_const_bits(consts: &[Option<u64>], op: &PrimOp, args: &[ValId]) -> u64 {
    let unit = match op {
        PrimOp::BsGet { unit, .. } | PrimOp::BsSkip { unit, .. } => *unit as u64,
        _ => 0,
    };
    if args.len() != 2 || unit == 0 || unit > 256 {
        return u64::MAX;
    }
    let constant = consts[args[1].0 as usize];
    match constant {
        Some(t) => {
            if (t & 0xF) == 0xF {
                let n = (t as i64) >> 4;
                if n >= 0 && n <= (1i64 << 32) {
                    (n as u64) * unit
                } else {
                    u64::MAX
                }
            } else {
                u64::MAX
            }
        }
        None => u64::MAX,
    }
}

/// `bs_match` operation code of a `bs_get` / `bs_skip` (`u32::MAX` when unsupported).
pub fn bs_match_code(op: &PrimOp) -> u32 {
    match op {
        PrimOp::BsGet { kind, .. } => match kind {
            crate::ssa::BsKind::Integer => 0,
            crate::ssa::BsKind::Float => 1,
            crate::ssa::BsKind::Binary => 2,
            crate::ssa::BsKind::Utf8 => 3,
            crate::ssa::BsKind::Utf16 => 4,
            crate::ssa::BsKind::Utf32 => 5,
            _ => u32::MAX,
        },
        PrimOp::BsSkip { .. } => BSM_SKIP,
        _ => u32::MAX,
    }
}

/// Is `op` (with the context as `args[0]`) supported on an inline web?
fn bs_op_inline_ok(consts: &[Option<u64>], op: &PrimOp, args: &[ValId], dsts: &[ValId]) -> bool {
    match op {
        PrimOp::BsStartMatch => args.len() == 1 && dsts.len() == 1,
        PrimOp::BsGetPosition => args.len() == 1 && dsts.len() == 1,
        PrimOp::BsSetPosition => args.len() == 2,
        PrimOp::BsGetTail => args.len() == 1 && dsts.len() == 1,
        PrimOp::BsEnsureExactly { .. } | PrimOp::BsTestTail { .. } => {
            args.len() == 1 && dsts.len() == 1
        }
        PrimOp::BsTestUnit { unit } => {
            args.len() == 1 && dsts.len() == 1 && pow2_log(*unit as u64) != u32::MAX
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            args.len() == 1
                && dsts.len() == 1
                && *unit >= 1
                && pow2_log(*unit as u64) != u32::MAX
                && *bits < (1u64 << 40)
        }
        PrimOp::BsGet { kind, .. } => {
            let var_ok = bs_const_bits(consts, op, args) == u64::MAX && bs_var_size_ok(op, args);
            let utf = match kind {
                crate::ssa::BsKind::Utf8 | crate::ssa::BsKind::Utf16 | crate::ssa::BsKind::Utf32 => {
                    true
                }
                _ => false,
            };
            dsts.len() == 1
                && bs_match_code(op) != u32::MAX
                && if utf {
                    args.len() == 1
                } else {
                    bs_const_bits(consts, op, args) != u64::MAX || var_ok
                }
        }
        PrimOp::BsSkip { .. } => {
            dsts.is_empty() && (bs_const_bits(consts, op, args) != u64::MAX || bs_var_size_ok(op, args))
        }
        _ => false,
    }
}

/// A `bs_get` (binary) / `bs_skip` (integer or binary) whose size is a run-time `Term`: the
/// inline web computes `size * unit` itself (`unit` a power of two; a size that is not a
/// non-negative small, or too large for the rest, fails the match, as in OTP). A segment
/// whose size is the literal default (`BS_FLAG_DEFAULT_SIZE`, the rest of the binary) is not
/// a size value: it stays with the generic primitive on every backend.
pub fn bs_var_size_ok(op: &PrimOp, args: &[ValId]) -> bool {
    let (unit, flags, kind_ok) = match op {
        PrimOp::BsSkip { kind, unit, flags } => (
            *unit,
            *flags,
            match kind {
                BsKind::Integer | BsKind::Binary => true,
                _ => false,
            },
        ),
        PrimOp::BsGet { kind: BsKind::Binary, unit, flags } => (*unit, *flags, true),
        _ => (0, 0, false),
    };
    kind_ok
        && flags & crate::ssa::BS_FLAG_DEFAULT_SIZE == 0
        && args.len() == 2
        && unit >= 1
        && unit <= 256
        && pow2_log(unit as u64) != u32::MAX
}

fn uf_find(parent: &mut [u32], v: u32) -> u32 {
    let mut x = v;
    let mut guard = 0;
    while parent[x as usize] != x && guard < parent.len() {
        let gp = parent[parent[x as usize] as usize];
        parent[x as usize] = gp;
        x = gp;
        guard += 1;
    }
    x
}

/// Merge the webs of `a` and `b`; an escaping (`bad`) web stays escaping whichever root
/// survives (a web marked bad before a later union must never be silently cleared: the
/// merged web would be selected inline and its raw bit offset passed on as a Term).
fn uf_union(parent: &mut [u32], bad: &mut [bool], a: u32, b: u32) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra != rb {
        parent[ra as usize] = rb;
        if bad[ra as usize] {
            bad[rb as usize] = true;
        }
    }
}

/// Mark the web of every candidate in `vals` (other than edge arguments) as escaping.
fn bs_mark_bad(cand: &[bool], parent: &mut [u32], bad: &mut [bool], vals: &[ValId]) {
    let mut k = 0;
    while k < vals.len() {
        let v = vals[k].0 as usize;
        if cand[v] {
            let r = uf_find(parent, v as u32) as usize;
            bad[r] = true;
        }
        k += 1;
    }
}

/// Compute the inline match-context webs of `f`.
pub fn bs_webs(f: &SsaFunction) -> BsWebs {
    bs_webs_impl(f, None)
}

/// `bs_webs` reusing the function's already computed `compute_liveness(f)` (must be exactly
/// that liveness; saves a whole-function fixpoint per caller).
pub fn bs_webs_lv(f: &SsaFunction, lv: &Liveness) -> BsWebs {
    bs_webs_impl(f, Some(lv))
}

fn mark_bs_start(f: &SsaFunction, ins: &SsaInstr, cand: &mut [bool]) -> bool {
    if let SsaInstr::Prim {
        op: PrimOp::BsStartMatch,
        dsts,
        ..
    } = ins
    {
        if dsts.len() == 1 && val_type(f, dsts[0]) == ValType::Term {
            cand[dsts[0].0 as usize] = true;
            return true;
        }
    }
    false
}

fn union_resumed_start(ins: &SsaInstr, cand: &[bool], parent: &mut [u32], bad: &mut [bool]) {
    let SsaInstr::Prim {
        op: PrimOp::BsStartMatch,
        dsts,
        args,
        ..
    } = ins
    else {
        return;
    };
    if dsts.len() == 1 && args.len() == 1 && cand[args[0].0 as usize] {
        uf_union(parent, bad, dsts[0].0, args[0].0);
    }
}

fn bs_webs_impl(f: &SsaFunction, cached: Option<&Liveness>) -> BsWebs {
    let nv = f.val_types.len();
    let nb = f.blocks.len();
    let consts = const_table(f);
    let mut cand: Vec<bool> = Vec::new();
    cand.resize(nv, false);
    let mut any = false;
    let mut b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            any |= mark_bs_start(f, &blk.instrs[k], &mut cand);
            k += 1;
        }
        b += 1;
    }
    if !any {
        return BsWebs::empty();
    }
    // Incoming edge arguments per block param (normal edges only; side exits carry none).
    b = 1;
    while b < nb {
        let ps = &f.blocks[b].params;
        let mut p = 0;
        while p < ps.len() {
            if val_type(f, ps[p]) == ValType::Term {
                cand[ps[p].0 as usize] = true;
            }
            p += 1;
        }
        b += 1;
    }
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds <= nb + 1 {
        changed = false;
        rounds += 1;
        let mut x = 0;
        while x < nb {
            let blk = &f.blocks[x];
            let mut succ: Vec<BlockId> = Vec::new();
            term_succs(&blk.term, &mut succ);
            let mut a = 0;
            while a < succ.len() {
                let t = succ[a].0 as usize;
                let args = edge_args_to(&blk.term, a);
                if t < nb && t > 0 {
                    let ps = &f.blocks[t].params;
                    let mut p = 0;
                    while p < ps.len() && p < args.len() {
                        if cand[ps[p].0 as usize] && !cand[args[p].0 as usize] {
                            cand[ps[p].0 as usize] = false;
                            changed = true;
                        }
                        p += 1;
                    }
                }
                a += 1;
            }
            x += 1;
        }
    }
    let mut parent: Vec<u32> = Vec::with_capacity(nv);
    let mut v = 0;
    while v < nv {
        parent.push(v as u32);
        v += 1;
    }
    let mut bad: Vec<bool> = Vec::new();
    bad.resize(nv, false);
    // Unions: resumed starts and edges into candidate params.
    b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            union_resumed_start(&blk.instrs[k], &cand, &mut parent, &mut bad);
            k += 1;
        }
        let mut succ: Vec<BlockId> = Vec::new();
        term_succs(&blk.term, &mut succ);
        let mut a = 0;
        while a < succ.len() {
            let t = succ[a].0 as usize;
            let args = edge_args_to(&blk.term, a);
            if t < nb {
                let ps = &f.blocks[t].params;
                let mut p = 0;
                while p < ps.len() && p < args.len() {
                    let av = args[p].0 as usize;
                    if cand[av] {
                        if cand[ps[p].0 as usize] {
                            uf_union(&mut parent, &mut bad, ps[p].0, args[p].0);
                        } else {
                            let r = uf_find(&mut parent, av as u32) as usize;
                            bad[r] = true;
                        }
                    }
                    p += 1;
                }
            }
            a += 1;
        }
        b += 1;
    }
    // Uses.
    b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            let ins = &blk.instrs[k];
            match ins {
                SsaInstr::Prim {
                    op, args, dsts, ..
                } => {
                    let mut j = 0;
                    while j < args.len() {
                        let av = args[j].0 as usize;
                        if cand[av] {
                            let ok = j == 0 && bs_op_inline_ok(&consts, op, args, dsts);
                            if !ok {
                                let r = uf_find(&mut parent, av as u32) as usize;
                                bad[r] = true;
                            }
                        }
                        j += 1;
                    }
                    // A start whose result is a candidate but whose operand is not a context
                    // creates one: its only other requirement is checked below.
                }
                _ => {
                    let mut us: Vec<ValId> = Vec::new();
                    instr_uses(ins, &mut us);
                    bs_mark_bad(&cand, &mut parent, &mut bad, &us);
                }
            }
            k += 1;
        }
        // Terminator uses other than edge arguments (conditions, returns, tail calls...).
        let mut tu: Vec<ValId> = Vec::new();
        match &blk.term {
            SsaTerm::Jump { .. } => {}
            SsaTerm::Branch { cond, .. } => tu.push(*cond),
            SsaTerm::Switch { val, .. } => tu.push(*val),
            other => term_uses(other, &mut tu),
        }
        bs_mark_bad(&cand, &mut parent, &mut bad, &tu);
        b += 1;
    }
    // Single live context per web: nothing of the web is live across a creating start.
    match cached {
        Some(lv) => reject_overlapping_webs(f, lv, &cand, &mut parent, &mut bad),
        None => {
            let lv = compute_liveness(f);
            reject_overlapping_webs(f, &lv, &cand, &mut parent, &mut bad);
        }
    }
    // Dense ids for the good webs.
    let mut id_of_root: Vec<u32> = Vec::new();
    id_of_root.resize(nv, BS_WEB_NONE);
    let mut web: Vec<u32> = Vec::new();
    web.resize(nv, BS_WEB_NONE);
    let mut count = 0u32;
    v = 0;
    while v < nv {
        if cand[v] {
            let r = uf_find(&mut parent, v as u32) as usize;
            if !bad[r] {
                if id_of_root[r] == BS_WEB_NONE {
                    id_of_root[r] = count;
                    count += 1;
                }
                web[v] = id_of_root[r];
            }
        }
        v += 1;
    }
    BsWebs { web, count }
}

fn has_bs_start(instrs: &[SsaInstr]) -> bool {
    let mut k = 0;
    while k < instrs.len() {
        if let SsaInstr::Prim {
            op: PrimOp::BsStartMatch,
            ..
        } = &instrs[k]
        {
            return true;
        }
        k += 1;
    }
    false
}

fn reject_start_overlap(
    f: &SsaFunction,
    det: &BlockLive,
    b: usize,
    k: usize,
    cand: &[bool],
    parent: &mut [u32],
    bad: &mut [bool],
) {
    let SsaInstr::Prim {
        op: PrimOp::BsStartMatch,
        dsts,
        args,
        ..
    } = &f.blocks[b].instrs[k]
    else {
        return;
    };
    if dsts.len() != 1 || !cand[dsts[0].0 as usize] || cand[args[0].0 as usize] {
        return;
    }
    let r = uf_find(parent, dsts[0].0);
    let across = across_set(f, det, b, k);
    let mut a = 0;
    while a < across.len() {
        let x = across[a].0;
        if cand[x as usize] && uf_find(parent, x) == r {
            bad[r as usize] = true;
        }
        a += 1;
    }
}

fn reject_block_overlaps(
    f: &SsaFunction,
    lv: &Liveness,
    b: usize,
    cand: &[bool],
    parent: &mut [u32],
    bad: &mut [bool],
) {
    let instrs = &f.blocks[b].instrs;
    if !has_bs_start(instrs) {
        return;
    }
    let det = block_live_detail(f, lv, b);
    let mut k = 0;
    while k < instrs.len() {
        reject_start_overlap(f, &det, b, k, cand, parent, bad);
        k += 1;
    }
}

fn reject_overlapping_webs(
    f: &SsaFunction,
    lv: &Liveness,
    cand: &[bool],
    parent: &mut [u32],
    bad: &mut [bool],
) {
    let mut b = 0;
    while b < f.blocks.len() {
        reject_block_overlaps(f, lv, b, cand, parent, bad);
        b += 1;
    }
}

/// Arguments of the `a`-th successor edge of a terminator (`term_succs` order).
fn edge_args_to(t: &SsaTerm, a: usize) -> Vec<ValId> {
    match t {
        SsaTerm::Jump { args, .. } => args.clone(),
        SsaTerm::Branch {
            then_args,
            else_args,
            ..
        } => {
            if a == 0 {
                then_args.clone()
            } else {
                else_args.clone()
            }
        }
        SsaTerm::Switch {
            cases,
            default_args,
            ..
        } => {
            if a < cases.len() {
                cases[a].args.clone()
            } else {
                default_args.clone()
            }
        }
        _ => Vec::new(),
    }
}

/// Classification of a binary-match primitive on an inline web: `(class, safepoints)`, or
/// `None` when the instruction is not one (generic runtime primitive or other instruction).
/// * creating `BsStartMatch`: register-saving call of `beamrt_bs_start_match` on the main
///   path (+ a cold fallback through the generic runtime for runtime match contexts):
///   4 safepoints; a resuming start (operand in the web) is the identity;
/// * position / ensure / test primitives: inline, no safepoint;
/// * `bs_get` / `bs_skip`: inline fast path (byte-aligned 8/16/32-bit integers), cold slow
///   path `beamrt_bs_match`; other kinds and `bs_get_tail` always call `beamrt_bs_match`
///   with live registers saved (1 safepoint, never forces spills).
pub fn bs_inline_class(webs: &BsWebs, i: &SsaInstr) -> Option<(PrimClass, u32)> {
    if webs.count == 0 {
        return None;
    }
    match i {
        SsaInstr::Prim {
            op, args, dsts, ..
        } => {
            if !is_bs_op(op) {
                None
            } else {
                match op {
                    PrimOp::BsStartMatch => {
                        if dsts.len() == 1 && webs.of(dsts[0]) != BS_WEB_NONE {
                            if args.len() == 1 && webs.of(args[0]) != BS_WEB_NONE {
                                Some((PrimClass::Pure, 0))
                            } else {
                                Some((PrimClass::Cold, 4))
                            }
                        } else {
                            None
                        }
                    }
                    _ => {
                        if !args.is_empty() && webs.of(args[0]) != BS_WEB_NONE {
                            match op {
                                // Skips advance the offset inline (`mach::sel_bs_skip`).
                                PrimOp::BsSkip { .. } => Some((PrimClass::Pure, 0)),
                                PrimOp::BsGet { .. } | PrimOp::BsGetTail => {
                                    Some((PrimClass::Cold, 1))
                                }
                                _ => Some((PrimClass::Pure, 0)),
                            }
                        } else {
                            None
                        }
                    }
                }
            }
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// Liveness.
// ---------------------------------------------------------------------------------------------
//
// Sparse representation (Track 10A): every live set is a sorted, duplicate-free `ValId`
// list, so liveness and its per-instruction detail cost O(blocks + instructions + live
// volume) instead of O(blocks · values / 64) bitset words per block and per instruction
// (quadratic on large `select_val` / binary-match functions and long EEx templates).

/// Block-level live-in sets (block parameters excluded) as sorted lists: the live-in values
/// of block `b` are `vals[start[b] .. start[b + 1]]`, ascending.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Liveness {
    pub start: Vec<u32>,
    pub vals: Vec<ValId>,
}

impl Liveness {
    /// Live-in values of block `b` (ascending).
    pub fn live_in(&self, b: usize) -> &[ValId] {
        &self.vals[self.start[b] as usize..self.start[b + 1] as usize]
    }

    /// Is `v` live into block `b`?
    pub fn contains(&self, b: usize, v: ValId) -> bool {
        sorted_contains(self.live_in(b), v)
    }
}

/// Binary search in a sorted list.
pub fn sorted_contains(s: &[ValId], v: ValId) -> bool {
    let mut lo = 0usize;
    let mut hi = s.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if s[mid].0 < v.0 {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo < s.len() && s[lo].0 == v.0
}

/// Sorted union (duplicates removed) of two sorted, duplicate-free lists.
pub fn union_sorted(a: &[ValId], b: &[ValId]) -> Vec<ValId> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let mut i = 0;
    let mut j = 0;
    while i < a.len() || j < b.len() {
        if j >= b.len() || (i < a.len() && a[i].0 < b[j].0) {
            out.push(a[i]);
            i += 1;
        } else if i >= a.len() || b[j].0 < a[i].0 {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out
}

/// `a \ b` of two sorted, duplicate-free lists.
pub fn minus_sorted(a: &[ValId], b: &[ValId]) -> Vec<ValId> {
    let mut out = Vec::with_capacity(a.len());
    let mut i = 0;
    let mut j = 0;
    while i < a.len() {
        if j >= b.len() || a[i].0 < b[j].0 {
            out.push(a[i]);
            i += 1;
        } else if b[j].0 < a[i].0 {
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
    out
}

/// Sort `vs` ascending and drop duplicates (bottom-up merge sort; operand lists are short,
/// but a huge `MakeTuple` / `Prim` must not go quadratic).
pub fn sort_dedup_vals(vs: &[ValId]) -> Vec<ValId> {
    let n = vs.len();
    let mut cur: Vec<ValId> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        cur.push(vs[i]);
        i += 1;
    }
    let mut width = 1usize;
    while width < n {
        let mut next: Vec<ValId> = Vec::with_capacity(n);
        let mut lo = 0usize;
        while lo < n {
            let mid = if lo + width < n { lo + width } else { n };
            let hi = if lo + 2 * width < n { lo + 2 * width } else { n };
            let mut a = lo;
            let mut b = mid;
            while a < mid || b < hi {
                if b >= hi || (a < mid && cur[a].0 <= cur[b].0) {
                    next.push(cur[a]);
                    a += 1;
                } else {
                    next.push(cur[b]);
                    b += 1;
                }
            }
            lo = hi;
        }
        cur = next;
        width *= 2;
    }
    let mut out: Vec<ValId> = Vec::with_capacity(n);
    i = 0;
    while i < n {
        if i == 0 || cur[i].0 != cur[i - 1].0 {
            out.push(cur[i]);
        }
        i += 1;
    }
    out
}

/// Per-instruction liveness of one block (sorted lists).
/// For instruction `k` of an `n`-instruction block:
/// - `before(k)`: live immediately before `k` (`before(n)` = live before the terminator),
/// - `after(k)`: live on the fall-through path immediately after `k`,
/// - `side(k)`: live-in of `k`'s side-exit target (empty when none).
///
/// Values that must survive `k` itself are `(after(k) \ defs(k)) ∪ side(k)` (`across_set`).
/// Lists are stored in generation (backward) order: list `i` of `before` is point `n - i`,
/// list `i` of `after` / `side` is instruction `n - 1 - i`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockLive {
    pub n: usize,
    pub before_at: Vec<u32>,
    pub before_vals: Vec<ValId>,
    pub after_at: Vec<u32>,
    pub after_vals: Vec<ValId>,
    pub side_at: Vec<u32>,
    pub side_vals: Vec<ValId>,
}

impl BlockLive {
    pub fn empty() -> BlockLive {
        BlockLive {
            n: 0,
            before_at: Vec::new(),
            before_vals: Vec::new(),
            after_at: Vec::new(),
            after_vals: Vec::new(),
            side_at: Vec::new(),
            side_vals: Vec::new(),
        }
    }

    pub fn before(&self, k: usize) -> &[ValId] {
        let i = self.n - k;
        &self.before_vals[self.before_at[i] as usize..self.before_at[i + 1] as usize]
    }

    pub fn after(&self, k: usize) -> &[ValId] {
        let i = self.n - 1 - k;
        &self.after_vals[self.after_at[i] as usize..self.after_at[i + 1] as usize]
    }

    pub fn side(&self, k: usize) -> &[ValId] {
        let i = self.n - 1 - k;
        &self.side_vals[self.side_at[i] as usize..self.side_at[i + 1] as usize]
    }
}

fn push_list(at: &mut Vec<u32>, vals: &mut Vec<ValId>, l: &[ValId]) {
    let mut i = 0;
    while i < l.len() {
        vals.push(l[i]);
        i += 1;
    }
    at.push(vals.len() as u32);
}

fn merge_live_uses(cur: Vec<ValId>, uses: &[ValId]) -> Vec<ValId> {
    if uses.is_empty() {
        cur
    } else {
        union_sorted(&cur, &sort_dedup_vals(uses))
    }
}

pub fn block_live_detail(f: &SsaFunction, lv: &Liveness, b: usize) -> BlockLive {
    let blk = &f.blocks[b];
    let n = blk.instrs.len();
    let mut det = BlockLive::empty();
    det.n = n;
    det.before_at.push(0);
    det.after_at.push(0);
    det.side_at.push(0);
    let mut cur: Vec<ValId> = Vec::new();
    let mut succs = Vec::new();
    term_succs(&blk.term, &mut succs);
    let mut s = 0;
    while s < succs.len() {
        let li = lv.live_in(succs[s].0 as usize);
        if !li.is_empty() {
            cur = union_sorted(&cur, li);
        }
        s += 1;
    }
    let mut tu = Vec::new();
    term_uses(&blk.term, &mut tu);
    cur = merge_live_uses(cur, &tu);
    push_list(&mut det.before_at, &mut det.before_vals, &cur);
    let mut k = n;
    while k > 0 {
        k -= 1;
        let ins = &blk.instrs[k];
        push_list(&mut det.after_at, &mut det.after_vals, &cur);
        let mut defs = Vec::new();
        instr_defs(ins, &mut defs);
        if !defs.is_empty() {
            cur = minus_sorted(&cur, &sort_dedup_vals(&defs));
        }
        if let Some(t) = instr_side_exit(ins) {
            let li = lv.live_in(t.0 as usize);
            push_list(&mut det.side_at, &mut det.side_vals, li);
            if !li.is_empty() {
                cur = union_sorted(&cur, li);
            }
        } else {
            push_list(&mut det.side_at, &mut det.side_vals, &[]);
        }
        let mut uses = Vec::new();
        instr_uses(ins, &mut uses);
        cur = merge_live_uses(cur, &uses);
        push_list(&mut det.before_at, &mut det.before_vals, &cur);
    }
    det
}

/// Scratch buffers of `block_live_in_into` (reused across blocks and fixpoint rounds).
struct LiveScratch {
    cur: Vec<u64>,
    succs: Vec<BlockId>,
    vals: Vec<ValId>,
}

/// One block's live-in bitset (dense reference transfer): successor live-ins and terminator
/// uses, then per instruction (backwards): kill defs, add the side-exit target's live-in, add
/// uses; finally drop the block parameters.
fn block_live_in_into(f: &SsaFunction, live_in: &[u64], words: usize, b: usize, sc: &mut LiveScratch) {
    let blk = &f.blocks[b];
    let mut w = 0;
    while w < words {
        sc.cur[w] = 0;
        w += 1;
    }
    sc.succs.resize(0, BlockId(0));
    term_succs(&blk.term, &mut sc.succs);
    let mut s = 0;
    while s < sc.succs.len() {
        bs_or_into(&mut sc.cur, 0, live_in, (sc.succs[s].0 as usize) * words, words);
        s += 1;
    }
    sc.vals.resize(0, ValId(0));
    term_uses(&blk.term, &mut sc.vals);
    let mut u = 0;
    while u < sc.vals.len() {
        bs_set(&mut sc.cur, 0, sc.vals[u].0);
        u += 1;
    }
    let mut k = blk.instrs.len();
    while k > 0 {
        k -= 1;
        let ins = &blk.instrs[k];
        sc.vals.resize(0, ValId(0));
        instr_defs(ins, &mut sc.vals);
        let mut d = 0;
        while d < sc.vals.len() {
            bs_clear(&mut sc.cur, 0, sc.vals[d].0);
            d += 1;
        }
        if let Some(t) = instr_side_exit(ins) {
            bs_or_into(&mut sc.cur, 0, live_in, (t.0 as usize) * words, words);
        }
        sc.vals.resize(0, ValId(0));
        instr_uses(ins, &mut sc.vals);
        let mut j = 0;
        while j < sc.vals.len() {
            bs_set(&mut sc.cur, 0, sc.vals[j].0);
            j += 1;
        }
    }
    let params = &blk.params;
    let mut p = 0;
    while p < params.len() {
        bs_clear(&mut sc.cur, 0, params[p].0);
        p += 1;
    }
}

/// Reference liveness: iterative backward dataflow over dense bitsets to the least fixpoint
/// (O(rounds · blocks · values / 64)). `compute_liveness` returns exactly this solution; it
/// is used directly for functions outside the sparse solver's preconditions (a value defined
/// more than once, or an out-of-range value / block id) and by the equivalence tests.
pub fn compute_liveness_reference(f: &SsaFunction) -> Liveness {
    let words = (f.val_types.len() + 63) / 64;
    let nb = f.blocks.len();
    let mut live_in = zeros(nb * words);
    let mut sc = LiveScratch {
        cur: zeros(words),
        succs: Vec::new(),
        vals: Vec::new(),
    };
    let mut changed = true;
    while changed {
        changed = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            block_live_in_into(f, &live_in, words, b, &mut sc);
            let mut w = 0;
            while w < words {
                if live_in[b * words + w] != sc.cur[w] {
                    live_in[b * words + w] = sc.cur[w];
                    changed = true;
                }
                w += 1;
            }
        }
    }
    let mut out = Liveness {
        start: Vec::with_capacity(nb + 1),
        vals: Vec::new(),
    };
    out.start.push(0);
    let mut b = 0;
    while b < nb {
        let mut w = 0;
        while w < words {
            let mut bits = live_in[b * words + w];
            let mut bit = 0u32;
            while bits != 0 {
                if (bits & 1) == 1 {
                    out.vals.push(ValId((w as u32) * 64 + bit));
                }
                bits >>= 1;
                bit += 1;
            }
            w += 1;
        }
        out.start.push(out.vals.len() as u32);
        b += 1;
    }
    out
}

const NO_DEF: u32 = u32::MAX;

fn record_live_def(
    def_block: &mut [u32],
    def_pos: &mut [u32],
    nv: usize,
    v: usize,
    block: u32,
    instr: Option<u32>,
) -> bool {
    if v >= nv || def_block[v] != NO_DEF {
        return false;
    }
    def_block[v] = block;
    def_pos[v] = match instr {
        Some(k) => k + 1,
        None => 0,
    };
    true
}

/// Are all value / block ids of `f` in range and every value defined at most once?
/// Records each value's defining block and position (`0` = block parameter, `k + 1` =
/// instruction `k`).
fn sparse_live_ok(f: &SsaFunction, def_block: &mut [u32], def_pos: &mut [u32]) -> bool {
    let nv = f.val_types.len();
    let nb = f.blocks.len();
    let mut ok = true;
    let mut b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let mut p = 0;
        while p < blk.params.len() {
            ok &= record_live_def(def_block, def_pos, nv, blk.params[p].0 as usize, b as u32, None);
            p += 1;
        }
        let mut vals = Vec::new();
        let mut k = 0;
        while k < blk.instrs.len() {
            vals.resize(0, ValId(0));
            instr_defs(&blk.instrs[k], &mut vals);
            let mut d = 0;
            while d < vals.len() {
                ok &= record_live_def(
                    def_block, def_pos, nv, vals[d].0 as usize, b as u32, Some(k as u32),
                );
                d += 1;
            }
            vals.resize(0, ValId(0));
            instr_uses(&blk.instrs[k], &mut vals);
            d = 0;
            while d < vals.len() {
                if vals[d].0 as usize >= nv {
                    ok = false;
                }
                d += 1;
            }
            if let Some(t) = instr_side_exit(&blk.instrs[k]) {
                if t.0 as usize >= nb {
                    ok = false;
                }
            }
            k += 1;
        }
        vals.resize(0, ValId(0));
        term_uses(&blk.term, &mut vals);
        let mut u = 0;
        while u < vals.len() {
            if vals[u].0 as usize >= nv {
                ok = false;
            }
            u += 1;
        }
        let mut succs = Vec::new();
        term_succs(&blk.term, &mut succs);
        let mut s = 0;
        while s < succs.len() {
            if succs[s].0 as usize >= nb {
                ok = false;
            }
            s += 1;
        }
        b += 1;
    }
    ok
}

/// Is a requirement "`v` live at position `pos` of block `q`" killed by `v`'s definition
/// before that position (a parameter of `q`, or an instruction of `q` before `pos`)?
fn killed_at(def_block: &[u32], def_pos: &[u32], v: usize, q: u32, pos: u32) -> bool {
    def_block[v] == q && def_pos[v] <= pos
}

fn collect_live_uses_at(blk: &crate::ssa::SsaBlock, k: usize, vals: &mut Vec<ValId>) {
    if k < blk.instrs.len() {
        instr_uses(&blk.instrs[k], vals);
    } else {
        term_uses(&blk.term, vals);
    }
}

/// Block-level liveness (the least fixpoint of the backward dataflow of
/// `compute_liveness_reference`), computed sparsely by path exploration: from every
/// upward-exposed use, walk predecessor edges (normal edges at the predecessor's terminator,
/// side exits at their instruction) until the value's definition kills it. Each `(value,
/// block)` live-in pair is visited once: O(blocks + edges + instructions + live volume).
pub fn compute_liveness(f: &SsaFunction) -> Liveness {
    let nv = f.val_types.len();
    let nb = f.blocks.len();
    let mut def_block: Vec<u32> = Vec::new();
    def_block.resize(nv, NO_DEF);
    let mut def_pos: Vec<u32> = Vec::new();
    def_pos.resize(nv, 0);
    if !sparse_live_ok(f, &mut def_block, &mut def_pos) {
        return compute_liveness_reference(f);
    }
    // Predecessor edges (CSR by target): `(pred, position in pred)`.
    let mut pcount: Vec<u32> = Vec::new();
    pcount.resize(nb + 1, 0);
    let mut succs = Vec::new();
    let mut b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        succs.resize(0, BlockId(0));
        term_succs(&blk.term, &mut succs);
        let mut s = 0;
        while s < succs.len() {
            pcount[succs[s].0 as usize + 1] += 1;
            s += 1;
        }
        let mut k = 0;
        while k < blk.instrs.len() {
            if let Some(t) = instr_side_exit(&blk.instrs[k]) {
                pcount[t.0 as usize + 1] += 1;
            }
            k += 1;
        }
        b += 1;
    }
    let mut c = 0;
    while c < nb {
        pcount[c + 1] += pcount[c];
        c += 1;
    }
    let mut pfill: Vec<u32> = Vec::new();
    pfill.resize(nb, 0);
    c = 0;
    while c < nb {
        pfill[c] = pcount[c];
        c += 1;
    }
    let ne = pcount[nb] as usize;
    let mut pred: Vec<u32> = Vec::new();
    pred.resize(ne, 0);
    let mut ppos: Vec<u32> = Vec::new();
    ppos.resize(ne, 0);
    b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let n = blk.instrs.len() as u32;
        succs.resize(0, BlockId(0));
        term_succs(&blk.term, &mut succs);
        let mut s = 0;
        while s < succs.len() {
            let t = succs[s].0 as usize;
            let at = pfill[t] as usize;
            pred[at] = b as u32;
            ppos[at] = n;
            pfill[t] += 1;
            s += 1;
        }
        let mut k = 0;
        while k < blk.instrs.len() {
            if let Some(t) = instr_side_exit(&blk.instrs[k]) {
                let at = pfill[t.0 as usize] as usize;
                pred[at] = b as u32;
                ppos[at] = k as u32;
                pfill[t.0 as usize] += 1;
            }
            k += 1;
        }
        b += 1;
    }
    // Upward-exposed uses (CSR by value): blocks where the value is live on entry.
    let mut seed_v: Vec<u32> = Vec::new();
    let mut seed_b: Vec<u32> = Vec::new();
    let mut vals = Vec::new();
    b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k <= blk.instrs.len() {
            vals.resize(0, ValId(0));
            collect_live_uses_at(blk, k, &mut vals);
            let mut u = 0;
            while u < vals.len() {
                let v = vals[u].0 as usize;
                if !killed_at(&def_block, &def_pos, v, b as u32, k as u32) {
                    seed_v.push(v as u32);
                    seed_b.push(b as u32);
                }
                u += 1;
            }
            k += 1;
        }
        b += 1;
    }
    let mut scount: Vec<u32> = Vec::new();
    scount.resize(nv + 1, 0);
    let mut i = 0;
    while i < seed_v.len() {
        scount[seed_v[i] as usize + 1] += 1;
        i += 1;
    }
    c = 0;
    while c < nv {
        scount[c + 1] += scount[c];
        c += 1;
    }
    let mut sfill: Vec<u32> = Vec::new();
    sfill.resize(nv, 0);
    c = 0;
    while c < nv {
        sfill[c] = scount[c];
        c += 1;
    }
    let mut seeds: Vec<u32> = Vec::new();
    seeds.resize(seed_v.len(), 0);
    i = 0;
    while i < seed_v.len() {
        let v = seed_v[i] as usize;
        seeds[sfill[v] as usize] = seed_b[i];
        sfill[v] += 1;
        i += 1;
    }
    // Path exploration, value by value (so each block's list comes out ascending).
    let mut mark: Vec<u32> = Vec::new();
    mark.resize(nb, 0);
    let mut stack: Vec<u32> = Vec::new();
    let mut pair_b: Vec<u32> = Vec::new();
    let mut pair_v: Vec<u32> = Vec::new();
    let mut v = 0;
    while v < nv {
        let tag = (v as u32) + 1;
        let mut sp = 0usize;
        let mut q = scount[v] as usize;
        while q < scount[v + 1] as usize {
            let sb = seeds[q] as usize;
            if mark[sb] != tag {
                mark[sb] = tag;
                pair_b.push(sb as u32);
                pair_v.push(v as u32);
                if sp < stack.len() {
                    stack[sp] = sb as u32;
                } else {
                    stack.push(sb as u32);
                }
                sp += 1;
            }
            q += 1;
        }
        while sp > 0 {
            sp -= 1;
            let p = stack[sp] as usize;
            let mut e = pcount[p] as usize;
            while e < pcount[p + 1] as usize {
                let qb = pred[e];
                if !killed_at(&def_block, &def_pos, v, qb, ppos[e]) && mark[qb as usize] != tag {
                    mark[qb as usize] = tag;
                    pair_b.push(qb);
                    pair_v.push(v as u32);
                    if sp < stack.len() {
                        stack[sp] = qb;
                    } else {
                        stack.push(qb);
                    }
                    sp += 1;
                }
                e += 1;
            }
        }
        v += 1;
    }
    // CSR by block (stable counting sort keeps values ascending per block).
    let mut start: Vec<u32> = Vec::new();
    start.resize(nb + 1, 0);
    i = 0;
    while i < pair_b.len() {
        start[pair_b[i] as usize + 1] += 1;
        i += 1;
    }
    c = 0;
    while c < nb {
        start[c + 1] += start[c];
        c += 1;
    }
    let mut fill: Vec<u32> = Vec::new();
    fill.resize(nb, 0);
    c = 0;
    while c < nb {
        fill[c] = start[c];
        c += 1;
    }
    let mut out: Vec<ValId> = Vec::new();
    out.resize(pair_b.len(), ValId(0));
    i = 0;
    while i < pair_b.len() {
        let pb = pair_b[i] as usize;
        out[fill[pb] as usize] = ValId(pair_v[i]);
        fill[pb] += 1;
        i += 1;
    }
    Liveness { start, vals: out }
}

/// `(after(k) \ defs(k)) ∪ side(k)` — the values that must survive instruction `k` (sorted).
pub fn across_set(f: &SsaFunction, det: &BlockLive, b: usize, k: usize) -> Vec<ValId> {
    let mut defs = Vec::new();
    instr_defs(&f.blocks[b].instrs[k], &mut defs);
    let after = det.after(k);
    let side = det.side(k);
    if defs.is_empty() {
        if side.is_empty() {
            let mut out = Vec::with_capacity(after.len());
            let mut i = 0;
            while i < after.len() {
                out.push(after[i]);
                i += 1;
            }
            out
        } else {
            union_sorted(after, side)
        }
    } else {
        union_sorted(&minus_sorted(after, &sort_dedup_vals(&defs)), side)
    }
}

// ---------------------------------------------------------------------------------------------
// Structural verification.
// ---------------------------------------------------------------------------------------------

fn check_val(f: &SsaFunction, v: ValId) -> bool {
    (v.0 as usize) < f.val_types.len()
}

fn check_vals(f: &SsaFunction, vs: &[ValId]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < vs.len() {
        if !check_val(f, vs[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn check_edge(f: &SsaFunction, target: BlockId, nargs: usize) -> bool {
    let t = target.0 as usize;
    if t >= f.blocks.len() {
        false
    } else {
        f.blocks[t].params.len() == nargs
    }
}

fn verify_block_shape(f: &SsaFunction, b: usize, def_count: &mut [u8]) -> Result<(), CompileError> {
    let blk = &f.blocks[b];
    if blk.id.0 as usize != b {
        return Err(err("block id does not match its index"));
    }
    if !check_vals(f, &blk.params) {
        return Err(err("block parameter out of range"));
    }
    let mut p = 0;
    while p < blk.params.len() {
        def_count[blk.params[p].0 as usize] += 1;
        p += 1;
    }
    let mut k = 0;
    let mut ok = true;
    while k < blk.instrs.len() {
        let ins = &blk.instrs[k];
        let mut defs = Vec::new();
        instr_defs(ins, &mut defs);
        let mut uses = Vec::new();
        instr_uses(ins, &mut uses);
        if !check_vals(f, &defs) || !check_vals(f, &uses) {
            ok = false;
        } else {
            let mut d = 0;
            while d < defs.len() {
                let slot = defs[d].0 as usize;
                if def_count[slot] < 255 {
                    def_count[slot] += 1;
                }
                d += 1;
            }
        }
        if let Some(t) = instr_side_exit(ins) {
            if !check_edge(f, t, 0) {
                ok = false;
            }
        }
        k += 1;
    }
    if !ok {
        return Err(err("instruction operand or side-exit target invalid"));
    }
    let mut tu = Vec::new();
    term_uses(&blk.term, &mut tu);
    if !check_vals(f, &tu) {
        return Err(err("terminator operand out of range"));
    }
    match &blk.term {
        SsaTerm::Jump { target, args } => {
            if !check_edge(f, *target, args.len()) {
                return Err(err("jump target/arity mismatch"));
            }
        }
        SsaTerm::Branch {
            then_bb,
            then_args,
            else_bb,
            else_args,
            ..
        } => {
            if !check_edge(f, *then_bb, then_args.len())
                || !check_edge(f, *else_bb, else_args.len())
            {
                return Err(err("branch target/arity mismatch"));
            }
        }
        SsaTerm::Switch {
            cases,
            default,
            default_args,
            ..
        } => {
            let mut ok = check_edge(f, *default, default_args.len());
            let mut c = 0;
            while c < cases.len() {
                if !check_edge(f, cases[c].target, cases[c].args.len()) {
                    ok = false;
                }
                c += 1;
            }
            if !ok {
                return Err(err("switch target/arity mismatch"));
            }
        }
        _ => {}
    }
    Ok(())
}

/// Structural well-formedness of a function (O(N)).
pub fn verify_function_shape(f: &SsaFunction) -> Result<(), CompileError> {
    if f.blocks.is_empty() {
        return Err(err("function has no blocks"));
    }
    if f.blocks[0].params.len() != f.param_types.len() {
        return Err(err("entry block parameters do not match param_types"));
    }
    let mut def_count: Vec<u8> = Vec::new();
    def_count.resize(f.val_types.len(), 0);
    let mut b = 0;
    while b < f.blocks.len() {
        verify_block_shape(f, b, &mut def_count)?;
        b += 1;
    }
    let mut p = 0;
    let mut ok = true;
    while p < f.param_types.len() {
        if val_type(f, f.blocks[0].params[p]) != f.param_types[p] {
            ok = false;
        }
        p += 1;
    }
    if !ok {
        return Err(err("entry parameter type mismatch"));
    }
    let mut v = 0;
    while v < def_count.len() {
        if def_count[v] > 1 {
            ok = false;
        }
        v += 1;
    }
    if !ok {
        return Err(err("value defined more than once (not SSA)"));
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Soft real-time: every CFG cycle must contain a RedsCheck.
// ---------------------------------------------------------------------------------------------

/// Flat CFG edge list: `(from, to, exit_index)` where `exit_index` is the instruction index of a
/// side exit or `instrs.len()` for terminator edges.
struct EdgeList {
    from: Vec<u32>,
    to: Vec<u32>,
    exit: Vec<u32>,
}

fn collect_block_edges(blk: &SsaBlock, b: usize, e: &mut EdgeList) {
    let mut k = 0;
    while k < blk.instrs.len() {
        if let Some(t) = instr_side_exit(&blk.instrs[k]) {
            e.from.push(b as u32);
            e.to.push(t.0);
            e.exit.push(k as u32);
        }
        k += 1;
    }
    let mut succs = Vec::new();
    term_succs(&blk.term, &mut succs);
    let mut s = 0;
    while s < succs.len() {
        e.from.push(b as u32);
        e.to.push(succs[s].0);
        e.exit.push(blk.instrs.len() as u32);
        s += 1;
    }
}

fn collect_edges(f: &SsaFunction) -> EdgeList {
    let mut e = EdgeList {
        from: Vec::new(),
        to: Vec::new(),
        exit: Vec::new(),
    };
    let mut b = 0;
    while b < f.blocks.len() {
        collect_block_edges(&f.blocks[b], b, &mut e);
        b += 1;
    }
    e
}

/// Index of the first `RedsCheck` in a block (`u32::MAX` when none).
fn first_reds_check(blk: &SsaBlock) -> u32 {
    let mut k = 0;
    let mut found = u32::MAX;
    while k < blk.instrs.len() {
        if found == u32::MAX {
            if let SsaInstr::RedsCheck { cost } = &blk.instrs[k] {
                if *cost > 0 {
                    found = k as u32;
                }
            }
        }
        k += 1;
    }
    found
}

fn checked_first_reds(f: &SsaFunction) -> Result<Vec<u32>, CompileError> {
    let mut first = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        if blk.instrs.len() > u32::MAX as usize {
            return Err(err("block instruction count exceeds u32::MAX"));
        }
        first.push(first_reds_check(blk));
        b += 1;
    }
    Ok(first)
}

/// Independent checker: an edge `b -> s` leaving `b` at exit index `x` is *charged* when `b`
/// executes a `RedsCheck` (cost > 0) at an index `< x` (or `<= x` for terminator edges) on the
/// way. Every CFG cycle must contain a charged edge, i.e. the graph of uncharged edges must be
/// acyclic (Kahn's algorithm, O(V + E)).
pub fn verify_cycle_reductions(f: &SsaFunction) -> Result<(), CompileError> {
    let nb = f.blocks.len();
    let first = checked_first_reds(f)?;
    let e = collect_edges(f);
    // Uncharged edges only.
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(nb, 0);
    let mut out_start: Vec<u32> = Vec::new();
    out_start.resize(nb + 1, 0);
    let mut keep: Vec<bool> = Vec::new();
    let mut i = 0;
    while i < e.from.len() {
        let charged = first[e.from[i] as usize] < e.exit[i];
        keep.push(!charged);
        if !charged {
            indeg[e.to[i] as usize] += 1;
            out_start[e.from[i] as usize + 1] += 1;
        }
        i += 1;
    }
    let mut c = 0;
    while c < nb {
        out_start[c + 1] += out_start[c];
        c += 1;
    }
    let mut fill: Vec<u32> = Vec::new();
    fill.resize(nb, 0);
    let mut adj: Vec<u32> = Vec::new();
    adj.resize(out_start[nb] as usize, 0);
    i = 0;
    while i < e.from.len() {
        if keep[i] {
            let fr = e.from[i] as usize;
            adj[(out_start[fr] + fill[fr]) as usize] = e.to[i];
            fill[fr] += 1;
        }
        i += 1;
    }
    let mut queue: Vec<u32> = Vec::new();
    let mut b = 0;
    while b < nb {
        if indeg[b] == 0 {
            queue.push(b as u32);
        }
        b += 1;
    }
    let mut head = 0;
    while head < queue.len() {
        let n = queue[head] as usize;
        head += 1;
        let mut j = out_start[n] as usize;
        while j < out_start[n + 1] as usize {
            let t = adj[j] as usize;
            indeg[t] -= 1;
            if indeg[t] == 0 {
                queue.push(t as u32);
            }
            j += 1;
        }
    }
    if queue.len() != nb {
        return Err(err(
            "CFG cycle without a reduction check (soft real-time violation)",
        ));
    }
    Ok(())
}

/// Total cost of the charging (`cost > 0`) `RedsCheck`s of a block.
fn block_reds_cost(blk: &SsaBlock) -> u32 {
    let mut total: u32 = 0;
    let mut k = 0;
    while k < blk.instrs.len() {
        if let SsaInstr::RedsCheck { cost } = &blk.instrs[k] {
            total = total.saturating_add(*cost);
        }
        k += 1;
    }
    total
}

/// The block's instructions with every charging `RedsCheck` removed and, when `cost > 0`, one
/// `RedsCheck { cost }` placed first.
fn hoist_reds(blk: &SsaBlock, cost: u32) -> Vec<SsaInstr> {
    let old = &blk.instrs;
    let mut ni = Vec::with_capacity(old.len() + 1);
    if cost > 0 {
        ni.push(SsaInstr::RedsCheck { cost });
    }
    let mut k = 0;
    while k < old.len() {
        let charging = match &old[k] {
            SsaInstr::RedsCheck { cost } => *cost > 0,
            _ => false,
        };
        if !charging {
            ni.push(old[k].clone());
        }
        k += 1;
    }
    ni
}

/// Soft-RT placement of reduction checks, at most one per block:
/// 1. every block's charging `RedsCheck`s are coalesced into a single check of the summed cost
///    at the start of the block (moving a check earlier only charges more edges; the total
///    reduction count of every path is unchanged);
/// 2. the entry block charges one reduction when it had no check (one reduction per call,
///    covering call-graph cycles such as recursion and tail calls);
/// 3. a check of cost 1 is added only at the targets of DFS retreating edges of the graph of
///    *uncharged* edges, i.e. only cycles that no existing check covers get a new one.
///
/// So a loop whose header (or any body block) already charges, e.g. the checks `opt::tco` and
/// `opt::spec` place, gets no second check per iteration.
pub fn insert_cycle_reductions(f: &SsaFunction) -> SsaFunction {
    let nb = f.blocks.len();
    let mut cost: Vec<u32> = Vec::new();
    cost.resize(nb, 0);
    let mut b = 0;
    while b < nb {
        cost[b] = block_reds_cost(&f.blocks[b]);
        b += 1;
    }
    if nb > 0 && cost[0] == 0 {
        cost[0] = INSERTED_REDS_COST;
    }
    // After step 1 a block charges all of its out-edges iff `cost > 0`.
    let e = collect_edges(f);
    let mut out_start: Vec<u32> = Vec::new();
    out_start.resize(nb + 1, 0);
    let mut i = 0;
    while i < e.from.len() {
        if cost[e.from[i] as usize] == 0 {
            out_start[e.from[i] as usize + 1] += 1;
        }
        i += 1;
    }
    let mut c = 0;
    while c < nb {
        out_start[c + 1] += out_start[c];
        c += 1;
    }
    let mut fill: Vec<u32> = Vec::new();
    fill.resize(nb, 0);
    let mut adj: Vec<u32> = Vec::new();
    adj.resize(out_start[nb] as usize, 0);
    i = 0;
    while i < e.from.len() {
        let fr = e.from[i] as usize;
        if cost[fr] == 0 {
            adj[(out_start[fr] + fill[fr]) as usize] = e.to[i];
            fill[fr] += 1;
        }
        i += 1;
    }
    let mut needs: Vec<bool> = Vec::new();
    needs.resize(nb, false);
    // Iterative DFS over uncharged edges (0 = white, 1 = on stack, 2 = done).
    let mut color: Vec<u8> = Vec::new();
    color.resize(nb, 0);
    let mut st_node: Vec<u32> = Vec::new();
    st_node.resize(nb + 1, 0);
    let mut st_edge: Vec<u32> = Vec::new();
    st_edge.resize(nb + 1, 0);
    let mut root = 0;
    while root < nb {
        if color[root] == 0 {
            let mut sp = 1;
            st_node[0] = root as u32;
            st_edge[0] = out_start[root];
            color[root] = 1;
            while sp > 0 {
                let n = st_node[sp - 1] as usize;
                let ei = st_edge[sp - 1];
                if ei < out_start[n + 1] {
                    st_edge[sp - 1] = ei + 1;
                    let s = adj[ei as usize] as usize;
                    if color[s] == 1 {
                        needs[s] = true;
                    } else if color[s] == 0 {
                        color[s] = 1;
                        st_node[sp] = s as u32;
                        st_edge[sp] = out_start[s];
                        sp += 1;
                    }
                } else {
                    color[n] = 2;
                    sp -= 1;
                }
            }
        }
        root += 1;
    }
    let mut out = f.clone();
    b = 0;
    while b < nb {
        if needs[b] && cost[b] == 0 {
            cost[b] = INSERTED_REDS_COST;
        }
        out.blocks[b].instrs = hoist_reds(&f.blocks[b], cost[b]);
        b += 1;
    }
    out
}

// ---------------------------------------------------------------------------------------------
// Heap checks.
// ---------------------------------------------------------------------------------------------

/// Drop all incoming `HeapCheck`s and re-insert one before the first allocation of every
/// maximal run of allocations not separated by a safepoint, reserving the run's total words.
pub fn rebuild_heap_checks(f: &SsaFunction) -> Result<SsaFunction, CompileError> {
    let consts = const_table(f);
    let webs = bs_webs(f);
    rebuild_heap_checks_w(f, &consts, &webs)
}

fn rebuild_heap_checks_w(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
) -> Result<SsaFunction, CompileError> {
    let mut out = f.clone();
    let mut b = 0;
    while b < f.blocks.len() {
        out.blocks[b].instrs = rebuild_heap_block(f, &f.blocks[b], consts, webs)?;
        b += 1;
    }
    Ok(out)
}

fn rebuild_heap_block(
    f: &SsaFunction,
    block: &SsaBlock,
    consts: &[Option<u64>],
    webs: &BsWebs,
) -> Result<Vec<SsaInstr>, CompileError> {
    let old = &block.instrs;
    let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len() + 2);
    let mut hc_idx: usize = usize::MAX;
    let mut total: u64 = 0;
    let mut ok = true;
    let mut k = 0;
    while k < old.len() {
        let ins = &old[k];
        let is_hc = match ins {
            SsaInstr::HeapCheck { .. } => true,
            _ => false,
        };
        if !is_hc {
            if instr_is_safepoint_w(f, consts, webs, ins) {
                if hc_idx != usize::MAX {
                    ni[hc_idx] = SsaInstr::HeapCheck {
                        words: total as u32,
                    };
                }
                hc_idx = usize::MAX;
                total = 0;
            }
            let w = alloc_words(f, ins);
            if w > 0 {
                if hc_idx == usize::MAX {
                    hc_idx = ni.len();
                    ni.push(SsaInstr::HeapCheck { words: 0 });
                }
                total += w as u64;
                if total > MAX_HEAP_CHECK_WORDS as u64 {
                    ok = false;
                }
            }
            ni.push(ins.clone());
        }
        k += 1;
    }
    if hc_idx != usize::MAX {
        ni[hc_idx] = SsaInstr::HeapCheck {
            words: total as u32,
        };
    }
    if !ok {
        return Err(err("allocation run exceeds MAX_HEAP_CHECK_WORDS"));
    }
    Ok(ni)
}

/// Every allocation must be covered by the reservation of a preceding `HeapCheck` in the same
/// block with no intervening safepoint.
pub fn verify_heap_checks(f: &SsaFunction) -> Result<(), CompileError> {
    let webs = bs_webs(f);
    verify_heap_checks_w(f, &webs)
}

/// `verify_heap_checks` with the function's match-context webs precomputed.
pub fn verify_heap_checks_w(f: &SsaFunction, webs: &BsWebs) -> Result<(), CompileError> {
    let consts = const_table(f);
    let mut b = 0;
    let mut ok = true;
    while b < f.blocks.len() {
        ok &= heap_block_covered(f, &consts, webs, &f.blocks[b]);
        b += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(err(
            "heap allocation not covered by a HeapCheck reservation",
        ))
    }
}

fn heap_block_covered(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    block: &SsaBlock,
) -> bool {
    let mut budget = 0;
    let mut covered = true;
    let mut k = 0;
    while k < block.instrs.len() {
        let (next, fits) = heap_budget_step(f, consts, webs, &block.instrs[k], budget);
        budget = next;
        covered &= fits;
        k += 1;
    }
    covered
}

fn heap_budget_step(
    f: &SsaFunction,
    consts: &[Option<u64>],
    webs: &BsWebs,
    ins: &SsaInstr,
    budget: u64,
) -> (u64, bool) {
    if let SsaInstr::HeapCheck { words } = ins {
        return (*words as u64, true);
    }
    let available = if instr_is_safepoint_w(f, consts, webs, ins) {
        0
    } else {
        budget
    };
    let words = alloc_words(f, ins) as u64;
    if words > available {
        (available, false)
    } else {
        (available - words, true)
    }
}

// ---------------------------------------------------------------------------------------------
// Safepoints / StackMap roots.
// ---------------------------------------------------------------------------------------------

fn roots_of(f: &SsaFunction, set: &[ValId]) -> Vec<(ValId, GcRootKind)> {
    let mut roots = Vec::new();
    let mut i = 0;
    while i < set.len() {
        if let Some(kind) = gc_root_kind(val_type(f, set[i])) {
            roots.push((set[i], kind));
        }
        i += 1;
    }
    roots
}

pub fn compute_safepoints(f: &SsaFunction, lv: &Liveness) -> Vec<Safepoint> {
    let webs = bs_webs_lv(f, lv);
    compute_safepoints_w(f, lv, &webs)
}

/// `compute_safepoints` with the function's match-context webs precomputed.
pub fn compute_safepoints_w(f: &SsaFunction, lv: &Liveness, webs: &BsWebs) -> Vec<Safepoint> {
    let consts = const_table(f);
    let mut sps = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let det = block_live_detail(f, lv, b);
        let mut line = 0u32;
        let mut k = 0;
        while k < blk.instrs.len() {
            let ins = &blk.instrs[k];
            if let SsaInstr::Line { line: l } = ins {
                line = *l;
            }
            let n = instr_safepoint_count_w(f, &consts, webs, ins);
            if n > 0 {
                let across = across_set(f, &det, b, k);
                let roots = roots_of(f, &across);
                let mut c = 0;
                while c < n {
                    sps.push(Safepoint {
                        block: b as u32,
                        instr: k as u32,
                        line,
                        roots: roots.clone(),
                    });
                    c += 1;
                }
            }
            k += 1;
        }
        let tn = term_safepoint_count(&blk.term);
        let mut c = 0;
        while c < tn {
            sps.push(Safepoint {
                block: b as u32,
                instr: blk.instrs.len() as u32,
                line,
                roots: Vec::new(),
            });
            c += 1;
        }
        b += 1;
    }
    sps
}

// ---------------------------------------------------------------------------------------------
// Split primitives whose operand list would overflow the 16-entry x_regs dispatch window
// (frozen ABI `CTX_X_REG_COUNT`). Each chained chunk carries at most `CTX_X_REG_COUNT`
// operands and threads the previous chunk's result through x_regs[0], producing the same
// term as the original monolithic operation would have.
// ---------------------------------------------------------------------------------------------

fn new_term_val(val_types: &mut Vec<ValType>) -> ValId {
    let id = ValId(val_types.len() as u32);
    val_types.push(ValType::Term);
    id
}

/// Scan `atom_table` for `name`, returning its id. Lift always registers the `all` atom,
/// so this lookup succeeds whenever a `BsCreateBin` with an `Append` segment might be
/// synthesized.
fn find_atom_id(atom_table: &[String], name: &str) -> Option<u32> {
    let mut i = 0;
    while i < atom_table.len() {
        let atom = &atom_table[i];
        if atom == name {
            return Some(i as u32);
        }
        i += 1;
    }
    None
}

/// `MapPutAssoc` / `MapPutExact`: `[map, k1, v1, …, kN, vN]` → `map'`.
/// Chain `ceil(N/7)` ≤ 16-arg chunks, each adding up to 7 pairs to the previous result.
fn split_map_put(
    val_types: &mut Vec<ValType>,
    out: &mut Vec<SsaInstr>,
    final_dst: ValId,
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) {
    let max_pairs = (CTX_X_REG_COUNT - 1) / 2;
    let n_pairs = (args.len() - 1) / 2;
    let n_chunks = (n_pairs + max_pairs - 1) / max_pairs;
    let mut cur = args[0];
    let mut c = 0;
    while c < n_chunks {
        let p0 = c * max_pairs;
        let p1 = if p0 + max_pairs < n_pairs {
            p0 + max_pairs
        } else {
            n_pairs
        };
        let mut chunk_args: Vec<ValId> = Vec::with_capacity(1 + 2 * (p1 - p0));
        chunk_args.push(cur);
        let mut p = p0;
        while p < p1 {
            chunk_args.push(args[1 + 2 * p]);
            chunk_args.push(args[2 + 2 * p]);
            p += 1;
        }
        let is_last = c + 1 == n_chunks;
        let dst = if is_last {
            final_dst
        } else {
            new_term_val(val_types)
        };
        let mut chunk_dsts: Vec<ValId> = Vec::new();
        chunk_dsts.push(dst);
        out.push(SsaInstr::Prim {
            dsts: chunk_dsts,
            op: op.clone(),
            args: chunk_args,
            fail,
        });
        cur = dst;
        c += 1;
    }
}

/// `UpdateRecord { size, idxs, _ }`: `[tuple, v1, …, vN]` → `tuple'` with `idxs[i]` set to
/// `v[i]`. Chain `ceil(N/15)` ≤ 16-arg chunks, each applying up to 15 field updates to
/// the previous result. `inplace` is cleared on every chunk (the hint is advisory and
/// chunks produce fresh allocations).
fn split_update_record(
    val_types: &mut Vec<ValType>,
    out: &mut Vec<SsaInstr>,
    final_dst: ValId,
    size: u32,
    idxs: &[u32],
    args: &[ValId],
    fail: Option<BlockId>,
) {
    let max_up = CTX_X_REG_COUNT - 1;
    let n_up = args.len() - 1;
    let n_chunks = (n_up + max_up - 1) / max_up;
    let mut cur = args[0];
    let mut c = 0;
    while c < n_chunks {
        let u0 = c * max_up;
        let u1 = if u0 + max_up < n_up {
            u0 + max_up
        } else {
            n_up
        };
        let mut chunk_args: Vec<ValId> = Vec::with_capacity(1 + (u1 - u0));
        let mut chunk_idxs: Vec<u32> = Vec::with_capacity(u1 - u0);
        chunk_args.push(cur);
        let mut u = u0;
        while u < u1 {
            chunk_args.push(args[1 + u]);
            chunk_idxs.push(idxs[u]);
            u += 1;
        }
        let is_last = c + 1 == n_chunks;
        let dst = if is_last {
            final_dst
        } else {
            new_term_val(val_types)
        };
        let mut chunk_dsts: Vec<ValId> = Vec::new();
        chunk_dsts.push(dst);
        out.push(SsaInstr::Prim {
            dsts: chunk_dsts,
            op: PrimOp::UpdateRecord {
                size,
                idxs: chunk_idxs,
                inplace: false,
            },
            args: chunk_args,
            fail,
        });
        cur = dst;
        c += 1;
    }
}

/// `PutRecord { record, create, keys }`: `[v1, …, vN]` (create) or `[src, v1, …, vN]`
/// (update). Only the update form can overflow; chain update chunks of ≤ 15 fields each.
fn split_put_record(
    val_types: &mut Vec<ValType>,
    out: &mut Vec<SsaInstr>,
    final_dst: ValId,
    record: crate::ssa::RecordRef,
    keys: &[u32],
    args: &[ValId],
    fail: Option<BlockId>,
) {
    let max_up = CTX_X_REG_COUNT - 1;
    let n_up = args.len() - 1;
    let n_chunks = (n_up + max_up - 1) / max_up;
    let mut cur = args[0];
    let mut c = 0;
    while c < n_chunks {
        let u0 = c * max_up;
        let u1 = if u0 + max_up < n_up {
            u0 + max_up
        } else {
            n_up
        };
        let mut chunk_args: Vec<ValId> = Vec::with_capacity(1 + (u1 - u0));
        let mut chunk_keys: Vec<u32> = Vec::with_capacity(u1 - u0);
        chunk_args.push(cur);
        let mut u = u0;
        while u < u1 {
            chunk_args.push(args[1 + u]);
            chunk_keys.push(keys[u]);
            u += 1;
        }
        let is_last = c + 1 == n_chunks;
        let dst = if is_last {
            final_dst
        } else {
            new_term_val(val_types)
        };
        let mut chunk_dsts: Vec<ValId> = Vec::new();
        chunk_dsts.push(dst);
        out.push(SsaInstr::Prim {
            dsts: chunk_dsts,
            op: PrimOp::PutRecord {
                record,
                create: false,
                keys: chunk_keys,
            },
            args: chunk_args,
            fail,
        });
        cur = dst;
        c += 1;
    }
}

/// `MapGetElements`: `[map, k1, …, kN]` → `[v1, …, vN]` in chunks of ≤ 15 keys each, so that a
/// failing lookup writes none of `dsts` (the unsplit instruction binds its results only on
/// success):
/// 1. every chunk but the last looks its keys up into fresh temporaries (it may fail; the
///    temporaries are dead afterwards);
/// 2. the last chunk looks its keys up into its own `dsts` (it may fail, writing nothing);
/// 3. every chunk but the last looks its keys up again, now into its `dsts`. The map and the keys
///    are unchanged since step 1 found them, so these lookups do not fail.
fn split_map_get_elements(
    val_types: &mut Vec<ValType>,
    out: &mut Vec<SsaInstr>,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
) {
    let max_keys = CTX_X_REG_COUNT - 1;
    let n_keys = args.len() - 1;
    let n_chunks = (n_keys + max_keys - 1) / max_keys;
    // Step 1: validate the leading chunks into temporaries.
    let mut c = 0;
    while c + 1 < n_chunks {
        push_map_get_chunk(val_types, out, None, args, c, max_keys, n_keys, fail);
        c += 1;
    }
    // Step 2: the last chunk into its own destinations.
    push_map_get_chunk(val_types, out, Some(dsts), args, n_chunks - 1, max_keys, n_keys, fail);
    // Step 3: the leading chunks again, into their destinations.
    c = 0;
    while c + 1 < n_chunks {
        push_map_get_chunk(val_types, out, Some(dsts), args, c, max_keys, n_keys, fail);
        c += 1;
    }
}

/// One `MapGetElements` chunk `c` of `split_map_get_elements`: keys `[c * max_keys, …)` of
/// `args[1..]`, results into the matching `dsts` (`Some`) or into fresh temporaries (`None`).
#[allow(clippy::too_many_arguments)]
fn push_map_get_chunk(
    val_types: &mut Vec<ValType>,
    out: &mut Vec<SsaInstr>,
    dsts: Option<&[ValId]>,
    args: &[ValId],
    c: usize,
    max_keys: usize,
    n_keys: usize,
    fail: Option<BlockId>,
) {
    let k0 = c * max_keys;
    let k1 = if k0 + max_keys < n_keys {
        k0 + max_keys
    } else {
        n_keys
    };
    let mut chunk_args: Vec<ValId> = Vec::with_capacity(1 + (k1 - k0));
    let mut chunk_dsts: Vec<ValId> = Vec::with_capacity(k1 - k0);
    chunk_args.push(args[0]);
    let mut p = k0;
    while p < k1 {
        chunk_args.push(args[1 + p]);
        match dsts {
            Some(d) => chunk_dsts.push(d[p]),
            None => chunk_dsts.push(new_term_val(val_types)),
        }
        p += 1;
    }
    out.push(SsaInstr::Prim {
        dsts: chunk_dsts,
        op: PrimOp::MapGetElements,
        args: chunk_args,
        fail,
    });
}

fn bs_segment_args(seg: &BsSegment) -> usize {
    match seg.kind {
        BsKind::String => 0,
        _ => 2,
    }
}

/// `BsCreateBin { unit, segments }`: chain chunks that each stay within 16 x_regs. Chunks
/// after the first prepend a synthetic `Append` segment carrying the running bitstring and
/// the literal `all` atom (two extra args).
fn split_bs_create_bin(
    val_types: &mut Vec<ValType>,
    out: &mut Vec<SsaInstr>,
    all_atom_id: u32,
    final_dst: ValId,
    unit: u32,
    segments: &[BsSegment],
    args: &[ValId],
    fail: Option<BlockId>,
) {
    let n = segments.len();

    // Boundary indices into `segments`. `bounds[c]` is the first segment of chunk `c`;
    // `bounds.last()` is `n` (sentinel).
    let mut bounds: Vec<usize> = Vec::new();
    bounds.push(0);
    let mut cur_args: usize = 0;
    let mut i = 0;
    while i < n {
        let seg_args = bs_segment_args(&segments[i]);
        let chunk_idx = bounds.len() - 1;
        let is_first_in_chunk = bounds[chunk_idx] == i;
        let base = if chunk_idx == 0 { 0 } else { 2 };
        if is_first_in_chunk {
            cur_args = base + seg_args;
            i += 1;
        } else if cur_args + seg_args <= CTX_X_REG_COUNT {
            cur_args += seg_args;
            i += 1;
        } else {
            bounds.push(i);
            cur_args = 0;
        }
    }
    bounds.push(n);
    let n_chunks = bounds.len() - 1;

    let mut all_val: ValId = ValId(0);
    if n_chunks > 1 {
        all_val = new_term_val(val_types);
        out.push(SsaInstr::ConstAtom {
            dst: all_val,
            atom_id: all_atom_id,
        });
    }

    let mut cur_bin = ValId(0);
    let mut arg_cursor: usize = 0;
    let mut c = 0;
    while c < n_chunks {
        let seg0 = bounds[c];
        let seg1 = bounds[c + 1];
        let mut chunk_segments: Vec<BsSegment> = Vec::new();
        let mut chunk_args: Vec<ValId> = Vec::new();
        if c > 0 {
            chunk_segments.push(BsSegment {
                kind: BsKind::Append,
                unit: 1,
                flags: 0,
                bytes: Vec::new(),
            });
            chunk_args.push(cur_bin);
            chunk_args.push(all_val);
        }
        let mut s = seg0;
        while s < seg1 {
            chunk_segments.push(segments[s].clone());
            if bs_segment_args(&segments[s]) != 0 {
                chunk_args.push(args[arg_cursor]);
                chunk_args.push(args[arg_cursor + 1]);
                arg_cursor += 2;
            }
            s += 1;
        }
        let is_last = c + 1 == n_chunks;
        let dst = if is_last {
            final_dst
        } else {
            new_term_val(val_types)
        };
        let mut chunk_dsts: Vec<ValId> = Vec::new();
        chunk_dsts.push(dst);
        out.push(SsaInstr::Prim {
            dsts: chunk_dsts,
            op: PrimOp::BsCreateBin {
                unit,
                segments: chunk_segments,
            },
            args: chunk_args,
            fail,
        });
        cur_bin = dst;
        c += 1;
    }
}

/// Rewrite `Prim` instructions whose operand list would overflow the 16-entry x_regs
/// dispatch window into chained ≤ 16-operand sub-primitives. Preserves semantics,
/// `fail` edges, GC safety (each chunk is a distinct safepoint computed by
/// `compute_safepoints`) and the SSA invariants (every new value is a fresh Term
/// defined exactly once, before its single use by the next chunk).
fn bs_create_bin_well_formed(segments: &[BsSegment], args_len: usize) -> bool {
    let mut need = 0;
    let mut i = 0;
    while i < segments.len() {
        if bs_segment_args(&segments[i]) != 0 {
            need += 2;
        }
        i += 1;
    }
    need == args_len
}

/// `true` iff `split_wide_ops` would rewrite some instruction of `f` (a `Prim` with more
/// operands or results than the context X registers). Almost no function has one, so V4
/// checks this first and skips the whole-function copy (Track 7C).
pub fn has_wide_ops(f: &SsaFunction) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            if instr_is_wide(&f.blocks[b].instrs[k]) {
                found = true;
            }
            k += 1;
        }
        b += 1;
    }
    found
}

/// `true` iff every `Prim` of `f` has pairwise distinct destinations, none of them one of its own
/// operands (every `Prim` rather than the wide ones only, so the proof needs no fact about which
/// instructions the split rewrites; SSA form already guarantees it). The split rows read the operands again after they have written some
/// destinations (`split_map_get_elements`) and write each destination once, so they are only
/// sound then. `ssa::verify::verify_code` rejects an aliased instruction, but what its Lean model
/// proves (path dominance of every use) says nothing about a use in an unreachable segment, and
/// the destinations of an instruction with a failure edge are defined in the next segment; so the
/// proof of `split_wide_ops` reads these facts off this scan.
fn prims_unaliased(f: &SsaFunction) -> bool {
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            if !prim_unaliased(&f.blocks[b].instrs[k]) {
                ok = false;
            }
            k += 1;
        }
        b += 1;
    }
    ok
}

/// One instruction of `prims_unaliased`: a `Prim`'s destinations are pairwise distinct and
/// none is an operand. Other instructions pass.
fn prim_unaliased(ins: &SsaInstr) -> bool {
    let mut ok = true;
    if let SsaInstr::Prim { dsts, args, .. } = ins {
        let mut j = 0;
        while j < dsts.len() {
            let mut i = 0;
            while i < args.len() {
                if args[i].0 == dsts[j].0 {
                    ok = false;
                }
                i += 1;
            }
            let mut k = 0;
            while k < j {
                if dsts[k].0 == dsts[j].0 {
                    ok = false;
                }
                k += 1;
            }
            j += 1;
        }
    }
    ok
}

fn instr_is_wide(ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::Prim { dsts, args, .. } => {
            args.len() > CTX_X_REG_COUNT || dsts.len() > CTX_X_REG_COUNT
        }
        _ => false,
    }
}

/// Split one instruction into `ni` when it is a wide `Prim` of a supported shape; returns
/// whether it was rewritten.
fn split_wide_instr(
    val_types: &mut Vec<ValType>,
    ni: &mut Vec<SsaInstr>,
    all_atom_id: u32,
    ins: &SsaInstr,
) -> bool {
    let mut handled = false;
    if let SsaInstr::Prim {
        dsts,
        op,
        args,
        fail,
    } = ins
    {
        if args.len() > CTX_X_REG_COUNT && dsts.len() == 1 {
            match op {
                PrimOp::MapPutAssoc | PrimOp::MapPutExact => {
                    // Reject malformed args (map + even number of k/v) silently; the
                    // untouched Prim will fail the regular `mach` arity check below
                    // with a clean `CompileError` rather than panicking here.
                    if !args.is_empty() && (args.len() - 1) % 2 == 0 {
                        split_map_put(val_types, ni, dsts[0], op, args, *fail);
                        handled = true;
                    }
                }
                PrimOp::UpdateRecord { size, idxs, .. } => {
                    if !args.is_empty() && idxs.len() == args.len() - 1 {
                        split_update_record(val_types, ni, dsts[0], *size, idxs, args, *fail);
                        handled = true;
                    }
                }
                PrimOp::PutRecord {
                    record,
                    create,
                    keys,
                } => {
                    if !*create && !args.is_empty() && keys.len() == args.len() - 1 {
                        split_put_record(val_types, ni, dsts[0], *record, keys, args, *fail);
                        handled = true;
                    }
                }
                PrimOp::BsCreateBin { unit, segments } => {
                    if bs_create_bin_well_formed(segments, args.len()) {
                        split_bs_create_bin(
                            val_types,
                            ni,
                            all_atom_id,
                            dsts[0],
                            *unit,
                            segments,
                            args,
                            *fail,
                        );
                        handled = true;
                    }
                }
                _ => {}
            }
        } else if args.len() > CTX_X_REG_COUNT || dsts.len() > CTX_X_REG_COUNT {
            if let PrimOp::MapGetElements = op {
                if args.len() == 1 + dsts.len() {
                    split_map_get_elements(val_types, ni, dsts, args, *fail);
                    handled = true;
                }
            }
        }
    }
    handled
}

pub fn split_wide_ops(f: &SsaFunction, all_atom_id: u32) -> SsaFunction {
    let mut out = f.clone();
    let mut b = 0;
    while b < out.blocks.len() {
        let old = out.blocks[b].instrs.clone();
        let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len());
        let mut k = 0;
        while k < old.len() {
            if !split_wide_instr(&mut out.val_types, &mut ni, all_atom_id, &old[k]) {
                ni.push(old[k].clone());
            }
            k += 1;
        }
        out.blocks[b].instrs = ni;
        b += 1;
    }
    out
}

/// `split_wide_ops` with every rewritten instruction checked against the chunk rows written for
/// it (`split_chunks_ok`): the shape stage 101's Route B proof covers (`LowerRtSplitWideStage`).
/// Returns the split function and whether every check passed. The certified build lowers this
/// split (`lower_function_with_atom_mode`); it is `split_wide_ops`'s output.
/// Each wide instruction is split into its own row list and value-type copy, so the check sees
/// exactly what was written for it, and the old value types must be a prefix of the new ones.
pub fn split_wide_ops_checked(f: &SsaFunction, all_atom_id: u32) -> (SsaFunction, bool) {
    let mut out = f.clone();
    let mut ok = true;
    let mut b = 0;
    while b < out.blocks.len() {
        let old = out.blocks[b].instrs.clone();
        let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len());
        let mut k = 0;
        while k < old.len() {
            let mut chunk: Vec<SsaInstr> = Vec::new();
            let mut types = out.val_types.clone();
            if split_wide_instr(&mut types, &mut chunk, all_atom_id, &old[k]) {
                if !(types_extend(&out.val_types, &types)
                    && split_chunks_ok(&old[k], &chunk, out.val_types.len(), &types))
                {
                    ok = false;
                }
                let mut r = 0;
                while r < chunk.len() {
                    ni.push(chunk[r].clone());
                    r += 1;
                }
                out.val_types = types;
            } else {
                ni.push(old[k].clone());
            }
            k += 1;
        }
        out.blocks[b].instrs = ni;
        b += 1;
    }
    (out, ok)
}

/// Every `Prim` of a kind the checked split rewrites (`split_chunks_ok`: map update, record
/// update, two-pass map lookup) fails, if it can, into an ordinary block: past its leading runtime
/// checks the block starts with a row that is not an exception landing (`GetException` /
/// `CatchValue`). The certified split moves such a failing operation into a row chain, whose
/// failure the proof (`ChainsExt.NoHandlerFail`) takes as an ordinary jump. It looks at every
/// operation of those kinds, wide or not, so the proof needs no fact about which ones are split.
fn wide_fails_plain(f: &SsaFunction) -> bool {
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            if let Some(t) = split_kind_fail(&f.blocks[b].instrs[k]) {
                if !block_plain(f, t) {
                    ok = false;
                }
            }
            k += 1;
        }
        b += 1;
    }
    ok
}

/// The failure target of a `Prim` of a split kind (`is_split_kind`) that can fail.
fn split_kind_fail(ins: &SsaInstr) -> Option<usize> {
    match ins {
        SsaInstr::Prim { op, fail: Some(t), .. } => {
            if is_split_kind(op) {
                Some(t.0 as usize)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// An operation kind `split_chunks_ok` accepts a split of.
fn is_split_kind(op: &PrimOp) -> bool {
    match op {
        PrimOp::UpdateRecord { .. } | PrimOp::MapGetElements => true,
        _ => map_put_kind(op) != 0,
    }
}

/// Block `t` exists and its first row past the leading `RedsCheck` / `HeapCheck` rows is not an
/// exception landing.
fn block_plain(f: &SsaFunction, t: usize) -> bool {
    let mut ok = false;
    if t < f.blocks.len() {
        let instrs = &f.blocks[t].instrs;
        let mut k = 0;
        while k < instrs.len() && is_runtime_check(&instrs[k]) {
            k += 1;
        }
        if k < instrs.len() {
            ok = !is_landing(&instrs[k]);
        }
    }
    ok
}

fn is_runtime_check(ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. } => true,
        _ => false,
    }
}

fn is_landing(ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::Prim { op: PrimOp::GetException | PrimOp::CatchValue, .. } => true,
        _ => false,
    }
}

/// `old` is a prefix of `new`.
fn types_extend(old: &[ValType], new: &[ValType]) -> bool {
    let mut ok = old.len() <= new.len();
    let mut i = 0;
    while ok && i < old.len() {
        if old[i] != new[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// `types` has exactly `count` entries past `n0`, all `Term`: the temporaries a split added.
fn fresh_terms(types: &[ValType], n0: usize, count: usize) -> bool {
    let mut ok = types.len() == n0 + count;
    let mut i = n0;
    while ok && i < types.len() {
        if types[i] != ValType::Term {
            ok = false;
        }
        i += 1;
    }
    ok
}

#[allow(clippy::redundant_pattern_matching)]
fn same_fail(a: Option<BlockId>, b: Option<BlockId>) -> bool {
    match a {
        None => match b {
            None => true,
            Some(_) => false,
        },
        Some(x) => match b {
            None => false,
            Some(y) => x.0 == y.0,
        },
    }
}

/// `MapPutAssoc` 1, `MapPutExact` 2, anything else 0.
fn map_put_kind(op: &PrimOp) -> u8 {
    match op {
        PrimOp::MapPutAssoc => 1,
        PrimOp::MapPutExact => 2,
        _ => 0,
    }
}

/// Do `rows` (and the value types `types`, whose first `n0` entries are the function's before
/// the split) implement the wide instruction `ins`? The accepted shapes are exactly what the
/// semantics splits (`LowerRtSplitWide`): a map update or a record update as a chain of
/// updates of the same kind whose operands, read in order, are the original's; a map lookup as
/// lookups into temporaries, the last chunk into its destinations, then the leading chunks again
/// into theirs. Every temporary is a fresh `Term` value numbered in order from `n0`, every row
/// keeps the original failure edge. Any other instruction (`PutRecord`, `BsCreateBin`, …) is
/// rejected.
fn split_chunks_ok(ins: &SsaInstr, rows: &[SsaInstr], n0: usize, types: &[ValType]) -> bool {
    let mut ok = false;
    if let SsaInstr::Prim {
        dsts,
        op,
        args,
        fail,
    } = ins
    {
        let kind = map_put_kind(op);
        if kind != 0 {
            ok = map_put_chain_ok(rows, kind, dsts, args, *fail, n0, types);
        } else if let PrimOp::UpdateRecord { size, idxs, .. } = op {
            ok = update_record_chain_ok(rows, *size, idxs, dsts, args, *fail, n0, types);
        } else if let PrimOp::MapGetElements = op {
            ok = map_get_chunks_ok(rows, dsts, args, *fail, n0, types);
        }
    }
    ok
}

/// The destination of chain row `c` of `count`: `last` for the last row, else temporary `n0 + c`.
fn chain_dst_ok(dst: ValId, c: usize, count: usize, n0: usize, last: ValId) -> bool {
    if c + 1 == count {
        dst.0 == last.0
    } else {
        dst.0 as usize == n0 + c
    }
}

fn map_put_chain_ok(
    rows: &[SsaInstr],
    kind: u8,
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    n0: usize,
    types: &[ValType],
) -> bool {
    let mut ok = !rows.is_empty()
        && dsts.len() == 1
        && !args.is_empty()
        && fresh_terms(types, n0, rows.len() - 1);
    let mut cur: u32 = 0;
    if ok {
        cur = args[0].0;
    }
    let mut pos: usize = 1;
    let mut c = 0;
    while ok && c < rows.len() {
        if let SsaInstr::Prim {
            dsts: rd,
            op: rop,
            args: ra,
            fail: rf,
        } = &rows[c]
        {
            if map_put_kind(rop) == kind
                && rd.len() == 1
                && chain_dst_ok(rd[0], c, rows.len(), n0, dsts[0])
                && !ra.is_empty()
                && (ra.len() - 1) % 2 == 0
                && ra[0].0 == cur
                && same_fail(*rf, fail)
                && pos + (ra.len() - 1) <= args.len()
            {
                let mut i = 1;
                while i < ra.len() {
                    if ra[i].0 != args[pos + i - 1].0 {
                        ok = false;
                    }
                    i += 1;
                }
                pos += ra.len() - 1;
                cur = rd[0].0;
            } else {
                ok = false;
            }
        } else {
            ok = false;
        }
        c += 1;
    }
    ok && pos == args.len()
}

#[allow(clippy::too_many_arguments)]
fn update_record_chain_ok(
    rows: &[SsaInstr],
    size: u32,
    idxs: &[u32],
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    n0: usize,
    types: &[ValType],
) -> bool {
    let mut ok = !rows.is_empty()
        && dsts.len() == 1
        && args.len() == idxs.len() + 1
        && fresh_terms(types, n0, rows.len() - 1);
    let mut cur: u32 = 0;
    if ok {
        cur = args[0].0;
    }
    let mut pos: usize = 0;
    let mut c = 0;
    while ok && c < rows.len() {
        if let SsaInstr::Prim {
            dsts: rd,
            op: PrimOp::UpdateRecord {
                size: rs,
                idxs: ri,
                ..
            },
            args: ra,
            fail: rf,
        } = &rows[c]
        {
            if *rs == size
                && rd.len() == 1
                && chain_dst_ok(rd[0], c, rows.len(), n0, dsts[0])
                && ra.len() == ri.len() + 1
                && ra[0].0 == cur
                && same_fail(*rf, fail)
                && pos + ri.len() <= idxs.len()
            {
                let mut i = 0;
                while i < ri.len() {
                    if ri[i] != idxs[pos + i] || ra[i + 1].0 != args[pos + i + 1].0 {
                        ok = false;
                    }
                    i += 1;
                }
                pos += ri.len();
                cur = rd[0].0;
            } else {
                ok = false;
            }
        } else {
            ok = false;
        }
        c += 1;
    }
    ok && pos == idxs.len()
}

/// `MapGetElements` row `row`: reads map `map` and keys `args[1 + q ..]`, failure edge `fail`;
/// returns its key count, or `None` when it is not such a row.
fn map_get_row(row: &SsaInstr, map: ValId, args: &[ValId], q: usize, fail: Option<BlockId>) -> Option<usize> {
    let mut out: Option<usize> = None;
    if let SsaInstr::Prim {
        dsts: rd,
        op: PrimOp::MapGetElements,
        args: ra,
        fail: rf,
    } = row
    {
        if !ra.is_empty()
            && rd.len() == ra.len() - 1
            && ra[0].0 == map.0
            && same_fail(*rf, fail)
            && 1 + q + rd.len() <= args.len()
        {
            let mut same = true;
            let mut i = 0;
            while i < rd.len() {
                if ra[i + 1].0 != args[1 + q + i].0 {
                    same = false;
                }
                i += 1;
            }
            if same {
                out = Some(rd.len());
            }
        }
    }
    out
}

/// The destinations of `row` (a `MapGetElements`) are `dsts[q ..]` (`temp` false) or the
/// temporaries `n0 + q ..` (`temp` true). Either way the row's keys end within the original's
/// (`q + rd.len() <= dsts.len()`).
fn map_get_dsts_ok(row: &SsaInstr, dsts: &[ValId], q: usize, temp: bool, n0: usize) -> bool {
    let mut ok = false;
    if let SsaInstr::Prim { dsts: rd, .. } = row {
        ok = q + rd.len() <= dsts.len();
        let mut i = 0;
        while ok && i < rd.len() {
            if temp {
                if rd[i].0 as usize != n0 + q + i {
                    ok = false;
                }
            } else if rd[i].0 != dsts[q + i].0 {
                ok = false;
            }
            i += 1;
        }
    }
    ok
}

fn map_get_chunks_ok(
    rows: &[SsaInstr],
    dsts: &[ValId],
    args: &[ValId],
    fail: Option<BlockId>,
    n0: usize,
    types: &[ValType],
) -> bool {
    let n = rows.len();
    let mut ok = n % 2 == 1 && !args.is_empty() && args.len() == dsts.len() + 1;
    let lead = n / 2;
    let mut map = ValId(0);
    if ok {
        map = args[0];
    }
    // Leading chunks into temporaries, then again into their destinations.
    let mut q: usize = 0;
    let mut c = 0;
    while ok && c < lead {
        match map_get_row(&rows[c], map, args, q, fail) {
            Some(len) => {
                let again = match map_get_row(&rows[lead + 1 + c], map, args, q, fail) {
                    Some(len2) => len2 == len,
                    None => false,
                };
                if again
                    && map_get_dsts_ok(&rows[c], dsts, q, true, n0)
                    && map_get_dsts_ok(&rows[lead + 1 + c], dsts, q, false, n0)
                {
                    q += len;
                } else {
                    ok = false;
                }
            }
            None => ok = false,
        }
        c += 1;
    }
    // The last chunk, into its destinations, ends the keys.
    if ok {
        match map_get_row(&rows[lead], map, args, q, fail) {
            Some(len) => {
                ok = q + len == dsts.len() && map_get_dsts_ok(&rows[lead], dsts, q, false, n0);
            }
            None => ok = false,
        }
    }
    ok && fresh_terms(types, n0, q)
}

/// Full V4 lowering of one function.
pub fn lower_function(f: &SsaFunction) -> Result<LowFunction, CompileError> {
    lower_function_with_atom(f, 0)
}

/// Full V4 lowering of one function, with the `all` atom id used by any synthesized
/// `BsCreateBin` `Append` chunks.
pub fn lower_function_with_atom(
    f: &SsaFunction,
    all_atom_id: u32,
) -> Result<LowFunction, CompileError> {
    lower_function_with_atom_mode(f, all_atom_id, 0)
}

/// `lower_function_with_atom` in build mode `mode` (`build_mode`). A certified build runs only
/// the lowering stages with a merged proof: it splits wide operations (stage 101) only through
/// `split_wide_ops_checked`, rejecting a function whose split fails its check or whose wide
/// operation fails into an exception landing, and skips float-check elision (102) and literal
/// placement (103). Production (`mode` without `CERTIFIED`) runs every stage.
pub fn lower_function_with_atom_mode(
    f: &SsaFunction,
    all_atom_id: u32,
    mode: u64,
) -> Result<LowFunction, CompileError> {
    if has_wide_ops(f) {
        if !crate::build_mode::stage_proven(mode, crate::build_mode::LOWER_SPLIT_WIDE_OPS) {
            return Err(err("certified build: wide operations are not lowered (stage 101)"));
        }
        // The proof of `split_wide_ops` reads SSA well-formedness off the verifier: every
        // `ValId` in range (so the new temporaries are fresh); and off `prims_unaliased`,
        // distinct destinations disjoint from the operands.
        if crate::ssa::verify::verify_code(f) != crate::ssa::verify::VERIFY_OK {
            return Err(err("split_wide_ops: function fails ssa::verify"));
        }
        if !prims_unaliased(f) {
            return Err(err("split_wide_ops: a Prim destination aliases an operand or another destination"));
        }
        if mode & crate::build_mode::CERTIFIED != 0 {
            // The certified split (`LowerRtSplitWideStageExt.wide_stage_ext`): every rewritten
            // instruction checked against its rows, and no failure edge into an exception landing.
            if !wide_fails_plain(f) {
                return Err(err("certified build: a wide operation fails into an exception landing (stage 101)"));
            }
            let (split, ok) = split_wide_ops_checked(f, all_atom_id);
            if !ok {
                return Err(err("certified build: a wide operation has no checked split (stage 101)"));
            }
            return lower_split_function_mode(&split, mode);
        }
        let split = split_wide_ops(f, all_atom_id);
        lower_split_function_mode(&split, mode)
    } else {
        lower_split_function_mode(f, mode)
    }
}

/// Is `ins` a float operation that may raise `error:badarith` (and nothing else) through
/// exception edge `fail`, with no other effect?
fn float_badarith_only(ins: &SsaInstr, fail: Option<BlockId>) -> bool {
    match ins {
        SsaInstr::Prim {
            op: PrimOp::FloatArith(_) | PrimOp::FloatUnbox | PrimOp::FloatFromTerm,
            fail: f,
            ..
        } => *f == fail,
        _ => false,
    }
}

/// No observable effect and never raises: constants, pure data / guard primitives, unchecked
/// float arithmetic, and heap checks (a GC is not observable; `F64` values are no roots).
fn float_check_transparent(ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::BoxI64 { .. }
        | SsaInstr::MakeTuple { .. }
        | SsaInstr::MakeCons { .. }
        | SsaInstr::TupleGet { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. }
        | SsaInstr::HeapCheck { .. } => true,
        SsaInstr::Prim { op, fail: None, .. } => match op {
            PrimOp::TypeTest(_)
            | PrimOp::TestArity(_)
            | PrimOp::IsTaggedTuple { .. }
            | PrimOp::FloatCmp(_)
            | PrimOp::FloatBox
            | PrimOp::FloatArith(FloatOp::Neg)
            | PrimOp::FloatArithUnchecked(_)
            | PrimOp::IntBitOp(_) => true,
            _ => false,
        },
        _ => false,
    }
}

fn val_in(vs: &[ValId], v: ValId) -> bool {
    let mut k = 0;
    while k < vs.len() {
        if vs[k] == v {
            return true;
        }
        k += 1;
    }
    false
}

/// Finiteness-check elision (`PrimOp::FloatArithUnchecked`). A checked `FloatArith` raises
/// `error:badarith` when its result is not finite. IEEE-754 propagates non-finiteness from
/// both operands of `+`, `-`, `*`, from the dividend of `/`, from the operand of `sqrt` and
/// through `-x` (`inf * 0`, `inf - inf`, `inf / inf` are NaN; nothing maps ±Inf / NaN to a
/// finite value there; only a non-finite *divisor* can give a finite quotient). So when a
/// checked `FloatArith` C of the same block reads the result `d` of an earlier `FloatArith` P
/// in such a position, P's own check is redundant: if `d` is not finite, C's result is not
/// finite and C raises. The exception is the same (`error:badarith`: every check raises
/// exactly that) provided the two agree on everything else that is observable:
///
/// * same exception edge (`fail`), so the same handler (or none) receives it;
/// * no `Line` marker between P and C, so the stack trace's line is the same (a safepoint's
///   line is the nearest preceding `Line` of its block);
/// * every instruction between P and C either has no effect and cannot raise
///   (`float_check_transparent`), or can only raise that same `badarith` through the same
///   edge (`float_badarith_only`): nothing observable happens between the two points, and
///   whichever of them raises first, the outcome is identical.
///
/// Chains compose (P -> C1 -> C2 with only C2 checked): C1's result is non-finite whenever
/// P's is. A backward scan per block keeps the set of values whose non-finiteness some later
/// check of the current segment would catch.
pub fn elide_float_checks(f: &SsaFunction) -> SsaFunction {
    let mut out = f.clone();
    let mut b = 0;
    while b < out.blocks.len() {
        elide_float_checks_block(&mut out.blocks[b]);
        b += 1;
    }
    out
}

fn elide_float_checks_block(blk: &mut SsaBlock) {
    let n = blk.instrs.len();
    let mut caught: Vec<ValId> = Vec::new();
    let mut seg_fail: Option<BlockId> = None;
    let mut k = n;
    while k > 0 {
        k -= 1;
        let ins = blk.instrs[k].clone();
        let mut rewrite: Option<SsaInstr> = None;
        match &ins {
            SsaInstr::Prim {
                dsts,
                op: PrimOp::FloatArith(fop),
                args,
                fail,
            } if *fop != FloatOp::Neg && dsts.len() == 1 => {
                if *fail != seg_fail {
                    caught = Vec::new();
                    seg_fail = *fail;
                }
                let elided = val_in(&caught, dsts[0]);
                if elided {
                    rewrite = Some(SsaInstr::Prim {
                        dsts: dsts.clone(),
                        op: PrimOp::FloatArithUnchecked(*fop),
                        args: args.clone(),
                        fail: None,
                    });
                }
                // Operands whose non-finiteness this (checked or transitively caught) result
                // inherits.
                let nprop = match fop {
                    FloatOp::Add | FloatOp::Sub | FloatOp::Mul => args.len(),
                    _ => 1,
                };
                let mut j = 0;
                while j < nprop && j < args.len() {
                    if !val_in(&caught, args[j]) {
                        caught.push(args[j]);
                    }
                    j += 1;
                }
            }
            SsaInstr::Prim {
                dsts,
                op: PrimOp::FloatArith(FloatOp::Neg) | PrimOp::FloatArithUnchecked(FloatOp::Neg),
                args,
                fail: None,
            } if dsts.len() == 1 && args.len() == 1 => {
                // `-x` is non-finite iff `x` is.
                if val_in(&caught, dsts[0]) && !val_in(&caught, args[0]) {
                    caught.push(args[0]);
                }
            }
            _ => {
                if !(float_check_transparent(&ins) || float_badarith_only(&ins, seg_fail)) {
                    // `Line`, calls, effects, other exceptions: nothing before this point may
                    // rely on a check after it.
                    caught = Vec::new();
                }
            }
        }
        if let Some(r) = rewrite {
            blk.instrs[k] = r;
        }
    }
}

/// V4 lowering of a function whose wide `Prim`s are already split.
fn lower_split_function_mode(split: &SsaFunction, mode: u64) -> Result<LowFunction, CompileError> {
    verify_function_shape(split)?;
    let with_reds = insert_cycle_reductions(split);
    verify_cycle_reductions(&with_reds)?;
    let rebuilt = rebuild_heap_checks(&with_reds)?;
    let mut with_heap =
        if crate::build_mode::stage_proven(mode, crate::build_mode::LOWER_ELIDE_FLOAT_CHECKS) {
            elide_float_checks(&rebuilt)
        } else {
            rebuilt
        };
    if crate::build_mode::stage_proven(mode, crate::build_mode::LOWER_LARGE_POOL) {
        literal_placement::sink(&mut with_heap);
    }
    verify_cycle_reductions(&with_heap)?;
    let lv = compute_liveness(&with_heap);
    let webs = bs_webs_lv(&with_heap, &lv);
    verify_heap_checks_w(&with_heap, &webs)?;
    if !with_heap.blocks.is_empty() && !lv.live_in(0).is_empty() {
        return Err(err("value used before definition on some path"));
    }
    let safepoints = compute_safepoints_w(&with_heap, &lv, &webs);
    verify_lower_rt(&with_heap, &lv, &webs, &safepoints)?;
    Ok(LowFunction {
        ssa: with_heap,
        safepoints,
    })
}

/// The `all` atom id `lower_function_with_atom` needs for the functions of `prog`.
pub fn program_all_atom_id(prog: &SsaProgram) -> u32 {
    find_atom_id(&prog.atom_table, "all").unwrap_or(0)
}

/// Assemble a `LowProgram` from `prog` and its functions lowered in order (lets the driver
/// lower functions concurrently; `lower_program` is the sequential reference).
pub fn low_program_from(
    prog: &SsaProgram,
    functions: Vec<LowFunction>,
) -> Result<LowProgram, CompileError> {
    if functions.len() != prog.functions.len() {
        return Err(err("lowered function count does not match the program"));
    }
    let mut i = 0;
    while i < prog.functions.len() {
        if prog.functions[i].id.0 as usize != i {
            return Err(err("function id does not match its index"));
        }
        i += 1;
    }
    Ok(LowProgram {
        atom_table: prog.atom_table.clone(),
        functions,
        exports: prog.exports.clone(),
        literals: prog.literals.clone(),
        on_load: prog.on_load.clone(),
        records: prog.records.clone(),
    })
}

pub fn lower_program(prog: &SsaProgram, target: Target) -> Result<LowProgram, CompileError> {
    lower_program_mode(prog, target, 0)
}

/// Every export row naming a function of the program has that function's parameter count as its
/// arity (`ExportRowsArity`): an export enters the function with as many values as it has
/// parameters, which the certified split's proof reads (`EntryFitExt.ef`).
fn export_rows_arity(prog: &SsaProgram) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < prog.exports.len() {
        let id = prog.exports[i].3 .0 as usize;
        if id < prog.functions.len() && prog.functions[id].param_types.len() != prog.exports[i].2 as usize {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// The certified build's export check (`export_rows_arity`); other builds skip it. A helper
/// returning from each branch, so `lower_program_mode` has no join before its loop (Aeneas would
/// duplicate the loop into each branch of a `&&`).
fn exports_fit_mode(prog: &SsaProgram, mode: u64) -> bool {
    if mode & crate::build_mode::CERTIFIED == 0 {
        return true;
    }
    export_rows_arity(prog)
}

/// `lower_program` in build mode `mode` (`lower_function_with_atom_mode`).
pub fn lower_program_mode(
    prog: &SsaProgram,
    _target: Target,
    mode: u64,
) -> Result<LowProgram, CompileError> {
    if !exports_fit_mode(prog, mode) {
        return Err(err("certified build: an export row's arity is not its function's parameter count"));
    }
    let all_atom_id = program_all_atom_id(prog);
    let mut functions = Vec::with_capacity(prog.functions.len());
    let mut i = 0;
    while i < prog.functions.len() {
        if prog.functions[i].id.0 as usize != i {
            return Err(err("function id does not match its index"));
        }
        functions.push(lower_function_with_atom_mode(&prog.functions[i], all_atom_id, mode)?);
        i += 1;
    }
    Ok(LowProgram {
        atom_table: prog.atom_table.clone(),
        functions,
        exports: prog.exports.clone(),
        literals: prog.literals.clone(),
        on_load: prog.on_load.clone(),
        records: prog.records.clone(),
    })
}

mod stackmap_check;

pub use stackmap_check::verify_lower_rt;

#[cfg(test)]
mod tests {
    use super::*;

    fn map_get(dsts: &[u32], args: &[u32]) -> SsaInstr {
        SsaInstr::Prim {
            dsts: dsts.iter().map(|&v| ValId(v)).collect(),
            op: PrimOp::MapGetElements,
            args: args.iter().map(|&v| ValId(v)).collect(),
            fail: None,
        }
    }

    #[test]
    fn prim_unaliased_rejects_an_aliased_destination() {
        assert!(prim_unaliased(&map_get(&[4, 5], &[0, 1, 2])));
        assert!(!prim_unaliased(&map_get(&[4, 2], &[0, 1, 2])));
        assert!(!prim_unaliased(&map_get(&[0], &[0, 1])));
        assert!(!prim_unaliased(&map_get(&[4, 4], &[0, 1])));
        assert!(prim_unaliased(&map_get(&[1], &[3, 6])));
    }

    /// `m#{k1 => v1, …, k10 => v10}`: one `MapPutAssoc` with 21 operands, more than the
    /// x registers (a wide operation).
    fn wide_map_put() -> SsaFunction {
        let n = 21u32;
        SsaFunction {
            id: crate::ssa::FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: n as u16,
            conv: crate::ssa::CallConv::Boxed,
            param_types: alloc::vec![ValType::Term; n as usize],
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: crate::ssa::BlockId(0),
                params: (0..n).map(ValId).collect(),
                instrs: alloc::vec![SsaInstr::Prim {
                    dsts: alloc::vec![ValId(n)],
                    op: PrimOp::MapPutAssoc,
                    args: (0..n).map(ValId).collect(),
                    fail: None,
                }],
                term: SsaTerm::Return(alloc::vec![ValId(n)]),
            }],
            val_types: alloc::vec![ValType::Term; n as usize + 1],
        }
    }

    /// One block: `n` `Term` parameters, the instruction `ins` defining `defs` more values
    /// (`n ..`), returning value `ret`.
    fn wide_fn(n: u32, defs: u32, ins: SsaInstr, ret: u32) -> SsaFunction {
        let mut f = wide_map_put();
        f.arity = n as u16;
        f.param_types = alloc::vec![ValType::Term; n as usize];
        f.blocks[0].params = (0..n).map(ValId).collect();
        f.blocks[0].instrs = alloc::vec![ins];
        f.blocks[0].term = SsaTerm::Return(alloc::vec![ValId(ret)]);
        f.val_types = alloc::vec![ValType::Term; (n + defs) as usize];
        f
    }

    fn prim(dsts: core::ops::Range<u32>, op: PrimOp, args: core::ops::Range<u32>) -> SsaInstr {
        SsaInstr::Prim {
            dsts: dsts.map(ValId).collect(),
            op,
            args: args.map(ValId).collect(),
            fail: None,
        }
    }

    /// The wide operations the check accepts: a map update of each kind (3 chunks), a record
    /// update (3 chunks) and a map lookup (40 keys: 2 leading chunks and the last).
    fn checked_wide_fns() -> Vec<SsaFunction> {
        alloc::vec![
            wide_map_put(),
            wide_fn(41, 1, prim(41..42, PrimOp::MapPutExact, 0..41), 41),
            wide_fn(
                36,
                1,
                prim(
                    36..37,
                    PrimOp::UpdateRecord { size: 40, idxs: (0..35).collect(), inplace: true },
                    0..36,
                ),
                36,
            ),
            wide_fn(41, 40, prim(41..81, PrimOp::MapGetElements, 0..41), 80),
        ]
    }

    /// The wide operations the check rejects for now: a record update by name and a binary
    /// construction (`BsCreateBin`, whose chunk semantics is not written yet).
    fn unchecked_wide_fns() -> Vec<SsaFunction> {
        let seg = BsSegment { kind: BsKind::Binary, unit: 8, flags: 0, bytes: Vec::new() };
        alloc::vec![
            wide_fn(
                21,
                1,
                prim(
                    21..22,
                    PrimOp::PutRecord {
                        record: crate::ssa::RecordRef::Any,
                        create: false,
                        keys: (0..20).collect(),
                    },
                    0..21,
                ),
                21,
            ),
            wide_fn(
                20,
                1,
                prim(20..21, PrimOp::BsCreateBin { unit: 1, segments: alloc::vec![seg; 10] }, 0..20),
                20,
            ),
        ]
    }

    #[test]
    fn certified_lowering_splits_checked_wide_operations() {
        // Stage 101 is open in the certified build for a checked split: it lowers the split
        // function, which is the production split.
        for f in checked_wide_fns() {
            assert!(has_wide_ops(&f));
            let (split, ok) = split_wide_ops_checked(&f, 0);
            assert!(ok, "{:?}", f.blocks[0].instrs[0]);
            assert_eq!(split, split_wide_ops(&f, 0));
            let certified = lower_function_with_atom_mode(&f, 0, crate::build_mode::CERTIFIED)
                .expect("certified build splits it");
            let direct = lower_split_function_mode(&split, crate::build_mode::CERTIFIED)
                .expect("the split function lowers");
            assert_eq!(certified.ssa, direct.ssa);
            assert!(!has_wide_ops(&certified.ssa));
            let production = lower_function_with_atom(&f, 0).expect("production splits it");
            assert!(!has_wide_ops(&production.ssa));
        }
    }

    #[test]
    fn export_rows_arity_checks_each_named_function() {
        let mut prog = SsaProgram::default();
        let mut f = wide_map_put();
        f.id = FuncId(0);
        let params = f.param_types.len() as u32;
        prog.functions.push(f);
        prog.exports.push((1, 2, params, FuncId(0)));
        assert!(export_rows_arity(&prog));
        prog.exports.push((1, 3, params + 1, FuncId(0)));
        assert!(!export_rows_arity(&prog));
        prog.exports[1] = (1, 3, params + 1, FuncId(7));
        assert!(export_rows_arity(&prog), "a row naming no function of the program is not checked");
    }

    #[test]
    fn certified_lowering_rejects_a_wide_failure_into_a_landing() {
        for f in checked_wide_fns() {
            let mut g = f.clone();
            let landing = BlockId(g.blocks.len() as u32);
            let mut blk = g.blocks[0].clone();
            blk.id = landing;
            blk.instrs = alloc::vec![SsaInstr::Prim {
                dsts: alloc::vec![],
                op: PrimOp::GetException,
                args: alloc::vec![],
                fail: None,
            }];
            g.blocks.push(blk);
            if let SsaInstr::Prim { fail, .. } = &mut g.blocks[0].instrs[0] {
                *fail = Some(landing);
            }
            assert!(!wide_fails_plain(&g));
            if let Err(e) = lower_function_with_atom_mode(&g, 0, crate::build_mode::CERTIFIED) {
                assert!(e.message.contains("stage 101") || e.message.contains("verify"), "{}", e.message);
            } else {
                panic!("certified build accepted a wide failure into a landing");
            }
        }
    }

    #[test]
    fn certified_lowering_rejects_unchecked_wide_operations_and_production_splits_them() {
        for f in unchecked_wide_fns() {
            assert!(has_wide_ops(&f));
            let certified = lower_function_with_atom_mode(&f, 0, crate::build_mode::CERTIFIED);
            let message = certified.expect_err("certified build rejects it").message;
            assert!(message.contains("stage 101"), "{message}");
            let (split, ok) = split_wide_ops_checked(&f, 0);
            assert!(!ok);
            assert_eq!(split, split_wide_ops(&f, 0));
        }
    }

    /// Every one-field change of a checked split is rejected: each operand or destination id
    /// moved by one, a failure edge added, the operation kind changed, a row dropped or
    /// duplicated, two rows swapped, and a temporary's type changed or an extra type added.
    #[test]
    fn split_check_rejects_every_mutant() {
        let mut mutants = 0;
        for f in checked_wide_fns() {
            let ins = &f.blocks[0].instrs[0];
            let mut rows: Vec<SsaInstr> = Vec::new();
            let mut types = f.val_types.clone();
            assert!(split_wide_instr(&mut types, &mut rows, 0, ins));
            let n0 = f.val_types.len();
            assert!(split_chunks_ok(ins, &rows, n0, &types));
            let mut reject = |rows: &[SsaInstr], types: &[ValType]| {
                mutants += 1;
                assert!(!split_chunks_ok(ins, rows, n0, types), "{rows:?}");
            };
            for r in 0..rows.len() {
                let SsaInstr::Prim { dsts, args, .. } = &rows[r] else { unreachable!() };
                for (field, len) in [(0, dsts.len()), (1, args.len())] {
                    for i in 0..len {
                        let mut m = rows.clone();
                        if let SsaInstr::Prim { dsts, args, .. } = &mut m[r] {
                            let v = if field == 0 { &mut dsts[i] } else { &mut args[i] };
                            v.0 += 1;
                        }
                        reject(&m, &types);
                    }
                }
                let mut m = rows.clone();
                if let SsaInstr::Prim { fail, .. } = &mut m[r] {
                    *fail = Some(crate::ssa::BlockId(7));
                }
                reject(&m, &types);
                let mut m = rows.clone();
                if let SsaInstr::Prim { op, .. } = &mut m[r] {
                    *op = match op {
                        PrimOp::MapPutAssoc => PrimOp::MapPutExact,
                        PrimOp::MapPutExact | PrimOp::MapGetElements => PrimOp::MapPutAssoc,
                        _ => PrimOp::MapGetElements,
                    };
                }
                reject(&m, &types);
                let m: Vec<SsaInstr> =
                    rows.iter().enumerate().filter(|(i, _)| *i != r).map(|(_, x)| x.clone()).collect();
                reject(&m, &types);
                let mut m = rows.clone();
                m.insert(r, rows[r].clone());
                reject(&m, &types);
                if r + 1 < rows.len() && rows[r] != rows[r + 1] {
                    let mut m = rows.clone();
                    m.swap(r, r + 1);
                    reject(&m, &types);
                }
            }
            for t in n0..types.len() {
                let mut m = types.clone();
                m[t] = ValType::I64;
                reject(&rows, &m);
            }
            let mut m = types.clone();
            m.push(ValType::Term);
            reject(&rows, &m);
        }
        assert!(mutants > 300, "{mutants}");
    }

    #[test]
    fn certified_lowering_skips_elision_and_placement_only() {
        // A function without wide operations lowers in both modes; a certified build runs the
        // same stages minus float-check elision and literal placement, which leave a function
        // without float arithmetic and with a small literal pool unchanged.
        let mut f = wide_map_put();
        f.blocks[0].instrs[0] = SsaInstr::Prim {
            dsts: alloc::vec![ValId(21)],
            op: PrimOp::MapPutAssoc,
            args: (0..3).map(ValId).collect(),
            fail: None,
        };
        let certified = lower_function_with_atom_mode(&f, 0, crate::build_mode::CERTIFIED)
            .expect("certified lowering");
        let production = lower_function_with_atom(&f, 0).expect("production lowering");
        assert_eq!(certified.ssa, production.ssa);
        assert_eq!(certified.safepoints, production.safepoints);
    }
}
