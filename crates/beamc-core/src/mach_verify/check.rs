//! Symbolic co-execution of one selected function against its SSA source.
//!
//! See `mod.rs` for the overall design and `v2-verify-selection-spec` for the statement.
//! Paths are explored from every *task* (the function entry and every labelled SSA block
//! entry). A path ends at the next labelled block entry (where the block contract `E(c)`
//! is checked and the block is queued), at a return, at a tail call, or at a fault. The
//! state at a block entry is reset to `E(c)`, so every block is explored once and loops
//! close without a fixpoint.

// Aeneas-subset style (`AGENTS.md`): explicit index loops and comparisons instead of
// closures, iterator adapters, `Range::contains` or `swap`.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_swap,
    clippy::manual_map,
    clippy::unnecessary_map_or,
    clippy::new_without_default,
    clippy::vec_init_then_push,
    clippy::ptr_arg,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::collapsible_else_if,
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::identity_op,
    clippy::len_zero,
    clippy::if_same_then_else
)]

use crate::abi::{
    GcRootKind, CTX_OFF_EXC_CLASS, CTX_OFF_X_REGS, CTX_X_REG_COUNT, TAG_ATOM, TERM_NIL,
    TERM_THE_NON_VALUE,
};
use crate::lower_rt::{compute_liveness, BsWebs, Liveness, LowFunction, LowProgram};
use crate::mach::{
    csr_regs, reg_info, validate_regalloc_w, AluOp, Cond, LocTable, MachOp, PhysMachFunction,
    RegInfo, RtSym, ShiftOp, NO_SAFEPOINT,
};
use crate::ssa::{BlockId, BsKind, PrimOp, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use crate::ssa_sym::ssa::{
    instr_sym, Kind, OP_ADD_I64, OP_ADD_I64_WRAP, OP_ADD_TERM, OP_BOX_I64, OP_CMP, OP_CONS_HEAD,
    OP_CONS_TAIL, OP_EQ_I64, OP_IS_TAGGED_TUPLE, OP_LT_I64, OP_MAKE_CONS, OP_MAKE_TUPLE,
    OP_SUB_I64, OP_SUB_I64_WRAP, OP_SUB_TERM, OP_TEST_ARITY, OP_TUPLE_GET, OP_TYPE_TEST,
    OP_UNBOX_I64,
};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use crate::witness::PhysLoc;
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

// ---------------------------------------------------------------------------------------------
// Forms (coverage accounting) and rules.
// ---------------------------------------------------------------------------------------------

pub const F_CONST: u16 = 0;
pub const F_LINE: u16 = 1;
pub const F_REDS: u16 = 2;
pub const F_HEAPCHECK: u16 = 3;
pub const F_I64_ARITH: u16 = 4;
pub const F_TERM_ARITH: u16 = 5;
pub const F_I64_CMP: u16 = 6;
pub const F_TUPLE_GET: u16 = 7;
pub const F_CONS_GET: u16 = 8;
pub const F_LITERAL: u16 = 9;
pub const F_CALL_DIRECT: u16 = 10;
pub const F_RETURN: u16 = 11;
pub const F_JUMP: u16 = 12;
pub const F_BRANCH: u16 = 13;
pub const F_TAIL_DIRECT: u16 = 14;
pub const F_UNREACHABLE: u16 = 15;
// Uncovered forms.
pub const F_BOX_UNBOX: u16 = 16;
pub const F_TERM_ARITH_OVF: u16 = 17;
pub const F_MUL_DIV: u16 = 18;
pub const F_TERM_CMP: u16 = 19;
pub const F_MAKE_TUPLE: u16 = 20;
pub const F_MAKE_CONS: u16 = 21;
pub const F_CALL_BIF: u16 = 22;
pub const F_CALL_DYN: u16 = 23;
pub const F_SEND: u16 = 24;
pub const F_RECV: u16 = 25;
pub const F_MAKE_FUN: u16 = 26;
pub const F_PRIM: u16 = 27;
pub const F_CALL_EXC: u16 = 28;
pub const F_RAISE: u16 = 29;
pub const F_SWITCH: u16 = 30;
pub const F_TAIL_DYN: u16 = 31;
pub const F_BS_WEB: u16 = 32;
pub const F_MATCH_CTX: u16 = 33;
pub const F_FLOAT_CONST: u16 = 34;
pub const F_RAWPTR: u16 = 35;
pub const F_BUDGET: u16 = 36;
pub const F_MULTI_RET: u16 = 37;
pub const F_CONST_ATOM_NONTERM: u16 = 38;
pub const FORM_COUNT: usize = 39;

pub fn form_name(f: u16) -> &'static str {
    match f {
        F_CONST => "const",
        F_LINE => "line",
        F_REDS => "reds_check",
        F_HEAPCHECK => "heap_check",
        F_I64_ARITH => "i64_add_sub",
        F_TERM_ARITH => "term_add_sub",
        F_I64_CMP => "i64_cmp",
        F_TUPLE_GET => "tuple_get",
        F_CONS_GET => "cons_head_tail",
        F_LITERAL => "const_literal",
        F_CALL_DIRECT => "call_direct",
        F_RETURN => "return",
        F_JUMP => "jump",
        F_BRANCH => "branch",
        F_TAIL_DIRECT => "tail_call_direct",
        F_UNREACHABLE => "unreachable",
        F_BOX_UNBOX => "box_unbox_i64",
        F_TERM_ARITH_OVF => "term_arith_overflow_edge",
        F_MUL_DIV => "mul_div_rem",
        F_TERM_CMP => "term_cmp",
        F_MAKE_TUPLE => "make_tuple",
        F_MAKE_CONS => "make_cons",
        F_CALL_BIF => "call_bif",
        F_CALL_DYN => "call_apply_fun",
        F_SEND => "send",
        F_RECV => "receive",
        F_MAKE_FUN => "make_fun",
        F_PRIM => "prim",
        F_CALL_EXC => "call_with_handler",
        F_RAISE => "raise",
        F_SWITCH => "switch",
        F_TAIL_DYN => "tail_call_apply_fun_bif",
        F_BS_WEB => "bs_match_web",
        F_MATCH_CTX => "match_ctx_param",
        F_FLOAT_CONST => "float_const",
        F_RAWPTR => "raw_heap_ptr",
        F_BUDGET => "budget",
        F_MULTI_RET => "multi_return",
        F_CONST_ATOM_NONTERM => "const_atom_non_term",
        _ => "?",
    }
}

/// Term-representation rules (each is meant to carry one Lean lemma).
pub const R_SMALL_TAG_AND: usize = 0; // (x & y & 15) == 15  ⇒ small(x) ∧ small(y)
pub const R_TERM_ADD: usize = 1; // small a, small b, ¬ovf ⇒ a + b - 15 = rep(a + b)
pub const R_TERM_SUB: usize = 2; // small a, small b, ¬ovf ⇒ a - b + 15 = rep(a - b)
pub const R_TUPLE_GET: usize = 3; // tuple t ⇒ [t - 2 + 8 (i + 1)] = rep(element i)
pub const R_CONS_GET: usize = 4; // cons l ⇒ [l - 1] = rep(hd), [l + 7] = rep(tl)
pub const R_BOOL_TERM: usize = 5; // (b << 6) | 0x0B = rep(atom b)
pub const R_I64_CMP: usize = 6; // SetCC(c, a, b) = boolWord(c(a, b))
pub const R_CONST: usize = 7; // tagged constants
pub const R_BIF_ARITH: usize = 8; // runtime contract BifAdd / BifSub
pub const R_TAG_BITS: usize = 9; // known tag bits decide immediate type tests
pub const R_HDR_SUBTAG: usize = 10; // boxed header subtag decides boxed type tests
pub const R_EXACT_EQ: usize = 11; // =:= : equal words, or distinct immediates / primary tags
pub const R_BIF_CMP: usize = 12; // runtime contract BifCmp
pub const R_TUPLE_ARITY: usize = 13; // header >> 6 = arity
pub const R_ALLOC: usize = 14; // heap writes inside the reserved, fresh region build the object
pub const R_GC_ALLOC: usize = 15; // runtime contract GcAlloc: reserves `words` at the new heap top
pub const R_BOX_SMALL: usize = 16; // i64 x with (x << 4) >> 4 == x boxes to (x << 4) | 15
pub const R_BOX_BIG: usize = 17; // otherwise a one-limb bignum (sign header, magnitude)
pub const R_UNBOX: usize = 18; // small x unboxes to x >> 4 (arithmetic); fixnum range = small tag
pub const R_TAGGED_TUPLE: usize = 19; // boxed, header = arity << 6, element 1 = tag atom
pub const R_TERM_ORDER: usize = 20; // smalls: term order = signed word order
pub const R_BS_INT_SMALL: usize = 21; // bs_get_integer of ≤ 56 constant bits yields a small
pub const R_EXPANDED_OPERAND: usize = 22; // spike: predicate decided on an operand's word-level expansion
pub const RULE_COUNT: usize = 23;

#[derive(Debug, Clone)]
pub struct FnVerdict {
    pub covered: bool,
    /// First uncovered form (when not covered).
    pub form: u16,
    pub ops: u32,
    pub nodes: u32,
    pub paths: u32,
    pub rules: [u32; RULE_COUNT],
    /// Every uncovered form occurring in the function (bit `form`).
    pub missing: u64,
}

fn mismatch(f: &SsaFunction, what: &str, b: u32, k: u32, pc: usize) -> CompileError {
    let mut m = String::from("verify_selection: ");
    m.push_str(what);
    m.push_str(" (fun ");
    push_num(&mut m, f.id.0 as u64);
    m.push_str(" block ");
    push_num(&mut m, b as u64);
    m.push_str(" instr ");
    push_num(&mut m, k as u64);
    m.push_str(" op ");
    push_num(&mut m, pc as u64);
    m.push(')');
    CompileError::new("verify_selection", m)
}

fn push_num(s: &mut String, mut n: u64) {
    let mut buf = [0u8; 20];
    let mut i = 20;
    if n == 0 {
        s.push('0');
        return;
    }
    while n > 0 {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    while i < 20 {
        s.push(buf[i] as char);
        i += 1;
    }
}

/// `instr_sym` gives `ins` no meaning (`Kind::Unsupported`).
fn sym_unsupported(a: &mut Arena, f: &SsaFunction, ins: &SsaInstr) -> bool {
    let mut uses: Vec<ValId> = Vec::new();
    crate::lower_rt::instr_uses(ins, &mut uses);
    let mut ops: Vec<u32> = Vec::with_capacity(uses.len());
    let mut i = 0;
    while i < uses.len() {
        ops.push(a.val(uses[i].0));
        i += 1;
    }
    instr_sym(a, f, ins, &ops).kind == Kind::Unsupported
}

fn instr_form(f: &SsaFunction, ins: &SsaInstr) -> (u16, bool) {
    match ins {
        SsaInstr::ConstSmall { dst, val } => {
            let ty = f.val_types[dst.0 as usize];
            (
                F_CONST,
                ty == ValType::Term
                    || ty == ValType::I64
                    || (ty == ValType::Bool && (*val == 0 || *val == 1)),
            )
        }
        SsaInstr::ConstAtom { dst, .. } => {
            if f.val_types[dst.0 as usize] == ValType::Term {
                (F_CONST, true)
            } else {
                (F_CONST_ATOM_NONTERM, false)
            }
        }
        SsaInstr::ConstNil { .. } => (F_CONST, true),
        SsaInstr::ConstFloatBits { dst, .. } => {
            (F_FLOAT_CONST, f.val_types[dst.0 as usize] == ValType::F64)
        }
        SsaInstr::Line { .. } => (F_LINE, true),
        SsaInstr::RedsCheck { .. } => (F_REDS, true),
        SsaInstr::HeapCheck { .. } => (F_HEAPCHECK, true),
        SsaInstr::Add {
            dst,
            lhs,
            rhs,
            overflow,
        }
        | SsaInstr::Sub {
            dst,
            lhs,
            rhs,
            overflow,
        } => {
            if f.val_types[dst.0 as usize] == ValType::I64
                && f.val_types[lhs.0 as usize] == ValType::I64
                && f.val_types[rhs.0 as usize] == ValType::I64
            {
                // With an exit: checked (`OP_*_I64`); without: wrapping (`OP_*_I64_WRAP`).
                let _ = overflow;
                (F_I64_ARITH, true)
            } else if f.val_types[dst.0 as usize] == ValType::Term
                && f.val_types[lhs.0 as usize] == ValType::Term
                && f.val_types[rhs.0 as usize] == ValType::Term
            {
                if overflow.is_some() {
                    (F_TERM_ARITH_OVF, false)
                } else {
                    (F_TERM_ARITH, true)
                }
            } else {
                (F_TERM_ARITH, false)
            }
        }
        SsaInstr::Mul { .. } | SsaInstr::IntDiv { .. } | SsaInstr::IntRem { .. } => {
            (F_MUL_DIV, false)
        }
        SsaInstr::CmpEq { dst, lhs, rhs } | SsaInstr::CmpLt { dst, lhs, rhs } => {
            if f.val_types[lhs.0 as usize] == ValType::I64
                && f.val_types[rhs.0 as usize] == ValType::I64
                && f.val_types[dst.0 as usize] == ValType::Bool
            {
                (F_I64_CMP, true)
            } else {
                (F_TERM_CMP, false)
            }
        }
        SsaInstr::BoxI64 { dst, src } => (
            F_BOX_UNBOX,
            f.val_types[src.0 as usize] == ValType::I64
                && f.val_types[dst.0 as usize] == ValType::Term,
        ),
        SsaInstr::UnboxI64 { dst, src, .. } => (
            F_BOX_UNBOX,
            f.val_types[src.0 as usize] == ValType::Term
                && f.val_types[dst.0 as usize] == ValType::I64,
        ),
        SsaInstr::MakeTuple {
            dst, stack_alloc, ..
        } => (
            F_MAKE_TUPLE,
            !*stack_alloc && f.val_types[dst.0 as usize] == ValType::Term,
        ),
        SsaInstr::MakeCons { .. } => (F_MAKE_CONS, true),
        SsaInstr::TupleGet { dst, tuple, .. } => (
            F_TUPLE_GET,
            f.val_types[tuple.0 as usize] == ValType::Term
                && f.val_types[dst.0 as usize] == ValType::Term,
        ),
        SsaInstr::ConsHead { dst, list } | SsaInstr::ConsTail { dst, list } => (
            F_CONS_GET,
            f.val_types[list.0 as usize] == ValType::Term
                && f.val_types[dst.0 as usize] == ValType::Term,
        ),
        SsaInstr::ConstLiteral { .. } => (F_LITERAL, true),
        SsaInstr::CallDirect { exc, dsts, .. } => {
            if exc.is_some() {
                (F_CALL_EXC, false)
            } else if dsts.len() > 1 {
                (F_MULTI_RET, false)
            } else {
                (F_CALL_DIRECT, true)
            }
        }
        SsaInstr::CallBif { .. } => (F_CALL_BIF, false),
        SsaInstr::CallApply { .. } | SsaInstr::CallFun { .. } => (F_CALL_DYN, false),
        SsaInstr::Send { .. } => (F_SEND, false),
        SsaInstr::RecvPeek { .. } | SsaInstr::RecvWait { .. } | SsaInstr::RecvRemove => {
            (F_RECV, false)
        }
        SsaInstr::MakeFun { .. } => (F_MAKE_FUN, false),
        SsaInstr::Prim { .. } => {
            let mut a = Arena::new();
            let mut ops: Vec<u32> = Vec::new();
            let mut uses: Vec<ValId> = Vec::new();
            crate::lower_rt::instr_uses(ins, &mut uses);
            let mut i = 0;
            while i < uses.len() {
                ops.push(a.val(uses[i].0));
                i += 1;
            }
            let is = instr_sym(&mut a, f, ins, &ops);
            (
                F_PRIM,
                is.kind == Kind::Pure && prim_has_rule(&a, is.defs[0].1),
            )
        }
    }
}

/// Primitive predicates with a Mach rule.
fn prim_has_rule(a: &Arena, n: u32) -> bool {
    match a.get(n) {
        Node::Op(op, _, _) => {
            (op >= OP_TYPE_TEST && op < OP_TYPE_TEST + 17 && type_rule(op - OP_TYPE_TEST).is_some())
                || op == OP_TEST_ARITY
                || op == OP_IS_TAGGED_TUPLE
                || (op >= OP_CMP && op < OP_CMP + 6)
        }
        _ => false,
    }
}

/// Representation rule of type tests (`term.rs` layout): `(mask, immediate, header subtags)`;
/// a term passes iff `x & mask == immediate` (when `mask != 0`) or it is boxed with one of
/// the header subtags. `List` is `Nil` or a primary-list pointer.
fn type_rule(code: u16) -> Option<(u64, u64, &'static [u64])> {
    use crate::abi::*;
    const INT: [u64; 2] = [HDR_BIGNUM_POS, HDR_BIGNUM_NEG];
    const FLOAT: [u64; 1] = [HDR_FLOAT];
    const NUM: [u64; 3] = [HDR_BIGNUM_POS, HDR_BIGNUM_NEG, HDR_FLOAT];
    const NONE_: [u64; 0] = [];
    const PID: [u64; 1] = [HDR_EXT_PID];
    const REF: [u64; 3] = [HDR_REF, HDR_EXT_REF, HDR_RESOURCE_BIN];
    const PORT: [u64; 1] = [HDR_EXT_PORT];
    const TUP: [u64; 1] = [HDR_TUPLE];
    const MAP: [u64; 1] = [HDR_MAP];
    const FUN: [u64; 2] = [HDR_FUN, HDR_EXPORT];
    const REC: [u64; 1] = [HDR_NATIVE_RECORD];
    match code {
        0 => Some((TAG_SMALL_MASK, TAG_SMALL, &INT)),
        1 => Some((0, 0, &FLOAT)),
        2 => Some((TAG_SMALL_MASK, TAG_SMALL, &NUM)),
        3 => Some((TAG_IMMED2_MASK, TAG_ATOM, &NONE_)),
        4 => Some((TAG_IMMED2_MASK, TAG_PID, &PID)),
        5 => Some((0, 0, &REF)),
        6 => Some((TAG_IMMED2_MASK, TAG_PORT, &PORT)),
        7 => Some((u64::MAX, TERM_NIL, &NONE_)),
        10 => Some((0, 0, &NONE_)),
        11 => Some((TAG_PRIMARY_MASK, TAG_PRIMARY_LIST, &NONE_)),
        12 => Some((0, 0, &TUP)),
        13 => Some((0, 0, &MAP)),
        14 => Some((0, 0, &FUN)),
        15 => Some((
            !(1u64 << IMMED2_SHIFT),
            crate::abi::encode_atom(crate::abi::ATOM_FALSE),
            &NONE_,
        )),
        16 => Some((0, 0, &REC)),
        _ => None,
    }
}

fn term_form(t: &SsaTerm) -> (u16, bool) {
    match t {
        SsaTerm::Return(vs) => (F_RETURN, vs.len() == 1),
        SsaTerm::Jump { .. } => (F_JUMP, true),
        SsaTerm::Branch { .. } => (F_BRANCH, true),
        SsaTerm::TailCallDirect { .. } => (F_TAIL_DIRECT, true),
        SsaTerm::Unreachable => (F_UNREACHABLE, true),
        SsaTerm::Raise { .. } => (F_RAISE, true),
        SsaTerm::Switch { .. } => (F_SWITCH, false),
        SsaTerm::TailCallApply { .. }
        | SsaTerm::TailCallFun { .. }
        | SsaTerm::TailCallBif { .. } => (F_TAIL_DYN, false),
    }
}

// ---------------------------------------------------------------------------------------------
// Symbolic machine state.
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Flags {
    None,
    /// `cmp a, b` (also `sub`): every integer condition.
    Cmp(u32, u32),
    /// After `add a, b`: overflow conditions; `Eq`/`Ne` of the sum on x86-64.
    Add(u32, u32, u32),
    /// x86-64 zero flag of a result only (`Eq`/`Ne` against zero).
    Zero(u32),
    Mul(u32, u32),
    /// After the reduction decrement `sub reds, imm`.
    Reds,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Fact {
    cond: Cond,
    a: u32,
    b: u32,
    /// `Add` flags carry the sum's operands: `cond` ∈ {Ovf, NoOvf} of `a + b`.
    add: bool,
}

/// Where the SSA side is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Pend {
    None,
    /// Call instruction `k` issued as call `c`; results are `CallRet(c, i)` until the
    /// exception check resolves.
    Call(u32, u32),
    /// A runtime slow path of instruction `k` returned `CallRet(c, 0)` (BifAdd / BifSub).
    Helper(u32, u32),
    /// An exception is propagating out of the function (no handler).
    Raising,
}

#[derive(Debug, Clone)]
struct St {
    pc: usize,
    regs: [u32; 64],
    flags: Flags,
    /// Bytes of the current frame below the entry `sp` (0 outside the frame).
    delta: i32,
    /// Stack words keyed by offset from the entry `sp`.
    slots: Vec<(i32, u32)>,
    /// `ctx` words keyed by offset.
    ctxw: Vec<(i32, u32)>,
    epoch: u32,
    facts: Vec<Fact>,
    b: u32,
    k: u32,
    /// First instruction whose value may still be materialized by the machine code (pure
    /// instructions retired early are still folded: start after the last effect).
    ek: u32,
    /// Successor chosen by the terminator (`NONE` while undecided).
    succ: u32,
    pend: Pend,
    /// Block parameters entered by fall-through: (param, symbol).
    alias: Vec<(u32, u32)>,
    /// Labelled block entry this path started at (`NONE` for the function entry).
    start: u32,
    /// The reduction budget ran out on this path: the next effect must be a `Yield`.
    must_yield: bool,
    /// A `RedsCheck` was retired without its decrement (the decrement may follow later).
    reds_owed: bool,
    /// The (block, instr) of the last RedsCheck retired without its decrement.
    owed_at: (u32, u32),
    /// Hypothetical predicate outcomes while enumerating SSA paths (`arrive`).
    hyps: Vec<(u32, bool)>,
    /// Heap words written since the last call: (base, byte offset, value).
    hwrites: Vec<(u32, i64, u32)>,
    /// A `HeapCheck` (block, instr, words) retired before its machine check completed.
    hc_owed: (u32, u32, u32),
    /// Reserved heap: `[base, base + bytes)` is free (`NONE` base: nothing reserved).
    reserve: (u32, i64),
}

struct Cx<'a> {
    low: &'a LowFunction,
    f: &'a SsaFunction,
    mf: &'a PhysMachFunction,
    target: Target,
    ri: RegInfo,
    nothrow: &'a [bool],
    locs: LocTable,
    lv: Liveness,
    ar: Arena,
    label_at: Vec<u32>,
    queued: Vec<bool>,
    tasks: Vec<u32>,
    /// Spike (P1): per label, the register copies `(reg, value)` every arriving edge agrees on
    /// (meet of the incoming states); `None` before the first arrival.
    copies: Vec<Option<Vec<(u8, u32)>>>,
    /// Spike (P1): the label's task has been explored with its current `copies`.
    explored: Vec<bool>,
    /// Constant-defined values: their representation word (`NONE` otherwise).
    konst: Vec<u32>,
    /// (block, instr) defining each value (`NONE` for parameters).
    def_site: Vec<(u32, u32)>,
    /// Per block: (pred, arm) when its only SSA predecessor edge is arm `arm` of the branch
    /// ending `pred` (`NONE` otherwise).
    entry_edge: Vec<(u32, bool)>,
    /// First `low.safepoints` index of each block.
    sp_base: Vec<u32>,
    calls: u32,
    budget: u64,
    paths: u32,
    rules: [u32; RULE_COUNT],
    csrs: &'static [u8],
    /// (machine safepoint index, LowerRt safepoint index) of every call checked.
    sp_pairs: Vec<(u32, u32)>,
    entry_fresh: [u32; 64],
    pending: Vec<Vec<St>>,
    /// BifCmp calls: (call, lhs word, rhs word) with `exact`.
    cmp_calls: Vec<(u32, u32, u32)>,
    stamp: Vec<u32>,
    stamp_tag: u32,
    why: &'static str,
    why_b: u32,
    /// Spike (P1) diagnostics: the last undecided SSA branch.
    why_dbg: String,
    deny: Vec<(u32, u32)>,
    retry: bool,
    /// Spike (P1, M2): nesting of merged-label continuations, and a covered=false abort.
    inline_depth: u32,
    expand_depth: u32,
    /// Spike (P1, M2): SSA continuations that end in this block (merged-label tails).
    m2_alts: Vec<St>,
    abort: bool,
}

const MAX_PATHS_PER_FN: u32 = 1 << 16;

pub fn verify_selection_fn(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
    nothrow: &[bool],
    entry_match_ctx: u64,
) -> Result<FnVerdict, CompileError> {
    let low = &prog.functions[fi];
    let f = &low.ssa;
    let mut verdict = FnVerdict {
        covered: false,
        form: 0,
        ops: mf.ops.len() as u32,
        nodes: 0,
        paths: 0,
        rules: [0; RULE_COUNT],
        missing: 0,
    };
    if mf.id != f.id {
        return Err(mismatch(f, "function id mismatch", 0, 0, 0));
    }
    // The frame holds every saved CSR slot (and the AArch64 LR slot): the encoders place them
    // with a saturating subtraction, so a too-small frame would alias slots (MachEv premise).
    let nsaved = mf.saved_csr_mask.count_ones() as u64
        + match target {
            Target::LinuxX86_64 => 0,
            _ => 1,
        };
    let fs = mf.frame_size as u64;
    if fs >= (1u64 << 31) || (fs != 0 && 8 * nsaved > fs) || (fs == 0 && mf.saved_csr_mask != 0) {
        return Err(mismatch(
            f,
            "frame too small for its saved registers",
            0,
            0,
            0,
        ));
    }
    // Coverage: every instruction / terminator must have a rule, and no instruction the
    // shared layer calls `Unsupported` is ever covered (the L2 theorem says nothing there).
    let mut probe = Arena::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            let (form, mut ok) = instr_form(f, &blk.instrs[k]);
            if ok && sym_unsupported(&mut probe, f, &blk.instrs[k]) {
                ok = false;
            }
            if !ok {
                if verdict.missing == 0 {
                    verdict.form = form;
                }
                verdict.missing |= 1u64 << form;
            }
            k += 1;
        }
        let (form, ok) = term_form(&blk.term);
        if !ok {
            if verdict.missing == 0 {
                verdict.form = form;
            }
            verdict.missing |= 1u64 << form;
        }
        b += 1;
    }
    if verdict.missing != 0 {
        return Ok(verdict);
    }
    let mut v = 0;
    while v < f.val_types.len() {
        if f.val_types[v] == ValType::RawHeapPtr {
            verdict.form = F_RAWPTR;
            return Ok(verdict);
        }
        v += 1;
    }
    if entry_match_ctx != 0 {
        verdict.form = F_MATCH_CTX;
        return Ok(verdict);
    }
    if f.ret_types.len() > 1 || f.blocks.is_empty() {
        verdict.form = F_MULTI_RET;
        return Ok(verdict);
    }
    let lv = compute_liveness(f);
    let webs = crate::lower_rt::bs_webs_lv(f, &lv);
    if webs.count != 0 {
        verdict.form = F_BS_WEB;
        return Ok(verdict);
    }
    // The liveness certificate is checked (with the safepoint table) by the proved checker.
    crate::lower_rt::verify_lower_rt(f, &lv, &webs, &low.safepoints)?;
    let locs = validate_regalloc_w(f, &lv, &webs, target, &mf.regalloc)?;
    let mut cx = Cx {
        low,
        f,
        mf,
        target,
        ri: reg_info(target),
        nothrow,
        locs,
        lv,
        ar: Arena::new(),
        label_at: Vec::new(),
        queued: Vec::new(),
        tasks: Vec::new(),
        copies: Vec::new(),
        explored: Vec::new(),
        konst: Vec::new(),
        def_site: Vec::new(),
        entry_edge: Vec::new(),
        sp_base: Vec::new(),
        calls: 0,
        budget: 64 * (mf.ops.len() as u64) + 4096,
        paths: 0,
        rules: [0; RULE_COUNT],
        csrs: csr_regs(target),
        sp_pairs: Vec::new(),
        entry_fresh: [NONE; 64],
        pending: Vec::new(),
        cmp_calls: Vec::new(),
        stamp: Vec::new(),
        stamp_tag: 0,
        why: "",
        why_b: 0,
        why_dbg: String::new(),
        deny: Vec::new(),
        retry: false,
        inline_depth: 0,
        expand_depth: 0,
        m2_alts: Vec::new(),
        abort: false,
    };
    let _ = &webs_unused(&webs);
    cx.prepare()?;
    let mut r = cx.run();
    let mut attempts = 0;
    while cx.retry && attempts < 64 {
        // A constant assumed hoisted into its location was not there on some edge: drop the
        // assumption for that block and re-verify from scratch.
        cx.reset();
        r = cx.run();
        attempts += 1;
    }
    if let Ok(true) = r {
        if let Err(e) = cx.check_sp_pairs() {
            r = Err(e);
        }
    }
    verdict.nodes = cx.ar.nodes.len() as u32;
    verdict.paths = cx.paths;
    verdict.rules = cx.rules;
    match r {
        Ok(true) => {
            verdict.covered = true;
            Ok(verdict)
        }
        Ok(false) => {
            verdict.form = F_BUDGET;
            Ok(verdict)
        }
        Err(e) => Err(e),
    }
}

fn webs_unused(_w: &BsWebs) -> u32 {
    0
}

impl<'a> Cx<'a> {
    fn prepare(&mut self) -> Result<(), CompileError> {
        let f = self.f;
        let nl = self.mf.num_labels as usize;
        self.label_at.resize(nl, NONE);
        let mut i = 0;
        while i < self.mf.ops.len() {
            if let MachOp::Label(l) = self.mf.ops[i] {
                let l = l as usize;
                if l >= nl || self.label_at[l] != NONE {
                    return Err(mismatch(f, "label out of range or bound twice", 0, 0, i));
                }
                self.label_at[l] = i as u32;
            }
            i += 1;
        }
        self.queued.resize(f.blocks.len(), false);
        self.copies.resize(f.blocks.len(), None);
        self.explored.resize(f.blocks.len(), false);
        self.konst.resize(f.val_types.len(), NONE);
        self.def_site.resize(f.val_types.len(), (NONE, NONE));
        // Predecessor edges: count all, remember the single branch arm.
        let nb = f.blocks.len();
        let mut npred: Vec<u32> = Vec::new();
        npred.resize(nb, 0);
        self.entry_edge.resize(nb, (NONE, false));
        let mut succs: Vec<crate::ssa::BlockId> = Vec::new();
        let mut b = 0;
        while b < nb {
            succs.clear();
            crate::lower_rt::term_succs(&f.blocks[b].term, &mut succs);
            let mut i = 0;
            while i < succs.len() {
                let c = succs[i].0 as usize;
                if c < nb {
                    npred[c] += 1;
                    let arm = match &f.blocks[b].term {
                        SsaTerm::Branch {
                            then_bb, else_bb, ..
                        } => {
                            if then_bb.0 == else_bb.0 {
                                None
                            } else {
                                Some(then_bb.0 as usize == c)
                            }
                        }
                        _ => None,
                    };
                    self.entry_edge[c] = match arm {
                        Some(t) => (b as u32, t),
                        None => (NONE, false),
                    };
                }
                i += 1;
            }
            b += 1;
        }
        // Side exits are predecessor edges too.
        let mut b = 0;
        while b < nb {
            let mut k = 0;
            while k < f.blocks[b].instrs.len() {
                if let Some(x) = crate::lower_rt::instr_side_exit(&f.blocks[b].instrs[k]) {
                    if (x.0 as usize) < nb {
                        npred[x.0 as usize] += 2;
                    }
                }
                k += 1;
            }
            b += 1;
        }
        let mut c = 0;
        while c < nb {
            if npred[c] != 1 || c == 0 {
                self.entry_edge[c] = (NONE, false);
            }
            c += 1;
        }
        let mut defs: Vec<ValId> = Vec::new();
        let mut b = 0;
        while b < f.blocks.len() {
            let mut k = 0;
            while k < f.blocks[b].instrs.len() {
                defs.clear();
                crate::lower_rt::instr_defs(&f.blocks[b].instrs[k], &mut defs);
                let mut i = 0;
                while i < defs.len() {
                    self.def_site[defs[i].0 as usize] = (b as u32, k as u32);
                    i += 1;
                }
                k += 1;
            }
            b += 1;
        }
        let mut b = 0;
        while b < f.blocks.len() {
            let mut k = 0;
            while k < f.blocks[b].instrs.len() {
                let ins = &f.blocks[b].instrs[k];
                if let Some(dst) = const_dst(ins) {
                    let is = instr_sym(&mut self.ar, f, ins, &[]);
                    if is.defs.len() == 1 {
                        let st = St::dummy();
                        let w = self.word_of(&st, is.defs[0].1, f.val_types[dst.0 as usize]);
                        self.konst[dst.0 as usize] = w;
                    }
                }
                k += 1;
            }
            b += 1;
        }
        // Safepoint table offsets per block.
        self.sp_base.resize(f.blocks.len() + 1, 0);
        let sps = &self.low.safepoints;
        let mut i = 0;
        while i < sps.len() {
            let blk = sps[i].block as usize;
            if blk < f.blocks.len() {
                self.sp_base[blk + 1] += 1;
            }
            i += 1;
        }
        let mut b = 0;
        while b < f.blocks.len() {
            self.sp_base[b + 1] += self.sp_base[b];
            b += 1;
        }
        Ok(())
    }

    fn reset(&mut self) {
        self.retry = false;
        let mut i = 0;
        while i < self.queued.len() {
            self.queued[i] = false;
            self.copies[i] = None;
            self.explored[i] = false;
            i += 1;
        }
        self.tasks.clear();
        self.abort = false;
        self.inline_depth = 0;
        self.sp_pairs.clear();
        self.cmp_calls.clear();
        let mut i = 0;
        while i < self.pending.len() {
            self.pending[i].clear();
            i += 1;
        }
        self.paths = 0;
        self.budget = 64 * (self.mf.ops.len() as u64) + 4096;
    }

    /// Machine safepoint indices are the LowerRt entries actually called, in order: the map
    /// is a function, strictly increasing, and onto `0..mf.safepoints.len()`.
    fn check_sp_pairs(&mut self) -> Result<(), CompileError> {
        let n = self.mf.safepoints.len();
        let mut low_of: Vec<u32> = Vec::new();
        low_of.resize(n, NONE);
        let mut i = 0;
        while i < self.sp_pairs.len() {
            let (j, l) = self.sp_pairs[i];
            let j = j as usize;
            if j >= n || (low_of[j] != NONE && low_of[j] != l) {
                return Err(mismatch(
                    self.f,
                    "safepoint index maps to two instructions",
                    0,
                    0,
                    j,
                ));
            }
            low_of[j] = l;
            i += 1;
        }
        let mut j = 0;
        let mut prev = NONE;
        while j < n {
            let l = low_of[j];
            // An entry no call on any machine path uses describes unreachable code only
            // (every reachable path was explored), so it is never consulted.
            if l != NONE && prev != NONE && l <= prev {
                return Err(mismatch(
                    self.f,
                    "safepoint indices out of LowerRt order",
                    0,
                    0,
                    j,
                ));
            }
            if l != NONE {
                prev = l;
            }
            j += 1;
        }
        Ok(())
    }

    fn err(&self, st: &St, what: &str) -> CompileError {
        mismatch(self.f, what, st.b, st.k, st.pc)
    }

    // ---------------------------------------------------------------------------------
    // SSA side helpers.
    // ---------------------------------------------------------------------------------

    /// The symbol the SSA side expects for `v` on this path.
    fn sem(&mut self, st: &St, v: ValId) -> u32 {
        let mut i = 0;
        while i < st.alias.len() {
            if st.alias[i].0 == v.0 {
                return st.alias[i].1;
            }
            i += 1;
        }
        let c = self.konst[v.0 as usize];
        if c != NONE {
            return c;
        }
        self.ar.val(v.0)
    }

    fn vtype(&self, v: ValId) -> ValType {
        self.f.val_types[v.0 as usize]
    }

    fn has_fact(&self, st: &St, cond: Cond, a: u32, b: u32, add: bool) -> bool {
        let mut i = 0;
        while i < st.facts.len() {
            let x = st.facts[i];
            if x.cond == cond && x.a == a && x.b == b && x.add == add {
                return true;
            }
            if add && x.add && x.cond == cond && x.a == b && x.b == a {
                return true;
            }
            // Operand swap: valid for order/equality conditions only; `Ovf`/`NoOvf` of
            // `b - a` say nothing about `a - b` (e.g. a = 0, b = i64::MIN).
            if !add
                && !x.add
                && x.a == b
                && x.b == a
                && cond != Cond::Ovf
                && cond != Cond::NoOvf
                && cond != Cond::MulOvf
                && x.cond == swap_cond(cond)
            {
                return true;
            }
            i += 1;
        }
        false
    }

    /// `small(x)` from a tag test `(x [& y] & 15) == 15` on this path.
    fn is_small(&mut self, st: &St, x: u32) -> bool {
        if let Some(c) = self.ar.imm_of(x) {
            return c & 0xF == 0xF;
        }
        if let Node::Val(v) = self.ar.get(x) {
            if self.bs_small_int(v) {
                self.rules[R_BS_INT_SMALL] += 1;
                return true;
            }
        }
        let fifteen = self.ar.imm(15);
        let mut i = 0;
        while i < st.facts.len() {
            let ft = st.facts[i];
            if ft.cond == Cond::Eq && !ft.add && ft.b == fifteen {
                if let Node::And(p, q) = self.ar.get(ft.a) {
                    let tested = if q == fifteen {
                        p
                    } else if p == fifteen {
                        q
                    } else {
                        NONE
                    };
                    if tested == x {
                        self.rules[R_SMALL_TAG_AND] += 1;
                        return true;
                    }
                    if tested != NONE {
                        if let Node::And(r, s) = self.ar.get(tested) {
                            if r == x || s == x {
                                self.rules[R_SMALL_TAG_AND] += 1;
                                return true;
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        false
    }

    /// Machine-level expansion of the pure SSA instruction `ins` under the path facts,
    /// or `NONE` if no rule applies yet. The value-level meaning comes from the shared
    /// layer (`ssa_sym::ssa::instr_sym`); the rule table (`word_of`) relates it to words.
    fn expand(&mut self, st: &St, ins: &SsaInstr) -> u32 {
        let mut uses: Vec<ValId> = Vec::new();
        crate::lower_rt::instr_uses(ins, &mut uses);
        let mut ops: Vec<u32> = Vec::with_capacity(uses.len());
        let mut i = 0;
        while i < uses.len() {
            let s = self.sem(st, uses[i]);
            ops.push(s);
            i += 1;
        }
        let w = self.expand_ops(st, ins, &ops);
        if w != NONE || self.expand_depth >= 3 {
            return w;
        }
        // Spike rule (P1): an operand whose sinkable definition (allocation) was skipped and
        // never named stands for the object that definition builds on this path (nested
        // allocation: a cons of a fresh tuple). Tried only when the named operands fail.
        let mut alt = false;
        let mut i = 0;
        while i < uses.len() {
            if ops[i] == self.ar.val(uses[i].0) && self.sinkable(uses[i]) {
                if let Some((b, k)) = self.def_of(uses[i]) {
                    let d = self.f.blocks[b as usize].instrs[k as usize].clone();
                    self.expand_depth += 1;
                    let e = self.expand(st, &d);
                    self.expand_depth -= 1;
                    if e != NONE {
                        ops[i] = e;
                        alt = true;
                    }
                }
            }
            i += 1;
        }
        if !alt {
            return NONE;
        }
        self.expand_ops(st, ins, &ops)
    }

    fn expand_ops(&mut self, st: &St, ins: &SsaInstr, ops: &[u32]) -> u32 {
        let is = instr_sym(&mut self.ar, self.f, ins, ops);
        match is.kind {
            Kind::Pure | Kind::Fallible | Kind::Raising => {}
            _ => return NONE,
        }
        if is.defs.len() != 1 {
            return NONE;
        }
        if is.kind == Kind::Fallible && !self.fails_false(st, is.fails) {
            return NONE;
        }
        let ty = self.vtype(is.defs[0].0);
        let w = self.word_of(st, is.defs[0].1, ty);
        // A Term-typed predicate result is the atom `true` / `false`.
        if w != NONE && ty == ValType::Term {
            if let Node::Op(op, _, _) = self.ar.get(is.defs[0].1) {
                if is_predicate(op) {
                    if let Some(t) = self.ar.imm_of(w) {
                        self.rules[R_BOOL_TERM] += 1;
                        return self.ar.imm((t << 6) | TAG_ATOM);
                    }
                }
            }
        }
        w
    }

    /// Known bits of word `x` on this path: (mask, value), plus excluded (mask, value) pairs.
    fn known_bits(&mut self, st: &St, x: u32) -> (u64, u64) {
        if let Some(c) = self.ar.imm_of(x) {
            return (u64::MAX, c);
        }
        let mut km = 0u64;
        let mut kv = 0u64;
        let mut i = 0;
        while i < st.facts.len() {
            let ft = st.facts[i];
            if ft.cond == Cond::Eq && !ft.add {
                if let Some(c) = self.ar.imm_of(ft.b) {
                    if ft.a == x {
                        km = u64::MAX;
                        kv = c;
                    } else if let Some(m) = self.masked(ft.a, x) {
                        km |= m;
                        kv = (kv & !m) | (c & m);
                    }
                }
            }
            i += 1;
        }
        (km, kv)
    }

    /// `n` is `x & m` for an immediate `m`.
    fn masked(&self, n: u32, x: u32) -> Option<u64> {
        if let Node::And(p, q) = self.ar.get(n) {
            if p == x {
                return self.ar.imm_of(q);
            }
            if q == x {
                return self.ar.imm_of(p);
            }
        }
        None
    }

    fn bits_eq(&mut self, st: &St, x: u32, m: u64, i: u64) -> bool {
        let (km, kv) = self.known_bits(st, x);
        km & m == m && kv & m == i & m
    }

    fn bits_ne(&mut self, st: &St, x: u32, m: u64, i: u64) -> bool {
        let (km, kv) = self.known_bits(st, x);
        if (kv ^ i) & m & km != 0 {
            return true;
        }
        // An explicit `x & m != i` / `x != i`.
        let mut j = 0;
        while j < st.facts.len() {
            let ft = st.facts[j];
            if ft.cond == Cond::Ne && !ft.add && self.ar.imm_of(ft.b) == Some(i) {
                if (m == u64::MAX && ft.a == x) || self.masked(ft.a, x) == Some(m) {
                    return true;
                }
            }
            j += 1;
        }
        false
    }

    /// The header subtag of boxed `x` (`[x - 2] & HDR_SUBTAG_MASK`): known value, or the set
    /// of excluded values.
    fn subtag_facts(&mut self, st: &St, x: u32) -> (Option<u64>, Vec<u64>) {
        let m2 = self.ar.imm(2u64.wrapping_neg());
        let addr = self.ar.add(x, m2, false);
        let hdr = self.ar.intern(Node::Load(addr, st.epoch));
        let mut known = None;
        let mut ex: Vec<u64> = Vec::new();
        let mut i = 0;
        while i < st.facts.len() {
            let ft = st.facts[i];
            if !ft.add && ft.a == hdr && ft.cond == Cond::Eq {
                if let Some(c) = self.ar.imm_of(ft.b) {
                    known = Some(c & crate::abi::HDR_SUBTAG_MASK);
                }
            }
            if !ft.add && self.masked(ft.a, hdr) == Some(crate::abi::HDR_SUBTAG_MASK) {
                if let Some(c) = self.ar.imm_of(ft.b) {
                    if ft.cond == Cond::Eq {
                        known = Some(c);
                    } else if ft.cond == Cond::Ne {
                        ex.push(c);
                    }
                }
            }
            i += 1;
        }
        (known, ex)
    }

    /// Truth of a value-level predicate on this path (rule table, predicate side).
    fn truth_of(&mut self, st: &St, op: u16, a: u32, b: u32) -> Option<bool> {
        let r = self.truth_of_raw(st, op, a, b);
        if r.is_some() {
            return r;
        }
        // Spike rule (P1, M1): an operand named by its SSA value whose pure definition the
        // machine computed without the name being folded (a field load the predicate tests
        // directly): decide on the definition's word-level expansion on this path, the same
        // expansion `fold` uses. Facts are about machine words, so only the expansion can
        // match them.
        let a2 = self.word_expansion(st, a);
        let b2 = if b == NONE { NONE } else { self.word_expansion(st, b) };
        if a2 == NONE && b2 == NONE {
            return None;
        }
        let a3 = if a2 == NONE { a } else { a2 };
        let b3 = if b2 == NONE { b } else { b2 };
        let r = self.truth_of_raw(st, op, a3, b3);
        if r.is_some() {
            self.rules[R_EXPANDED_OPERAND] += 1;
        }
        r
    }

    /// The word-level expansion of `Val(v)` when `v` has a pure definition (`NONE` else).
    fn word_expansion(&mut self, st: &St, n: u32) -> u32 {
        let v = match self.ar.get(n) {
            Node::Val(v) => v,
            _ => return NONE,
        };
        if self.expand_depth >= 3 {
            return NONE;
        }
        let (b, k) = match self.def_of(ValId(v)) {
            Some(d) => d,
            None => return NONE,
        };
        let ins = self.f.blocks[b as usize].instrs[k as usize].clone();
        if pure_dst(&ins).is_none() || const_dst(&ins).is_some() {
            return NONE;
        }
        self.expand_depth += 1;
        let e = self.expand(st, &ins);
        self.expand_depth -= 1;
        e
    }

    fn truth_of_raw(&mut self, st: &St, op: u16, a: u32, b: u32) -> Option<bool> {
        if op == OP_EQ_I64 || op == OP_LT_I64 {
            let c = if op == OP_EQ_I64 { Cond::Eq } else { Cond::Lt };
            if self.has_fact(st, c, a, b, false) {
                return Some(true);
            }
            if self.has_fact(st, crate::mach::negate_cond(c), a, b, false) {
                return Some(false);
            }
            return None;
        }
        if op >= OP_TYPE_TEST && op < OP_TYPE_TEST + 17 {
            return self.type_truth(st, op - OP_TYPE_TEST, a);
        }
        if op == OP_TEST_ARITY {
            let n = match self.ar.get(b) {
                Node::Int(n) => n as u64,
                _ => return None,
            };
            let m2 = self.ar.imm(2u64.wrapping_neg());
            let addr = self.ar.add(a, m2, false);
            let hdr = self.ar.intern(Node::Load(addr, st.epoch));
            let ar_ = self.ar.shift(ShiftOp::Shr, hdr, 6);
            let nn = self.ar.imm(n);
            if self.has_fact(st, Cond::Eq, ar_, nn, false) {
                self.rules[R_TUPLE_ARITY] += 1;
                return Some(true);
            }
            if self.has_fact(st, Cond::Ne, ar_, nn, false) {
                self.rules[R_TUPLE_ARITY] += 1;
                return Some(false);
            }
            // Whole-header compares: a tuple header is `arity << 6 | HDR_TUPLE`.
            let want = self.ar.imm((n << 6) | crate::abi::HDR_TUPLE);
            if self.has_fact(st, Cond::Eq, hdr, want, false) {
                self.rules[R_TUPLE_ARITY] += 1;
                return Some(true);
            }
            if self.has_fact(st, Cond::Ne, hdr, want, false) {
                // `TestArity` is only defined on tuples (its SSA step on anything else is
                // stuck, excluded by the source-safety premise): the operand's header is
                // `arity << 6 | HDR_TUPLE`, so a different header word means another arity.
                self.rules[R_TUPLE_ARITY] += 1;
                return Some(false);
            }
            return None;
        }
        if op == OP_CMP || op == OP_CMP + 1 {
            let t = self.exact_eq_truth(st, a, b);
            return match t {
                Some(t) => Some(if op == OP_CMP { t } else { !t }),
                None => None,
            };
        }
        if op == OP_IS_TAGGED_TUPLE {
            return self.tagged_tuple_truth(st, a, b);
        }
        if op == OP_CMP + 4 || op == OP_CMP + 5 {
            // Term `<` / `>=`: smalls compare as words; otherwise the BifCmp order result.
            let lt = self.term_lt_truth(st, a, b);
            return match lt {
                Some(t) => Some(if op == OP_CMP + 4 { t } else { !t }),
                None => None,
            };
        }
        if op == OP_CMP + 2 || op == OP_CMP + 3 {
            let t = self.arith_eq_truth(st, a, b);
            return match t {
                Some(t) => Some(if op == OP_CMP + 2 { t } else { !t }),
                None => None,
            };
        }
        None
    }

    fn header_word(&mut self, st: &St, x: u32) -> u32 {
        let m2 = self.ar.imm(2u64.wrapping_neg());
        let addr = self.ar.add(x, m2, false);
        self.ar.intern(Node::Load(addr, st.epoch))
    }

    fn tagged_tuple_truth(&mut self, st: &St, x: u32, b: u32) -> Option<bool> {
        let packed = match self.ar.get(b) {
            Node::Int(p) => p as u64,
            _ => return None,
        };
        let (arity, tag) = (packed >> 32, packed & 0xFFFF_FFFF);
        if self.bits_ne(st, x, 3, 2) {
            self.rules[R_TAGGED_TUPLE] += 1;
            return Some(false);
        }
        // Boxed: from the tag bits, or because `x` is known to be a tuple (value fact).
        let tuple_known = self.hyp_of(st, OP_TYPE_TEST + 12, x, NONE) == Some(true);
        if !self.bits_eq(st, x, 3, 2) && !tuple_known {
            return None;
        }
        let hdr = self.header_word(st, x);
        let want = self
            .ar
            .imm(crate::abi::make_header(crate::abi::HDR_TUPLE, arity));
        if self.has_fact(st, Cond::Ne, hdr, want, false) || arity == 0 {
            self.rules[R_TAGGED_TUPLE] += 1;
            return Some(false);
        }
        if !self.has_fact(st, Cond::Eq, hdr, want, false) {
            return None;
        }
        let six = self.ar.imm(6);
        let addr = self.ar.add(x, six, false);
        let e1 = self.ar.intern(Node::Load(addr, st.epoch));
        let atom = self.ar.imm(crate::abi::encode_atom(tag as u32));
        if self.has_fact(st, Cond::Eq, e1, atom, false) {
            self.rules[R_TAGGED_TUPLE] += 1;
            return Some(true);
        }
        if self.has_fact(st, Cond::Ne, e1, atom, false) {
            self.rules[R_TAGGED_TUPLE] += 1;
            return Some(false);
        }
        None
    }

    /// BifCmp (`exact == 0`) result word on this path for operands `a`, `b`: the latest
    /// recorded call with these operands whose result word is still visible on the path
    /// (several calls with equal operands can exist on different paths).
    fn cmp_result(&mut self, st: &St, a: u32, b: u32) -> u32 {
        let mut i = self.cmp_calls.len();
        while i > 0 {
            i -= 1;
            let (c, x, y) = self.cmp_calls[i];
            if c & (1u32 << 31) == 0 && x == a && y == b {
                let r = self.ar.intern(Node::CallRet(c, 0));
                if mentions(st, r) {
                    return r;
                }
            }
        }
        NONE
    }

    fn term_lt_truth(&mut self, st: &St, a: u32, b: u32) -> Option<bool> {
        if self.is_small(st, a) && self.is_small(st, b) {
            if self.has_fact(st, Cond::Lt, a, b, false) {
                self.rules[R_TERM_ORDER] += 1;
                return Some(true);
            }
            if self.has_fact(st, Cond::Ge, a, b, false) {
                self.rules[R_TERM_ORDER] += 1;
                return Some(false);
            }
        }
        let r = self.cmp_result(st, a, b);
        if r != NONE {
            let z = self.ar.imm(0);
            if self.has_fact(st, Cond::Lt, r, z, false) {
                self.rules[R_BIF_CMP] += 1;
                return Some(true);
            }
            if self.has_fact(st, Cond::Ge, r, z, false) {
                self.rules[R_BIF_CMP] += 1;
                return Some(false);
            }
        }
        None
    }

    fn arith_eq_truth(&mut self, st: &St, a: u32, b: u32) -> Option<bool> {
        if a == b || self.has_fact(st, Cond::Eq, a, b, false) {
            self.rules[R_EXACT_EQ] += 1;
            return Some(true);
        }
        if self.has_fact(st, Cond::Ne, a, b, false) {
            // Two distinct immediates are never `==` (floats and bignums are boxed).
            if self.bits_eq(st, a, 3, 3) && self.bits_eq(st, b, 3, 3) {
                self.rules[R_EXACT_EQ] += 1;
                return Some(false);
            }
            let both = self.ar.alu(AluOp::And, a, b);
            let three = self.ar.imm(3);
            let m = self.ar.alu(AluOp::And, both, three);
            if self.has_fact(st, Cond::Eq, m, three, false) {
                self.rules[R_EXACT_EQ] += 1;
                return Some(false);
            }
        }
        let r = self.cmp_result(st, a, b);
        if r != NONE {
            let z = self.ar.imm(0);
            if self.has_fact(st, Cond::Eq, r, z, false) {
                self.rules[R_BIF_CMP] += 1;
                return Some(true);
            }
            if self.has_fact(st, Cond::Ne, r, z, false) {
                self.rules[R_BIF_CMP] += 1;
                return Some(false);
            }
        }
        None
    }

    /// Materialized predicates whose truth the facts leave open: the flag word the machine
    /// computes for them (rule table, `SetCC` forms).
    fn pred_setcc(&mut self, st: &St, op: u16, a: u32, b: u32) -> u32 {
        if op == OP_TEST_ARITY {
            if let Node::Int(n) = self.ar.get(b) {
                let hdr = self.header_word(st, a);
                let ar_ = self.ar.shift(ShiftOp::Shr, hdr, 6);
                let nn = self.ar.imm(n as u64);
                self.rules[R_TUPLE_ARITY] += 1;
                return self.ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(Cond::Eq), ar_, nn));
            }
            return NONE;
        }
        if op == OP_IS_TAGGED_TUPLE {
            if let Node::Int(p) = self.ar.get(b) {
                let p = p as u64;
                let hdr = self.header_word(st, a);
                let want = self
                    .ar
                    .imm(crate::abi::make_header(crate::abi::HDR_TUPLE, p >> 32));
                if self.bits_eq(st, a, 3, 2) && self.has_fact(st, Cond::Eq, hdr, want, false) {
                    let six = self.ar.imm(6);
                    let addr = self.ar.add(a, six, false);
                    let e1 = self.ar.intern(Node::Load(addr, st.epoch));
                    let atom = self
                        .ar
                        .imm(crate::abi::encode_atom((p & 0xFFFF_FFFF) as u32));
                    self.rules[R_TAGGED_TUPLE] += 1;
                    return self.ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(Cond::Eq), e1, atom));
                }
            }
            return NONE;
        }
        if op == OP_CMP + 4 || op == OP_CMP + 5 {
            let lt = if self.is_small(st, a) && self.is_small(st, b) {
                self.rules[R_TERM_ORDER] += 1;
                self.ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(Cond::Lt), a, b))
            } else {
                let r = self.cmp_result(st, a, b);
                if r == NONE {
                    return NONE;
                }
                let z = self.ar.imm(0);
                self.rules[R_BIF_CMP] += 1;
                self.ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(Cond::Lt), r, z))
            };
            if op == OP_CMP + 4 {
                return lt;
            }
            let one = self.ar.imm(1);
            return self.ar.alu(AluOp::Xor, lt, one);
        }
        NONE
    }

    fn type_truth(&mut self, st: &St, code: u16, x: u32) -> Option<bool> {
        let (mask, imm, subs) = type_rule(code)?;
        if code == 10 {
            // List: `[]` or a primary-list pointer.
            let nil = self.bits_eq(st, x, u64::MAX, TERM_NIL);
            let cons = self.bits_eq(st, x, 3, 1);
            if nil || cons {
                self.rules[R_TAG_BITS] += 1;
                return Some(true);
            }
            if self.bits_ne(st, x, u64::MAX, TERM_NIL) && self.bits_ne(st, x, 3, 1) {
                self.rules[R_TAG_BITS] += 1;
                return Some(false);
            }
            return None;
        }
        let imm_true = mask != 0 && self.bits_eq(st, x, mask, imm);
        if imm_true {
            self.rules[R_TAG_BITS] += 1;
            return Some(true);
        }
        let imm_false = mask == 0 || self.bits_ne(st, x, mask, imm);
        if subs.is_empty() {
            if imm_false {
                self.rules[R_TAG_BITS] += 1;
                return Some(false);
            }
            return None;
        }
        let boxed = self.bits_eq(st, x, 3, 2);
        let unboxed = self.bits_ne(st, x, 3, 2);
        let (known, ex) = self.subtag_facts(st, x);
        if boxed {
            if let Some(k) = known {
                self.rules[R_HDR_SUBTAG] += 1;
                if contains_u64(subs, k) {
                    return Some(true);
                }
                if imm_false {
                    return Some(false);
                }
                return None;
            }
        }
        let sub_false = unboxed
            || all_in(subs, &ex)
            || match known {
                Some(k) => !contains_u64(subs, k),
                None => false,
            };
        if imm_false && sub_false {
            self.rules[R_HDR_SUBTAG] += 1;
            return Some(false);
        }
        None
    }

    /// `a =:= b`: equal words are exactly equal; different primary tags or two distinct
    /// immediates are not; otherwise the `BifCmp` contract decides.
    fn exact_eq_truth(&mut self, st: &St, a: u32, b: u32) -> Option<bool> {
        if a == b || self.has_fact(st, Cond::Eq, a, b, false) {
            self.rules[R_EXACT_EQ] += 1;
            return Some(true);
        }
        if self.has_fact(st, Cond::Ne, a, b, false) {
            // (a ^ b) & 3 != 0, or a & 3 == 3 (then b is immediate too: equal tags).
            let x = self.ar.alu(AluOp::Xor, a, b);
            let three = self.ar.imm(3);
            let xm = self.ar.alu(AluOp::And, x, three);
            let z = self.ar.imm(0);
            let imm_a = self.bits_eq(st, a, 3, 3);
            let imm_b = self.bits_eq(st, b, 3, 3);
            if self.has_fact(st, Cond::Ne, xm, z, false) || imm_a || imm_b {
                self.rules[R_EXACT_EQ] += 1;
                return Some(false);
            }
        }
        // BifCmp(exact) result: 0 iff equal.
        let mut i = 0;
        while i < st.facts.len() {
            let ft = st.facts[i];
            if !ft.add && self.ar.imm_of(ft.b) == Some(0) {
                if let Node::CallRet(c, 0) = self.ar.get(ft.a) {
                    if self.cmp_call_is(c, a, b) {
                        self.rules[R_BIF_CMP] += 1;
                        if ft.cond == Cond::Eq {
                            return Some(true);
                        }
                        if ft.cond == Cond::Ne {
                            return Some(false);
                        }
                    }
                }
            }
            i += 1;
        }
        None
    }

    fn cmp_call_is(&self, c: u32, a: u32, b: u32) -> bool {
        let mut i = 0;
        while i < self.cmp_calls.len() {
            let (cc, x, y) = self.cmp_calls[i];
            if cc == (c | (1u32 << 31)) && x == a && y == b {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Rule table: the machine word representing value-level node `n` of lane type `ty`
    /// on this path (`NONE` when the facts do not establish it).
    fn word_of(&mut self, st: &St, n: u32, ty: ValType) -> u32 {
        match self.ar.get(n) {
            Node::Int(v) => {
                self.rules[R_CONST] += 1;
                // Only fixnums have a small-integer encoding.
                let fits = v >= -(1i64 << 59) && v < (1i64 << 59);
                match ty {
                    ValType::Term if fits => self.ar.imm(((v as u64) << 4) | 0xF),
                    _ => NONE,
                }
            }
            Node::I64C(v) => match ty {
                ValType::I64 => self.ar.imm(v as u64),
                _ => NONE,
            },
            Node::BoolC(b) => match ty {
                ValType::Bool => self.ar.imm(b as u64),
                _ => NONE,
            },
            Node::F64C(b) => match ty {
                ValType::F64 => self.ar.imm(b),
                _ => NONE,
            },
            Node::AtomC(a) => {
                self.rules[R_CONST] += 1;
                match ty {
                    ValType::Term => self.ar.imm(((a as u64) << 6) | TAG_ATOM),
                    _ => NONE,
                }
            }
            Node::NilC => self.ar.imm(TERM_NIL),
            Node::LitC(l) => self.ar.intern(Node::Literal(l)),
            Node::Op(op, a, b) => self.word_of_op(st, op, a, b),
            _ => NONE,
        }
    }

    fn word_of_op(&mut self, st: &St, op: u16, a: u32, b: u32) -> u32 {
        match op {
            // Checked forms only retire on their no-overflow edge (`Fails` false), where the
            // exact sum equals the wrapped machine sum; wrapping forms are the machine sum.
            OP_ADD_I64 | OP_ADD_I64_WRAP => self.ar.add(a, b, false),
            OP_SUB_I64 | OP_SUB_I64_WRAP => self.ar.add(a, b, true),
            OP_ADD_TERM | OP_SUB_TERM => {
                if !(self.is_small(st, a) && self.is_small(st, b)) {
                    return NONE;
                }
                let f15 = self.ar.imm(15);
                if op == OP_SUB_TERM {
                    // a - (b - 15): the final `sub` compares a with b - 15.
                    let b15 = self.ar.add(b, f15, true);
                    if !self.has_fact(st, Cond::NoOvf, a, b15, false) {
                        return NONE;
                    }
                    self.rules[R_TERM_SUB] += 1;
                    self.ar.add(a, b15, true)
                } else {
                    // (b - 15) + a or a + (imm << 4): both normalize to a + b - 15.
                    let sum = self.ar.add(a, b, false);
                    let e = self.ar.add(sum, f15, true);
                    if !self.add_no_overflow(st, e) {
                        return NONE;
                    }
                    self.rules[R_TERM_ADD] += 1;
                    e
                }
            }
            OP_EQ_I64 | OP_LT_I64 => {
                let c = if op == OP_EQ_I64 { Cond::Eq } else { Cond::Lt };
                self.rules[R_I64_CMP] += 1;
                self.ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(c), a, b))
            }
            OP_MAKE_TUPLE => {
                let n = match self.ar.get(b) {
                    Node::Int(n) => n as u64,
                    _ => return NONE,
                };
                let mut elems: Vec<u32> = Vec::new();
                if !crate::ssa_sym::ssa::list_items(&self.ar, a, &mut elems)
                    || elems.len() as u64 != n
                {
                    return NONE;
                }
                let hdr = crate::abi::make_header(crate::abi::HDR_TUPLE, n);
                self.find_object(st, hdr, &elems, crate::abi::TAG_PRIMARY_BOXED)
            }
            OP_UNBOX_I64 => {
                if !self.is_small(st, a) {
                    return NONE;
                }
                self.rules[R_UNBOX] += 1;
                self.ar.shift(ShiftOp::Sar, a, 4)
            }
            OP_BOX_I64 => {
                let shl = self.ar.shift(ShiftOp::Shl, a, 4);
                let back = self.ar.shift(ShiftOp::Sar, shl, 4);
                if self.has_fact(st, Cond::Eq, back, a, false) || imm_fits_small(self.ar.imm_of(a))
                {
                    self.rules[R_BOX_SMALL] += 1;
                    let f = self.ar.imm(15);
                    return self.ar.alu(AluOp::Or, shl, f);
                }
                if self.has_fact(st, Cond::Ne, back, a, false) {
                    let z = self.ar.imm(0);
                    let neg = self.has_fact(st, Cond::Lt, a, z, false);
                    let pos = self.has_fact(st, Cond::Ge, a, z, false);
                    if neg || pos {
                        let (hdr, mag) = if neg {
                            (
                                crate::abi::make_header(crate::abi::HDR_BIGNUM_NEG, 1),
                                self.ar.add(z, a, true),
                            )
                        } else {
                            (crate::abi::make_header(crate::abi::HDR_BIGNUM_POS, 1), a)
                        };
                        let fields = [mag];
                        let w = self.find_object(st, hdr, &fields, crate::abi::TAG_PRIMARY_BOXED);
                        if w != NONE {
                            self.rules[R_BOX_BIG] += 1;
                        }
                        return w;
                    }
                }
                NONE
            }
            OP_MAKE_CONS => {
                let fields = [a, b];
                self.find_object(st, u64::MAX, &fields, crate::abi::TAG_PRIMARY_LIST)
            }
            _ if is_predicate(op) => match self.truth_of(st, op, a, b) {
                Some(t) => self.ar.imm(t as u64),
                None => self.pred_setcc(st, op, a, b),
            },
            OP_TUPLE_GET => {
                let idx = match self.ar.get(b) {
                    Node::Int(i) => i as u64,
                    _ => return NONE,
                };
                let disp = self.ar.imm((8 * (idx + 1)).wrapping_sub(2));
                let addr = self.ar.add(a, disp, false);
                self.rules[R_TUPLE_GET] += 1;
                self.ar.intern(Node::Load(addr, st.epoch))
            }
            OP_CONS_HEAD | OP_CONS_TAIL => {
                let d = if op == OP_CONS_HEAD {
                    1u64.wrapping_neg()
                } else {
                    7
                };
                let dd = self.ar.imm(d);
                let addr = self.ar.add(a, dd, false);
                self.rules[R_CONS_GET] += 1;
                self.ar.intern(Node::Load(addr, st.epoch))
            }
            _ => NONE,
        }
    }

    /// Rule table, failure side: the path facts show the partial operation did not fail.
    fn fails_false(&mut self, st: &St, p: u32) -> bool {
        match self.ar.get(p) {
            Node::Fails(OP_UNBOX_I64, a, _) => self.is_small(st, a),
            Node::Fails(OP_ADD_I64, a, b) => self.has_fact(st, Cond::NoOvf, a, b, true),
            Node::Fails(OP_SUB_I64, a, b) => self.has_fact(st, Cond::NoOvf, a, b, false),
            _ => false,
        }
    }

    /// Some fact says the addition producing `e` did not overflow.
    fn add_no_overflow(&mut self, st: &St, e: u32) -> bool {
        let mut i = 0;
        while i < st.facts.len() {
            let ft = st.facts[i];
            if ft.cond == Cond::NoOvf {
                let r = if ft.add {
                    self.ar.add(ft.a, ft.b, false)
                } else {
                    self.ar.add(ft.a, ft.b, true)
                };
                if r == e {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// `m` represents SSA value `v` on this path.
    fn equiv(&mut self, st: &St, m: u32, v: ValId) -> bool {
        let s = self.sem(st, v);
        if m == s {
            return true;
        }
        // Bool → Term materialization of a Bool value: (b << 6) | 0x0B.
        let ins = self.def_of(v);
        if let Some((b, k)) = ins {
            let ins = &self.f.blocks[b as usize].instrs[k as usize];
            let e = self.expand(st, ins);
            if e != NONE && e == m {
                return true;
            }
        }
        false
    }

    /// `v` is the result of `bs_get_integer` with a constant size of at most 56 bits, so
    /// whatever the signedness its value lies in the small-integer range (the same fact the
    /// selector's `plan_small` derives from the SSA, recomputed here from the definition).
    fn bs_small_int(&self, v: u32) -> bool {
        let (b, k) = match self.def_of(ValId(v)) {
            Some(d) => d,
            None => return false,
        };
        let ins = &self.f.blocks[b as usize].instrs[k as usize];
        let (unit, args, ndst) = match ins {
            SsaInstr::Prim {
                op:
                    PrimOp::BsGet {
                        kind: BsKind::Integer,
                        unit,
                        ..
                    },
                args,
                dsts,
                ..
            } => (*unit as u64, args, dsts.len()),
            _ => return false,
        };
        if ndst != 1 || args.len() != 2 || unit == 0 || unit > 256 {
            return false;
        }
        let t = match self.ar.imm_of(self.konst[args[1].0 as usize]) {
            Some(t) => t,
            None => return false,
        };
        if t & 0xF != 0xF {
            return false;
        }
        let n = (t as i64) >> 4;
        if n < 0 || n > 56 {
            return false;
        }
        (n as u64) * unit <= 56
    }

    fn def_of(&self, v: ValId) -> Option<(u32, u32)> {
        let d = self.def_site[v.0 as usize];
        if d.0 == NONE {
            None
        } else {
            Some(d)
        }
    }

    /// Could a register word of this shape be the expansion of `ins`? (cheap pre-filter)
    fn shape_may_match(&self, m: u32, ins: &SsaInstr) -> bool {
        let n = self.ar.get(m);
        match ins {
            SsaInstr::TupleGet { .. } | SsaInstr::ConsHead { .. } | SsaInstr::ConsTail { .. } => {
                matches!(n, Node::Load(..))
            }
            SsaInstr::UnboxI64 { .. } => matches!(n, Node::Shift(..)),
            SsaInstr::BoxI64 { .. } => matches!(n, Node::Or(..) | Node::Add(..)),
            SsaInstr::Add { .. }
            | SsaInstr::Sub { .. }
            | SsaInstr::MakeTuple { .. }
            | SsaInstr::MakeCons { .. } => {
                matches!(n, Node::Add(..) | Node::Sub(..))
            }
            SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. } | SsaInstr::Prim { .. } => {
                matches!(n, Node::SetCC(..) | Node::Imm(..))
            }
            _ => false,
        }
    }

    fn try_fold_with(&mut self, st: &mut St, r: usize, b: u32, k: u32) -> bool {
        let ins = &self.f.blocks[b as usize].instrs[k as usize];
        if let (Some(dst), None) = (pure_dst(ins), const_dst(ins)) {
            let m = st.regs[r];
            if !self.shape_may_match(m, ins) {
                return false;
            }
            let e = self.expand(st, ins);
            if e != NONE && e == m {
                st.regs[r] = self.ar.val(dst.0);
                return true;
            }
        }
        false
    }

    /// Replace a freshly computed register value by `Val(dst)` when it is the expansion of
    /// one of the next pending pure instructions, or of a pure definition they use that was
    /// sunk out of an earlier block.
    fn fold(&mut self, st: &mut St, r: usize) {
        if st.b == NONE {
            return;
        }
        let b = st.b;
        let n = self.f.blocks[b as usize].instrs.len() as u32;
        let mut k = st.ek;
        let end = if k + 48 < n { k + 48 } else { n };
        let mut done = false;
        while k < end && !done {
            done = self.try_fold_with(st, r, b, k);
            if !done {
                let mut uses: Vec<ValId> = Vec::new();
                crate::lower_rt::instr_uses(
                    &self.f.blocks[b as usize].instrs[k as usize],
                    &mut uses,
                );
                let mut i = 0;
                while i < uses.len() && !done {
                    let (db, dk) = self.def_site[uses[i].0 as usize];
                    if db != NONE && !(db == b && dk >= st.ek) {
                        done = self.try_fold_with(st, r, db, dk);
                    }
                    i += 1;
                }
            }
            k += 1;
        }
    }

    fn fold_all(&mut self, st: &mut St) {
        let mut r = 0;
        while r < 64 {
            let n = self.ar.get(st.regs[r]);
            let derived = match n {
                Node::Add(..)
                | Node::Sub(..)
                | Node::Load(..)
                | Node::SetCC(..)
                | Node::Or(..)
                | Node::Shift(..) => true,
                _ => false,
            };
            if derived {
                self.fold(st, r);
            }
            r += 1;
        }
    }

    /// Retire every instruction before `j` (`j` = `instrs.len()` reaches the terminator).
    fn retire_to(&mut self, st: &mut St, j: u32) -> Result<(), CompileError> {
        let blk = &self.f.blocks[st.b as usize];
        while st.k < j {
            let ins = &blk.instrs[st.k as usize];
            match ins {
                SsaInstr::ConstSmall { .. }
                | SsaInstr::ConstAtom { .. }
                | SsaInstr::ConstNil { .. }
                | SsaInstr::ConstFloatBits { .. }
                | SsaInstr::ConstLiteral { .. }
                | SsaInstr::Line { .. }
                | SsaInstr::CmpEq { .. }
                | SsaInstr::CmpLt { .. }
                | SsaInstr::TupleGet { .. }
                | SsaInstr::ConsHead { .. }
                | SsaInstr::ConsTail { .. } => {}
                SsaInstr::Prim { .. } if pure_dst(ins).is_some() => {}
                // Non-failing pure instructions (allocation is not observable) may be skipped:
                // their values are checked where they are used.
                SsaInstr::BoxI64 { .. }
                | SsaInstr::MakeTuple { .. }
                | SsaInstr::MakeCons { .. } => {}
                SsaInstr::UnboxI64 { .. } => {
                    if self.expand(st, ins) == NONE {
                        return Err(self.err(st, "unbox retired without its small-integer check"));
                    }
                }
                SsaInstr::HeapCheck { words } => st.hc_owed = (st.b, st.k, *words),
                SsaInstr::RedsCheck { .. } => {
                    st.reds_owed = true;
                    st.owed_at = (st.b, st.k);
                }
                SsaInstr::Add { overflow, .. } | SsaInstr::Sub { overflow, .. } => {
                    if overflow.is_some() {
                        let e = self.expand(st, ins);
                        if e == NONE {
                            return Err(self.err(
                                st,
                                "fallible arithmetic retired without its no-overflow check",
                            ));
                        }
                    } else if self.vtype(pure_dst(ins).unwrap_or(ValId(0))) == ValType::Term {
                        // A Term add/sub may raise `badarith`: it retires only once its fast path
                        // established small operands without overflow (its slow path retires it
                        // through the helper's result instead).
                        let e = self.expand(st, ins);
                        if e == NONE {
                            return Err(self.err(
                                st,
                                "raising arithmetic retired without its fast-path checks",
                            ));
                        }
                    }
                }
                _ => return Err(self.err(st, "instruction with an effect skipped")),
            }
            st.k += 1;
        }
        Ok(())
    }

    /// Is there an unretired `RedsCheck` charging `imm` before the next effect?
    fn pending_reds(&self, st: &St, imm: u32) -> bool {
        let blk = &self.f.blocks[st.b as usize];
        let mut k = st.k as usize;
        while k < blk.instrs.len() {
            let ins = &blk.instrs[k];
            if let SsaInstr::RedsCheck { cost } = ins {
                let c = if *cost > 4095 { 4095 } else { *cost };
                if c == imm {
                    return true;
                }
            } else if pure_dst(ins).is_none() && !is_marker(ins) {
                return false;
            }
            k += 1;
        }
        false
    }

    /// Index of the next instruction from `st.k` that has a machine effect (call, runtime).
    fn next_effect(&self, st: &St) -> u32 {
        let blk = &self.f.blocks[st.b as usize];
        let mut k = st.k as usize;
        while k < blk.instrs.len() {
            match &blk.instrs[k] {
                SsaInstr::CallDirect { .. } => return k as u32,
                _ => {}
            }
            k += 1;
        }
        blk.instrs.len() as u32
    }

    // ---------------------------------------------------------------------------------
    // Driver.
    // ---------------------------------------------------------------------------------

    fn run(&mut self) -> Result<bool, CompileError> {
        self.pending.resize(self.mf.ops.len() + 1, Vec::new());
        self.stamp.resize(self.mf.ops.len() + 1, 0);
        let st0 = self.entry_state();
        let mut ok = self.explore_from(st0)?;
        while ok && !self.tasks.is_empty() {
            let n = self.tasks.len();
            let b = self.tasks[n - 1];
            self.tasks.resize(n - 1, 0);
            self.explored[b as usize] = true;
            let st = self.block_state(b);
            ok = self.explore_from(st)?;
        }
        Ok(ok && !self.ar.overflow && !self.abort)
    }

    fn blank_state(&mut self) -> St {
        // Unknown entry words: one set per function suffices (tasks are never compared).
        if self.entry_fresh[0] == NONE {
            let mut r = 0;
            while r < 64 {
                self.entry_fresh[r] = self.ar.fresh();
                r += 1;
            }
        }
        let mut regs = self.entry_fresh;
        let ctx = self.ar.intern(Node::Ctx);
        regs[self.ri.ctx as usize] = ctx;
        let mut i = 0;
        while i < self.csrs.len() {
            regs[self.csrs[i] as usize] = self.ar.intern(Node::Csr(i as u8));
            i += 1;
        }
        let e = self.ar.fresh();
        St {
            pc: 0,
            regs,
            flags: Flags::None,
            delta: 0,
            slots: Vec::new(),
            ctxw: Vec::new(),
            epoch: e,
            facts: Vec::new(),
            b: 0,
            k: 0,
            ek: 0,
            succ: NONE,
            pend: Pend::None,
            alias: Vec::new(),
            start: NONE,
            must_yield: false,
            reds_owed: false,
            owed_at: (NONE, NONE),
            hyps: Vec::new(),
            hwrites: Vec::new(),
            hc_owed: (NONE, NONE, 0),
            reserve: (NONE, 0),
        }
    }

    fn entry_state(&mut self) -> St {
        let mut st = self.blank_state();
        let params = &self.f.blocks[0].params;
        let mut i = 0;
        while i < params.len() {
            let v = self.ar.val(params[i].0);
            if i < self.ri.args.len() {
                st.regs[self.ri.args[i] as usize] = v;
            } else if i - self.ri.args.len() < CTX_X_REG_COUNT {
                let off = CTX_OFF_X_REGS + 8 * ((i - self.ri.args.len()) as i32);
                set_kv(&mut st.ctxw, off, v);
            }
            i += 1;
        }
        st
    }

    /// The canonical CSR save slot (offset from the entry `sp`) of CSR index `i`.
    fn csr_slot(&self, i: usize) -> i32 {
        let mask = self.mf.saved_csr_mask;
        let n = mask.count_ones() as i32;
        let mut k = 0i32;
        let mut j = 0;
        while j < i {
            if mask & (1u8 << j) != 0 {
                k += 1;
            }
            j += 1;
        }
        let tail = match self.target {
            Target::LinuxX86_64 => n,
            _ => n + 1,
        };
        // [sp + frame - 8 * (tail - k)] relative to the entry sp = -frame + that.
        let frame = self.mf.frame_size as i32;
        -frame + frame - 8 * (tail - k)
    }

    fn block_state(&mut self, b: u32) -> St {
        let mut st = self.blank_state();
        st.delta = self.mf.frame_size as i32;
        st.pc = self.label_at[b as usize] as usize + 1;
        st.b = b;
        st.start = b;
        // A block whose only SSA predecessor edge is one arm of a branch is entered only
        // when that branch condition had that value (a fact about immutable SSA values).
        let (pb, arm) = self.entry_edge[b as usize];
        if pb != NONE {
            if let SsaTerm::Branch { cond, .. } = &self.f.blocks[pb as usize].term {
                let cond = *cond;
                let node = self.pred_node(&st, cond);
                if node != NONE {
                    st.hyps.push((node, arm));
                }
            }
        }
        // Saved CSRs are in their save slots; unsaved ones keep their entry value.
        let mut i = 0;
        while i < self.csrs.len() {
            if self.mf.saved_csr_mask & (1u8 << i) != 0 {
                let c = self.ar.intern(Node::Csr(i as u8));
                let off = self.csr_slot(i);
                set_kv(&mut st.slots, off, c);
                st.regs[self.csrs[i] as usize] = self.ar.fresh();
            }
            i += 1;
        }
        // Spike (P1): copies every incoming edge agrees on (before the homes: a register that
        // is some live value's home holds that value's name).
        if let Some(cs) = self.copies[b as usize].clone() {
            let mut i = 0;
            while i < cs.len() {
                let (r, v) = cs[i];
                st.regs[r as usize] = self.ar.val(v);
                i += 1;
            }
        }
        let blk = &self.f.blocks[b as usize];
        let mut i = 0;
        while i < blk.params.len() {
            let v = blk.params[i];
            self.place(&mut st, v);
            i += 1;
        }
        let live: Vec<ValId> = self.lv.live_in(b as usize).to_vec();
        let mut i = 0;
        while i < live.len() {
            let v = live[i];
            self.place(&mut st, v);
            i += 1;
        }
        st
    }

    /// Spike (P1): register copies of the values live into `l` in an arriving state `st`
    /// (a register other than the value's own location holding the same node).
    fn edge_copies(&mut self, st: &St, l: u32) -> Vec<(u8, u32)> {
        let mut vs: Vec<ValId> = self.lv.live_in(l as usize).to_vec();
        let params = self.f.blocks[l as usize].params.clone();
        let mut i = 0;
        while i < params.len() {
            vs.push(params[i]);
            i += 1;
        }
        let mut out: Vec<(u8, u32)> = Vec::new();
        let mut i = 0;
        while i < vs.len() {
            let v = vs[i];
            if self.konst[v.0 as usize] == NONE {
                // Spike (P1): a spilled value's register copies too (home = its slot).
                let home: usize = match self.locs[v.0 as usize] {
                    Some(PhysLoc::Reg(h)) => h as usize,
                    _ => 64,
                };
                let mut m = self.read_loc(st, v);
                if m == NONE {
                    // No location (coalesced away): the arriving SSA binding, if any.
                    let sv = self.sem(st, v);
                    if sv != self.ar.val(v.0) {
                        m = sv;
                    }
                }
                {
                    if m != NONE {
                        let mut r = 0;
                        while r < 64 {
                            if r != home && r != self.ri.ctx as usize && !self.is_csr(r) && st.regs[r] == m {
                                out.push((r as u8, v.0));
                            }
                            r += 1;
                        }
                    }
                }
            }
            i += 1;
        }
        out
    }

    fn is_csr(&self, r: usize) -> bool {
        let mut i = 0;
        while i < self.csrs.len() {
            if self.csrs[i] as usize == r {
                return true;
            }
            i += 1;
        }
        false
    }

    /// A constant live into block `c` is kept in its location when no other value live
    /// into `c` shares that location (loop-invariant constants hoisted into registers).
    fn kept_const(&self, c: u32, v: ValId) -> bool {
        if self.konst[v.0 as usize] == NONE {
            return false;
        }
        let mut d = 0;
        while d < self.deny.len() {
            if self.deny[d] == (c, v.0) {
                return false;
            }
            d += 1;
        }
        let loc = match self.locs[v.0 as usize] {
            Some(l) => l,
            None => return false,
        };
        let blk = &self.f.blocks[c as usize];
        let live = self.lv.live_in(c as usize);
        let mut i = 0;
        while i < live.len() + blk.params.len() {
            let w = if i < live.len() {
                live[i]
            } else {
                blk.params[i - live.len()]
            };
            if w.0 != v.0 && self.locs[w.0 as usize] == Some(loc) {
                return false;
            }
            i += 1;
        }
        true
    }

    fn denied(&self, c: u32, v: ValId) -> bool {
        let mut d = 0;
        while d < self.deny.len() {
            if self.deny[d] == (c, v.0) {
                return true;
            }
            d += 1;
        }
        false
    }

    /// Defined by a pure instruction that cannot fail (its value may be rematerialized).
    fn sinkable(&self, v: ValId) -> bool {
        match self.def_of(v) {
            Some((b, k)) => matches!(
                self.f.blocks[b as usize].instrs[k as usize],
                SsaInstr::BoxI64 { .. } | SsaInstr::MakeTuple { .. } | SsaInstr::MakeCons { .. }
            ),
            None => false,
        }
    }

    fn place(&mut self, st: &mut St, v: ValId) {
        if self.konst[v.0 as usize] == NONE && self.denied(st.b, v) {
            return;
        }
        let c = self.konst[v.0 as usize];
        if c != NONE && !self.kept_const(st.b, v) {
            return;
        }
        let s = if c != NONE { c } else { self.ar.val(v.0) };
        match self.locs[v.0 as usize] {
            Some(PhysLoc::Reg(r)) => st.regs[r as usize] = s,
            Some(PhysLoc::SpillSlot(o)) => {
                let key = o - st.delta;
                set_kv(&mut st.slots, key, s);
            }
            None => {}
        }
    }

    fn read_loc(&mut self, st: &St, v: ValId) -> u32 {
        match self.locs[v.0 as usize] {
            Some(PhysLoc::Reg(r)) => st.regs[r as usize],
            Some(PhysLoc::SpillSlot(o)) => get_kv(&st.slots, o - st.delta),
            None => NONE,
        }
    }

    /// Explore the region of one task. Internal labels are join points: every state reaching
    /// one waits in `pending` until all its region predecessors are done (reverse post-order
    /// of the region's acyclic control flow), then the waiting states are merged.
    fn explore_from(&mut self, st0: St) -> Result<bool, CompileError> {
        let order = match self.region_order(st0.pc, st0.start) {
            Some(o) => o,
            None => return Ok(false),
        };
        let mut st = st0;
        let first = st.pc;
        if !self.walk(&mut st, first)? {
            return Ok(false);
        }
        let mut i = 0;
        while i < order.len() {
            let pc = order[i] as usize;
            if !self.pending[pc].is_empty() {
                let mut waiting: Vec<St> = Vec::new();
                core::mem::swap(&mut waiting, &mut self.pending[pc]);
                let merged = self.merge_states(waiting);
                let mut j = 0;
                while j < merged.len() {
                    let mut m = merged[j].clone();
                    self.paths += 1;
                    if self.paths > MAX_PATHS_PER_FN {
                        return Ok(false);
                    }
                    if !self.walk(&mut m, pc)? {
                        return Ok(false);
                    }
                    j += 1;
                }
            }
            i += 1;
        }
        Ok(true)
    }

    fn is_block_label_op(&self, pc: usize, start: u32) -> bool {
        match self.mf.ops[pc] {
            MachOp::Label(l) => (l as usize) < self.f.blocks.len() && l != start,
            _ => false,
        }
    }

    /// Reverse post-order of the internal labels reachable from `pc` without crossing a block
    /// entry; `None` if the region has a cycle (a loop inside one SSA block).
    fn region_order(&mut self, pc: usize, start: u32) -> Option<Vec<u32>> {
        self.stamp_tag += 1;
        let tag = self.stamp_tag;
        let ops = &self.mf.ops;
        // stamp: tag*2 = on stack, tag*2+1 = done.
        let on = tag * 2;
        let done = tag * 2 + 1;
        let mut post: Vec<u32> = Vec::new();
        let mut stack: Vec<(u32, u8)> = Vec::new();
        stack.push((pc as u32, 0));
        self.stamp[pc] = on;
        while !stack.is_empty() {
            let n = stack.len();
            let (p, child) = stack[n - 1];
            let p = p as usize;
            // Successors of `p`: up to two.
            let mut succ = [usize::MAX; 2];
            if p < ops.len() && !(p != pc && self.is_block_label_op(p, start)) {
                match ops[p] {
                    MachOp::Jmp { label } => succ[0] = self.label_pc(label),
                    MachOp::Jcc { label, .. } => {
                        succ[0] = p + 1;
                        succ[1] = self.label_pc(label);
                    }
                    MachOp::Ret
                    | MachOp::TailJmpFunc { .. }
                    | MachOp::TailJmpInd { .. }
                    | MachOp::Trap => {}
                    _ => succ[0] = p + 1,
                }
            }
            if (child as usize) < 2 {
                stack[n - 1].1 = child + 1;
                let q = succ[child as usize];
                if q != usize::MAX && q < self.stamp.len() {
                    if self.stamp[q] == on {
                        return None;
                    }
                    if self.stamp[q] != done {
                        self.stamp[q] = on;
                        stack.push((q as u32, 0));
                    }
                }
            } else {
                self.stamp[p] = done;
                if p < ops.len() && matches!(ops[p], MachOp::Label(_)) && p != pc {
                    post.push(p as u32);
                }
                stack.resize(n - 1, (0, 0));
            }
        }
        let mut order: Vec<u32> = Vec::with_capacity(post.len());
        let mut i = post.len();
        while i > 0 {
            i -= 1;
            order.push(post[i]);
        }
        Some(order)
    }

    fn label_pc(&self, label: u32) -> usize {
        let l = label as usize;
        if l < self.label_at.len() && self.label_at[l] != NONE {
            self.label_at[l] as usize
        } else {
            usize::MAX
        }
    }

    /// Merge states waiting at one join: states agreeing on everything but register / slot
    /// contents, flags and facts are merged (differing words become unknown, facts are
    /// intersected); others stay separate.
    fn merge_states(&mut self, states: Vec<St>) -> Vec<St> {
        let mut out: Vec<St> = Vec::new();
        let mut i = 0;
        while i < states.len() {
            let s = &states[i];
            let mut j = 0;
            let mut merged = false;
            while j < out.len() && !merged {
                if compatible(&out[j], s) && (states.len() > 64 || self.joinable(&out[j], s)) {
                    let m = self.join(&out[j], s);
                    out[j] = m;
                    merged = true;
                }
                j += 1;
            }
            if !merged {
                out.push(s.clone());
            }
            i += 1;
        }
        out
    }

    /// Joining loses nothing known: registers that differ hold unknown words on one side.
    fn joinable(&self, a: &St, b: &St) -> bool {
        // Flags live across the join (a branch on a predicate computed on two paths).
        if a.flags != b.flags {
            return false;
        }
        let mut r = 0;
        while r < 64 {
            if a.regs[r] != b.regs[r] {
                let fa = matches!(self.ar.get(a.regs[r]), Node::Fresh(_));
                let fb = matches!(self.ar.get(b.regs[r]), Node::Fresh(_));
                if !fa && !fb {
                    return false;
                }
            }
            r += 1;
        }
        true
    }

    fn join(&mut self, a: &St, b: &St) -> St {
        let mut m = a.clone();
        let mut r = 0;
        while r < 64 {
            if a.regs[r] != b.regs[r] {
                m.regs[r] = self.ar.fresh();
            }
            r += 1;
        }
        let mut slots: Vec<(i32, u32)> = Vec::new();
        let mut i = 0;
        while i < a.slots.len() {
            let (k, v) = a.slots[i];
            if get_kv(&b.slots, k) == v {
                slots.push((k, v));
            }
            i += 1;
        }
        m.slots = slots;
        let mut ctxw: Vec<(i32, u32)> = Vec::new();
        let mut i = 0;
        while i < a.ctxw.len() {
            let (k, v) = a.ctxw[i];
            if get_kv(&b.ctxw, k) == v {
                ctxw.push((k, v));
            }
            i += 1;
        }
        m.ctxw = ctxw;
        if a.flags != b.flags {
            m.flags = Flags::None;
        }
        let mut facts: Vec<Fact> = Vec::new();
        let mut i = 0;
        while i < a.facts.len() {
            if contains_fact(&b.facts, a.facts[i]) {
                facts.push(a.facts[i]);
            }
            i += 1;
        }
        m.facts = facts;
        let mut hyps: Vec<(u32, bool)> = Vec::new();
        let mut i = 0;
        while i < a.hyps.len() {
            if contains_hyp(&b.hyps, a.hyps[i]) {
                hyps.push(a.hyps[i]);
            }
            i += 1;
        }
        m.hyps = hyps;
        m
    }

    /// Follow one path from `first` until it ends or reaches a join (an internal label other
    /// than `first`), where it is parked in `pending`. Undecided branches park their taken
    /// side at the target label (or enter the target block directly).
    fn walk(&mut self, st: &mut St, first: usize) -> Result<bool, CompileError> {
        let ops = &self.mf.ops;
        let mut going = true;
        while going {
            if self.budget == 0 || self.ar.overflow {
                return Ok(false);
            }
            self.budget -= 1;
            if st.pc >= ops.len() {
                return Err(self.err(st, "control falls off the end of the function"));
            }
            let op = ops[st.pc].clone();
            match op {
                MachOp::Label(l) => {
                    if (l as usize) < self.f.blocks.len() && st.start != l {
                        if st.must_yield {
                            return Err(self.err(st, "reduction budget exhausted without a yield"));
                        }
                        self.arrive(st, l)?;
                        if self.abort {
                            return Ok(false);
                        }
                        going = false;
                    } else if st.pc != first && !((l as usize) < self.f.blocks.len()) {
                        let pc = st.pc;
                        self.pending[pc].push(st.clone());
                        going = false;
                    } else {
                        st.pc += 1;
                    }
                }
                MachOp::Jmp { label } => {
                    st.pc = self.target_of(st, label)?;
                }
                MachOp::Jcc { cond, label } if st.flags == Flags::Reds => {
                    if cond != Cond::Le {
                        return Err(self.err(st, "reduction check with a wrong condition"));
                    }
                    let t = self.target_of(st, label)?;
                    let mut taken = st.clone();
                    taken.pc = t;
                    taken.must_yield = true;
                    taken.flags = Flags::None;
                    self.park(taken)?;
                    st.flags = Flags::None;
                    st.pc += 1;
                }
                MachOp::Jcc { cond, label } => {
                    if st.must_yield {
                        return Err(self.err(st, "reduction budget exhausted without a yield"));
                    }
                    let t = self.target_of(st, label)?;
                    match self.decide(st, cond) {
                        Some(true) => st.pc = t,
                        Some(false) => st.pc += 1,
                        None => {
                            let mut taken = st.clone();
                            taken.pc = t;
                            self.assume(&mut taken, cond, true);
                            self.after_fact(&mut taken)?;
                            self.park(taken)?;
                            self.assume(st, cond, false);
                            self.after_fact(st)?;
                            st.pc += 1;
                        }
                    }
                }
                MachOp::Ret => {
                    if st.must_yield {
                        return Err(self.err(st, "reduction budget exhausted without a yield"));
                    }
                    self.ret(st)?;
                    going = false;
                }
                MachOp::TailJmpFunc { func } => {
                    if st.must_yield {
                        return Err(self.err(st, "reduction budget exhausted without a yield"));
                    }
                    self.tail_call(st, func)?;
                    going = false;
                }
                MachOp::Trap => {
                    let blk = &self.f.blocks[st.b as usize];
                    let at_term = st.k as usize == blk.instrs.len()
                        || self.retire_to(st, blk.instrs.len() as u32).is_ok();
                    if !(at_term && matches!(blk.term, SsaTerm::Unreachable)) {
                        return Err(self.err(st, "reachable trap"));
                    }
                    going = false;
                }
                MachOp::TailJmpInd { .. } => {
                    return Err(
                        self.err(st, "indirect tail jump in a function without dynamic calls")
                    );
                }
                MachOp::CallFunc { func, safepoint } => {
                    if st.must_yield {
                        return Err(self.err(st, "reduction budget exhausted without a yield"));
                    }
                    self.call_direct(st, func, safepoint)?;
                    st.pc += 1;
                }
                MachOp::CallRt { sym, safepoint } => {
                    if st.must_yield && sym != RtSym::Yield {
                        return Err(self.err(st, "reduction budget exhausted without a yield"));
                    }
                    let exhausted = st.must_yield;
                    st.must_yield = false;
                    if exhausted && sym == RtSym::Yield {
                        self.yield_call(st, safepoint)?;
                    } else {
                        self.call_rt(st, sym, safepoint)?;
                    }
                    st.pc += 1;
                }
                MachOp::CallInd { .. } => {
                    return Err(self.err(st, "indirect call in a function without dynamic calls"));
                }
                _ => {
                    self.step_op(st, &op)?;
                    st.pc += 1;
                }
            }
        }
        Ok(true)
    }

    /// A forked state at a label: enter a block directly, or wait at an internal join.
    fn park(&mut self, mut st: St) -> Result<(), CompileError> {
        let pc = st.pc;
        if let MachOp::Label(l) = self.mf.ops[pc] {
            if (l as usize) < self.f.blocks.len() && l != st.start {
                if st.must_yield {
                    return Err(self.err(&st, "reduction budget exhausted without a yield"));
                }
                return self.arrive(&mut st, l);
            }
        }
        self.pending[pc].push(st);
        Ok(())
    }

    fn target_of(&self, st: &St, label: u32) -> Result<usize, CompileError> {
        let l = label as usize;
        if l >= self.label_at.len() || self.label_at[l] == NONE {
            return Err(self.err(st, "branch to an unbound label"));
        }
        Ok(self.label_at[l] as usize)
    }

    // ---------------------------------------------------------------------------------
    // Table 1: symbolic transfer of local machine ops.
    // ---------------------------------------------------------------------------------

    fn step_op(&mut self, st: &mut St, op: &MachOp) -> Result<(), CompileError> {
        let x86 = self.target == Target::LinuxX86_64;
        match *op {
            MachOp::MovRR { dst, src } => {
                st.regs[dst as usize & 63] = st.regs[src as usize & 63];
            }
            MachOp::MovRI { dst, imm } => {
                st.regs[dst as usize & 63] = self.ar.imm(imm);
                self.fold(st, dst as usize & 63);
            }
            MachOp::Load { dst, base, off } => {
                let v = self.load(st, base, off);
                st.regs[dst as usize & 63] = v;
                self.fold(st, dst as usize & 63);
            }
            MachOp::Store { src, base, off } => {
                self.store(st, src, base, off)?;
            }
            MachOp::Lea { dst, base, off } => {
                if base == self.ri.sp {
                    let v = self.sp_addr(st, off);
                    st.regs[dst as usize & 63] = v;
                } else {
                    let o = self.ar.imm(off as i64 as u64);
                    let v = self.ar.add(st.regs[base as usize & 63], o, false);
                    st.regs[dst as usize & 63] = v;
                    self.fold(st, dst as usize & 63);
                }
            }
            MachOp::AluRR { op, dst, src } => {
                let a = st.regs[dst as usize & 63];
                let b = st.regs[src as usize & 63];
                self.alu(st, op, dst, a, b, x86);
            }
            MachOp::AluRI { op, dst, imm } => {
                let a = st.regs[dst as usize & 63];
                let b = self.ar.imm(imm as i64 as u64);
                if dst == self.ri.reds {
                    // Reduction accounting (rule table entry `reds`): `sub reds, min(cost, 4095)`
                    // of a pending `RedsCheck`, followed by `Jcc Le` to a `Yield` slow path.
                    let _ = a;
                    let owed = st.reds_owed;
                    if op != AluOp::Sub
                        || imm < 1
                        || imm > 4095
                        || !(owed || self.pending_reds(st, imm as u32))
                    {
                        return Err(
                            self.err(st, "reduction decrement without a matching RedsCheck")
                        );
                    }
                    st.reds_owed = false;
                    st.flags = Flags::Reds;
                    st.regs[dst as usize & 63] = self.ar.fresh();
                } else {
                    self.alu(st, op, dst, a, b, x86);
                }
            }
            MachOp::MulOvf { dst, src } => {
                let a = st.regs[dst as usize & 63];
                let b = st.regs[src as usize & 63];
                st.regs[dst as usize & 63] = self.ar.alu(AluOp::Mul, a, b);
                st.flags = Flags::Mul(a, b);
            }
            MachOp::Shift { op, dst, amt } => {
                let a = st.regs[dst as usize & 63];
                let r = self.ar.shift(op, a, amt);
                st.regs[dst as usize & 63] = r;
                st.flags = if x86 && amt % 64 != 0 {
                    Flags::Zero(r)
                } else {
                    Flags::None
                };
                self.fold(st, dst as usize & 63);
            }
            MachOp::CmpRR { a, b } => {
                st.flags = Flags::Cmp(st.regs[a as usize & 63], st.regs[b as usize & 63]);
            }
            MachOp::CmpRI { a, imm } => {
                let b = self.ar.imm(imm as i64 as u64);
                st.flags = Flags::Cmp(st.regs[a as usize & 63], b);
            }
            MachOp::SetCC { cond, dst } => {
                let v = match st.flags {
                    Flags::Cmp(a, b) => self.ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(cond), a, b)),
                    _ => self.ar.fresh(),
                };
                st.regs[dst as usize & 63] = v;
                self.fold(st, dst as usize & 63);
            }
            MachOp::FrameEnter { frame } => {
                if st.delta != 0 || frame != self.mf.frame_size {
                    return Err(self.err(st, "frame entered twice or with a wrong size"));
                }
                // Stack limit: `sp - frame - slack >= ctx.stack_limit` on this path, unless
                // the frame is a leaf's small frame covered by the runtime guard (R-STACK).
                let leaf_ok = frame <= crate::abi_names::native_thunk::LEAF_MAX_FRAME_NO_GROW
                    && !self.has_beam_call();
                if !leaf_ok {
                    let need = self.sp_addr(st, -(frame as i32) - self.ri.stack_slack);
                    let lim = self.ar.intern(Node::Opaque(1, 0, 0));
                    if !self.has_fact(st, Cond::Uge, need, lim, false) {
                        return Err(self.err(st, "frame entered without a stack-limit check"));
                    }
                }
                st.delta = frame as i32;
                let mut i = 0;
                while i < self.csrs.len() {
                    if self.mf.saved_csr_mask & (1u8 << i) != 0 {
                        let off = self.csr_slot(i);
                        set_kv(&mut st.slots, off, st.regs[self.csrs[i] as usize]);
                    }
                    i += 1;
                }
            }
            MachOp::FrameExit { frame } => {
                if st.delta != frame as i32 || frame != self.mf.frame_size {
                    return Err(self.err(st, "frame exit without a matching frame"));
                }
                let mut i = 0;
                while i < self.csrs.len() {
                    if self.mf.saved_csr_mask & (1u8 << i) != 0 {
                        let off = self.csr_slot(i);
                        st.regs[self.csrs[i] as usize] = get_kv(&st.slots, off);
                    }
                    i += 1;
                }
                st.delta = 0;
                st.slots.clear();
            }
            MachOp::GrowStack { frame } => {
                // Runtime grows the stack for `frame`; argument registers are preserved.
                if st.delta != 0 || frame != self.mf.frame_size {
                    return Err(self.err(st, "grow-stack inside the frame or for a wrong size"));
                }
                // R-GROW: on return the stack has room for `frame + slack` below `sp`.
                st.facts.clear();
                let need = self.sp_addr(st, -(frame as i32) - self.ri.stack_slack);
                let lim = self.ar.intern(Node::Opaque(1, 0, 0));
                st.facts.push(Fact {
                    cond: Cond::Uge,
                    a: need,
                    b: lim,
                    add: false,
                });
            }
            MachOp::LeaSym { dst, sym } => {
                let n = match sym {
                    crate::mach::SymRef::Literal(n) => Node::Literal(n),
                    crate::mach::SymRef::XEntry(n) => Node::XEntry(n),
                    crate::mach::SymRef::XRet => Node::XRet,
                };
                st.regs[dst as usize & 63] = self.ar.intern(n);
            }
            MachOp::PrimDesc { dst, local } => {
                st.regs[dst as usize & 63] = self.ar.intern(Node::PrimDesc(local));
            }
            MachOp::DivRem { .. }
            | MachOp::LoadIdx { .. }
            | MachOp::Bswap { .. }
            | MachOp::RorRI { .. }
            | MachOp::FloatBin { .. }
            | MachOp::FloatSqrt { .. }
            | MachOp::FloatNeg { .. }
            | MachOp::IntToFloat { .. }
            | MachOp::FloatToInt { .. }
            | MachOp::FloatCmp { .. } => {
                return Err(self.err(st, "machine op without a rule in a covered function"));
            }
            _ => {}
        }
        Ok(())
    }

    fn has_beam_call(&self) -> bool {
        let mut i = 0;
        while i < self.mf.ops.len() {
            match self.mf.ops[i] {
                MachOp::CallInd { .. } => return true,
                MachOp::CallFunc { func, .. } => {
                    if !crate::abi_names::native_thunk::NativeThunk::is_reserved(func) {
                        return true;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn alu(&mut self, st: &mut St, op: AluOp, dst: u8, a: u32, b: u32, x86: bool) {
        let r = self.ar.alu(op, a, b);
        st.regs[dst as usize & 63] = r;
        st.flags = match op {
            AluOp::Sub => Flags::Cmp(a, b),
            AluOp::Add => Flags::Add(a, b, r),
            AluOp::And | AluOp::Or | AluOp::Xor => {
                if x86 {
                    let z = self.ar.imm(0);
                    Flags::Cmp(r, z)
                } else {
                    Flags::None
                }
            }
            AluOp::Mul => Flags::None,
        };
        self.fold(st, dst as usize & 63);
    }

    fn sp_addr(&mut self, st: &St, off: i32) -> u32 {
        let base = self.ar.intern(Node::SpEntry);
        let o = self.ar.imm((off - st.delta) as i64 as u64);
        self.ar.add(base, o, false)
    }

    fn load(&mut self, st: &St, base: u8, off: i32) -> u32 {
        if base == self.ri.sp {
            let v = get_kv(&st.slots, off - st.delta);
            if v == NONE {
                return self.ar.fresh();
            }
            return v;
        }
        let b = st.regs[base as usize & 63];
        if base == self.ri.ctx && self.ar.get(b) == Node::Ctx {
            if off == crate::abi::CTX_OFF_STACK_LIMIT {
                return self.ar.intern(Node::Opaque(1, 0, 0));
            }
            if off == crate::abi::CTX_OFF_HEAP_LIMIT {
                return self.ar.intern(Node::Opaque(2, st.epoch, 0));
            }
            let v = get_kv(&st.ctxw, off);
            if v == NONE {
                return self.ar.fresh();
            }
            return v;
        }
        let o = self.ar.imm(off as i64 as u64);
        let addr = self.ar.add(b, o, false);
        self.ar.intern(Node::Load(addr, st.epoch))
    }

    fn store(&mut self, st: &mut St, src: u8, base: u8, off: i32) -> Result<(), CompileError> {
        let v = st.regs[src as usize & 63];
        if base == self.ri.sp {
            let key = off - st.delta;
            if off < 0 || st.delta == 0 {
                return Err(self.err(st, "store outside the frame"));
            }
            set_kv(&mut st.slots, key, v);
            return Ok(());
        }
        let b = st.regs[base as usize & 63];
        if base == self.ri.ctx && self.ar.get(b) == Node::Ctx {
            if st.pend == Pend::Raising
                && (off == CTX_OFF_EXC_CLASS
                    || off == CTX_OFF_EXC_CLASS + 8
                    || off == CTX_OFF_EXC_CLASS + 16)
            {
                return Err(self.err(st, "exception state overwritten while propagating"));
            }
            set_kv(&mut st.ctxw, off, v);
            return Ok(());
        }
        if base == self.ri.heap {
            // R_ALLOC: a write at `heap + off` must lie in the reserved region, at or above
            // the current heap top (fresh memory).
            let (hb, ho) = self.base_off(b);
            let at = ho + off as i64;
            if st.reserve.0 != hb || off < 0 || at + 8 > st.reserve.1 {
                return Err(self.err(st, "heap store outside the reserved region"));
            }
            st.hwrites.push((hb, at, v));
            return Ok(());
        }
        Err(self.err(st, "heap store without an allocation rule"))
    }

    /// Affine view `base + offset` of a word.
    fn base_off(&self, w: u32) -> (u32, i64) {
        if let Node::Add(x, c) = self.ar.get(w) {
            if let Some(k) = self.ar.imm_of(c) {
                return (x, k as i64);
            }
        }
        (w, 0)
    }

    /// Objects written since the last call lie below the current heap top.
    /// The heap top advanced exactly over the words written since the last call (the
    /// segment `[base, top)` is tiled by initialized words: no gaps, no misalignment).
    fn heap_settled(&self, st: &St) -> bool {
        let (hb, ho) = self.base_off(st.regs[self.ri.heap as usize]);
        let mut i = 0;
        while i < st.hwrites.len() {
            let (b, k, _) = st.hwrites[i];
            if b != hb || k + 8 > ho {
                return false;
            }
            i += 1;
        }
        if ho < 0 || ho % 8 != 0 {
            return false;
        }
        if ho > 0 && (st.hwrites.is_empty() || st.hwrites[0].0 != hb) {
            return false;
        }
        let mut w = 0i64;
        while w < ho {
            if self.hwrite_at(st, hb, w) == NONE {
                return false;
            }
            w += 8;
        }
        true
    }

    fn hwrite_at(&self, st: &St, b: u32, k: i64) -> u32 {
        let mut i = st.hwrites.len();
        while i > 0 {
            i -= 1;
            if st.hwrites[i].0 == b && st.hwrites[i].1 == k {
                return st.hwrites[i].2;
            }
        }
        NONE
    }

    /// R_ALLOC: the word of a freshly built object with `fields` (header first when
    /// `header != NONE`) tagged `tag`, if the heap writes contain it.
    /// `k` starts an object of the fresh region written since the last call: parsing the
    /// region from its base the way the collector does (a header word with primary tag `00`
    /// spans `1 + arity` words, anything else starts a two-word cons cell) reaches `k`
    /// exactly, so a pointer to `k` is never into the interior of another object.
    fn is_object_start(&self, st: &St, b: u32, k: i64) -> bool {
        let mut p = 0i64;
        while p < k {
            let w = self.hwrite_at(st, b, p);
            if w == NONE {
                return false;
            }
            let size = match self.ar.imm_of(w) {
                Some(h) if h & 3 == crate::abi::TAG_PRIMARY_HEADER => {
                    let n = h >> crate::abi::HDR_ARITY_SHIFT;
                    if n > (1 << 20) {
                        return false;
                    }
                    8 * (1 + n as i64)
                }
                _ => 16,
            };
            p += size;
        }
        p == k
    }

    fn find_object(&mut self, st: &St, header: u64, fields: &[u32], tag: u64) -> u32 {
        let mut i = 0;
        while i < st.hwrites.len() {
            let (b, k, v) = st.hwrites[i];
            let first_ok = if header != u64::MAX {
                self.ar.imm_of(v) == Some(header)
            } else {
                fields.len() > 0 && v == fields[0]
            };
            if first_ok && self.hwrite_at(st, b, k) == v && self.is_object_start(st, b, k) {
                let mut ok = true;
                let mut j = 0;
                let skip = if header != u64::MAX { 0 } else { 1 };
                while ok && j + skip < fields.len() {
                    let off = if header != u64::MAX {
                        8 * (j as i64 + 1)
                    } else {
                        8 * (j as i64 + 1)
                    };
                    let w = self.hwrite_at(st, b, k + off);
                    if w == NONE || w != fields[j + skip] {
                        ok = false;
                    }
                    j += 1;
                }
                if ok {
                    self.rules[R_ALLOC] += 1;
                    let o = self.ar.imm((k as u64).wrapping_add(tag));
                    return self.ar.add(b, o, false);
                }
            }
            i += 1;
        }
        NONE
    }

    // ---------------------------------------------------------------------------------
    // Conditions and facts.
    // ---------------------------------------------------------------------------------

    fn decide(&mut self, st: &St, cond: Cond) -> Option<bool> {
        if let Flags::Cmp(a, b) = st.flags {
            if let (Some(x), Some(y)) = (self.ar.imm_of(a), self.ar.imm_of(b)) {
                return Some(eval_cond(cond, x, y));
            }
            if a == b {
                return Some(eval_cond(cond, 0, 0));
            }
            // The same comparison of the same words was already decided on this path (the
            // words are values: a repeated test cannot change its outcome).
            let neg = crate::mach::negate_cond(cond);
            let mut i = if neg == cond { st.facts.len() } else { 0 };
            while i < st.facts.len() {
                let ft = st.facts[i];
                if !ft.add && ft.a == a && ft.b == b {
                    if ft.cond == cond {
                        return Some(true);
                    }
                    if ft.cond == neg {
                        return Some(false);
                    }
                }
                i += 1;
            }
        }
        None
    }

    fn assume(&mut self, st: &mut St, cond: Cond, holds: bool) {
        let c = if holds {
            cond
        } else {
            crate::mach::negate_cond(cond)
        };
        if let Flags::Cmp(a, b) = st.flags {
            // Heap check: `heap + 8w <= ctx.heap_limit` reserves `8w` bytes at the top.
            if c == Cond::Ule && self.ar.get(b) == Node::Opaque(2, st.epoch, 0) {
                let (hb, ho) = self.base_off(a);
                let (tb, to) = self.base_off(st.regs[self.ri.heap as usize]);
                if hb == tb && ho >= to {
                    st.reserve = (hb, ho);
                }
            }
        }
        match st.flags {
            Flags::Cmp(a, b) => st.facts.push(Fact {
                cond: c,
                a,
                b,
                add: false,
            }),
            Flags::Add(a, b, r) => match c {
                Cond::Ovf | Cond::NoOvf => st.facts.push(Fact {
                    cond: c,
                    a,
                    b,
                    add: true,
                }),
                Cond::Eq | Cond::Ne => {
                    let z = self.ar.imm(0);
                    st.facts.push(Fact {
                        cond: c,
                        a: r,
                        b: z,
                        add: false,
                    })
                }
                _ => {}
            },
            Flags::Zero(r) => {
                let z = self.ar.imm(0);
                st.facts.push(Fact {
                    cond: c,
                    a: r,
                    b: z,
                    add: false,
                })
            }
            _ => {}
        }
    }

    /// Unknown flags reaching a branch are a mismatch; resolve pending call exceptions,
    /// fold registers under the new fact and try to decide the SSA terminator.
    fn after_fact(&mut self, st: &mut St) -> Result<(), CompileError> {
        match st.flags {
            Flags::None | Flags::Mul(..) => return Err(self.err(st, "branch on unknown flags")),
            _ => {}
        }
        self.resolve_call(st)?;
        self.fold_all(st);
        self.try_decide(st);
        Ok(())
    }

    /// The last fact tells whether call `c` raised.
    fn resolve_call(&mut self, st: &mut St) -> Result<(), CompileError> {
        let (k, c) = match st.pend {
            Pend::Call(k, c) | Pend::Helper(k, c) => (k, c),
            _ => return Ok(()),
        };
        let n = st.facts.len();
        if n == 0 {
            return Ok(());
        }
        let ft = st.facts[n - 1];
        let nv = self.ar.imm(TERM_THE_NON_VALUE);
        let zero = self.ar.imm(0);
        let r0 = self.ar.intern(Node::CallRet(c, 0));
        let ex = self.ar.intern(Node::CallExc(c));
        let raised = if !ft.add && ft.a == r0 && ft.b == nv {
            match ft.cond {
                Cond::Eq => Some(true),
                Cond::Ne => Some(false),
                _ => None,
            }
        } else if !ft.add && ft.a == ex && ft.b == zero {
            match ft.cond {
                Cond::Ne => Some(true),
                Cond::Eq => Some(false),
                _ => None,
            }
        } else {
            None
        };
        match raised {
            None => Ok(()),
            Some(true) => {
                st.pend = Pend::Raising;
                Ok(())
            }
            Some(false) => {
                let blk = &self.f.blocks[st.b as usize];
                let ins = &blk.instrs[k as usize];
                let mut dsts: Vec<ValId> = Vec::new();
                crate::lower_rt::instr_defs(ins, &mut dsts);
                let mut i = 0;
                while i < dsts.len() {
                    let from = self.ar.intern(Node::CallRet(c, i as u8));
                    let to = self.ar.val(dsts[i].0);
                    subst(st, from, to);
                    i += 1;
                }
                if let Pend::Helper(..) = st.pend {
                    self.rules[R_BIF_ARITH] += 1;
                }
                st.pend = Pend::None;
                st.k = k + 1;
                st.ek = st.k;
                Ok(())
            }
        }
    }

    /// Decide the SSA terminator from the path facts, entering an unlabelled successor.
    fn try_decide(&mut self, st: &mut St) {
        if st.succ != NONE || st.pend != Pend::None {
            return;
        }
        let blk = &self.f.blocks[st.b as usize];
        if (st.k as usize) < blk.instrs.len() {
            // Only pure instructions may remain.
            let mut k = st.k as usize;
            while k < blk.instrs.len() {
                if pure_dst(&blk.instrs[k]).is_none() && !is_marker(&blk.instrs[k]) {
                    return;
                }
                k += 1;
            }
        }
        let (cond, then_bb, else_bb) = match &blk.term {
            SsaTerm::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } => (*cond, *then_bb, *else_bb),
            SsaTerm::Jump { target, .. } => (ValId(u32::MAX), *target, *target),
            _ => return,
        };
        let d = if cond.0 == u32::MAX {
            Some(true)
        } else {
            self.branch_known(st, cond)
        };
        if let Some(t) = d {
            let target = if t { then_bb } else { else_bb };
            // The outcome is a fact about SSA values (it survives GC and calls).
            if cond.0 != u32::MAX {
                let node = self.pred_node(st, cond);
                if node != NONE {
                    st.hyps.push((node, t));
                }
            }
            if self.retire_to(st, blk.instrs.len() as u32).is_err() {
                return;
            }
            st.succ = target.0;
            // An unlabelled successor can only be entered by falling through.
            if self.label_at.len() <= target.0 as usize || self.label_at[target.0 as usize] == NONE
            {
                self.fall_into(st, target.0);
                self.try_decide(st);
            }
        }
    }

    /// Is SSA branch condition `cond` known true / false on this path?
    fn branch_known(&mut self, st: &St, cond: ValId) -> Option<bool> {
        let s = self.sem(st, cond);
        let zero = self.ar.imm(0);
        match self.vtype(cond) {
            ValType::Bool => {
                if let Some(c) = self.ar.imm_of(s) {
                    return Some(c != 0);
                }
                if self.has_fact(st, Cond::Ne, s, zero, false) {
                    return Some(true);
                }
                if self.has_fact(st, Cond::Eq, s, zero, false) {
                    return Some(false);
                }
                if let Some(t) = self.pred_truth(st, cond) {
                    return Some(t);
                }
                None
            }
            ValType::Term => {
                let t = self
                    .ar
                    .imm(((crate::abi::ATOM_TRUE as u64) << 6) | TAG_ATOM);
                if self.has_fact(st, Cond::Eq, s, t, false) {
                    return Some(true);
                }
                if self.has_fact(st, Cond::Ne, s, t, false) {
                    return Some(false);
                }
                self.pred_truth(st, cond)
            }
            _ => None,
        }
    }

    /// A predicate-defined condition value decided directly by the path facts (fused tests).
    fn pred_truth(&mut self, st: &St, cond: ValId) -> Option<bool> {
        let (b, k) = self.def_of(cond)?;
        let ins = &self.f.blocks[b as usize].instrs[k as usize];
        let mut uses: Vec<ValId> = Vec::new();
        crate::lower_rt::instr_uses(ins, &mut uses);
        let mut ops: Vec<u32> = Vec::with_capacity(uses.len());
        let mut i = 0;
        while i < uses.len() {
            let s = self.sem(st, uses[i]);
            ops.push(s);
            i += 1;
        }
        let is = instr_sym(&mut self.ar, self.f, ins, &ops);
        if is.kind != Kind::Pure || is.defs.len() != 1 {
            return None;
        }
        let node = is.defs[0].1;
        let mut i = 0;
        while i < st.hyps.len() {
            if st.hyps[i].0 == node {
                return Some(st.hyps[i].1);
            }
            i += 1;
        }
        match self.ar.get(node) {
            Node::Op(op, a, b) if is_predicate(op) => self.truth_of(st, op, a, b),
            _ => None,
        }
    }

    /// The predicate node defining condition `cond` (for hypotheses).
    fn pred_node(&mut self, st: &St, cond: ValId) -> u32 {
        let (b, k) = match self.def_of(cond) {
            Some(x) => x,
            None => return NONE,
        };
        let ins = &self.f.blocks[b as usize].instrs[k as usize];
        let mut uses: Vec<ValId> = Vec::new();
        crate::lower_rt::instr_uses(ins, &mut uses);
        let mut ops: Vec<u32> = Vec::with_capacity(uses.len());
        let mut i = 0;
        while i < uses.len() {
            let s = self.sem(st, uses[i]);
            ops.push(s);
            i += 1;
        }
        let is = instr_sym(&mut self.ar, self.f, ins, &ops);
        if is.defs.len() == 1 {
            is.defs[0].1
        } else {
            NONE
        }
    }

    /// Whether the hypotheses assert `pred(op, a, b)`.
    fn hyp_of(&mut self, st: &St, op: u16, a: u32, b: u32) -> Option<bool> {
        let n = self.ar.intern(Node::Op(op, a, b));
        let mut i = 0;
        while i < st.hyps.len() {
            if st.hyps[i].0 == n {
                return Some(st.hyps[i].1);
            }
            i += 1;
        }
        None
    }

    /// Machine code continuing past a decided terminator without reaching the successor's
    /// label is a copy of the successor (tail duplication): enter it by falling through.
    fn settle(&mut self, st: &mut St) {
        let mut n = 0;
        while st.succ != NONE && n < 16 {
            let c = st.succ;
            self.fall_into(st, c);
            self.try_decide(st);
            n += 1;
        }
    }

    /// Enter block `c` by falling through: its parameters alias the edge arguments.
    fn fall_into(&mut self, st: &mut St, c: u32) {
        let args = edge_args(&self.f.blocks[st.b as usize].term, c);
        let params = &self.f.blocks[c as usize].params;
        let mut alias: Vec<(u32, u32)> = Vec::new();
        let mut i = 0;
        while i < params.len() && i < args.len() {
            let s = self.sem(st, args[i]);
            alias.push((params[i].0, s));
            i += 1;
        }
        // Keep aliases of earlier fall-throughs that are still meaningful.
        let mut i = 0;
        while i < st.alias.len() {
            alias.push(st.alias[i]);
            i += 1;
        }
        st.alias = alias;
        st.b = c;
        st.k = 0;
        st.ek = 0;
        st.succ = NONE;
    }

    // ---------------------------------------------------------------------------------
    // Block entries, returns and tail calls.
    // ---------------------------------------------------------------------------------

    fn arrive(&mut self, st: &mut St, l: u32) -> Result<(), CompileError> {
        // Every SSA continuation consistent with the path facts must enter `l` (through
        // blocks without labels and effects); each must meet `E(l)` with its own arguments.
        let mut ends: Vec<(St, Vec<ValId>)> = Vec::new();
        let start = st.clone();
        let mut m2: Vec<St> = Vec::new();
        // Spike rule (P1): the entry path reaching the entry block's own label (a loop header
        // the selector places after the prologue, target of the self-tail-call loop) before any
        // effect: the SSA has not left block 0, whatever the eager fall-through retired.
        if l == 0 && st.start == NONE && st.hwrites.is_empty() && !st.must_yield {
            let mut alt = st.clone();
            alt.b = 0;
            alt.k = 0;
            alt.ek = 0;
            alt.succ = NONE;
            alt.alias = Vec::new();
            let mut args: Vec<ValId> = Vec::new();
            let params = &self.f.blocks[0].params;
            let mut i = 0;
            while i < params.len() {
                args.push(params[i]);
                i += 1;
            }
            ends.push((alt, args));
        } else if {
            let saved = core::mem::take(&mut self.m2_alts);
            let ok = self.ssa_paths(start.clone(), l, 0, &mut ends);
            let alts = core::mem::replace(&mut self.m2_alts, saved);
            let lost = !alts.is_empty() && self.label_pc(l) == usize::MAX;
            if ok && !lost {
                m2 = alts;
            }
            !ok || lost || (ends.is_empty() && m2.is_empty())
        } {
            // Spike rule (P1, M2, V2 14:06): the selector merged an identical successor, so the
            // machine jumps to another SSA block's label while the SSA stays in its own block.
            // The merged label is not a cut: run the machine code from the label with the SSA
            // state unchanged until the next common cut (return, tail call, a label the SSA
            // enters). Bounded by the nesting cap; beyond it the function is not covered.
            if self.why == "terminator does not continue" && self.inline_depth < 4 && self.label_pc(l) != usize::MAX {
                let mut alt = start;
                alt.pc = self.label_pc(l);
                alt.start = l;
                self.inline_depth += 1;
                let ok = self.explore_from(alt)?;
                self.inline_depth -= 1;
                if !ok {
                    self.abort = true;
                }
                return Ok(());
            }
            let mut m = String::from("path enters a block the SSA cannot reach on this path: ");
            m.push_str(self.why);
            m.push_str(" at b");
            push_num(&mut m, self.why_b as u64);
            m.push_str(&self.why_dbg);
            return Err(self.err(st, &m));
        }
        let mut e = 0;
        let mut mine: Vec<(u8, u32)> = Vec::new();
        while e < ends.len() {
            let (mut alt, args) = ends[e].clone();
            // Spike (P1): copies as seen by each SSA continuation (block parameters bound).
            let cs = self.edge_copies(&alt, l);
            if e == 0 {
                mine = cs;
            } else {
                let mut keep: Vec<(u8, u32)> = Vec::new();
                let mut i = 0;
                while i < mine.len() {
                    if cs.contains(&mine[i]) {
                        keep.push(mine[i]);
                    }
                    i += 1;
                }
                mine = keep;
            }
            self.check_entry(&mut alt, l, &args)?;
            e += 1;
        }
        // Spike (P1): meet the label's copies with this arrival's; a label already explored
        // with more copies than now hold is explored again (copies only shrink: terminates).
        let (nc, shrank) = match self.copies[l as usize].clone() {
            _ if ends.is_empty() => (self.copies[l as usize].clone().unwrap_or_default(), false),
            None => (mine, false),
            Some(old) => {
                let mut keep: Vec<(u8, u32)> = Vec::new();
                let mut i = 0;
                while i < old.len() {
                    if mine.contains(&old[i]) {
                        keep.push(old[i]);
                    }
                    i += 1;
                }
                let sh = keep.len() != old.len();
                (keep, sh)
            }
        };
        if !ends.is_empty() {
            self.copies[l as usize] = Some(nc);
        }
        if shrank && self.explored[l as usize] {
            self.explored[l as usize] = false;
            self.tasks.push(l);
        }
        // Spike (P1, M2): the merged-label tails, each with its own branch hypotheses.
        let mut i = 0;
        while i < m2.len() {
            let mut alt = m2[i].clone();
            alt.pc = self.label_pc(l);
            alt.start = l;
            self.inline_depth += 1;
            let ok = self.explore_from(alt)?;
            self.inline_depth -= 1;
            if !ok {
                self.abort = true;
            }
            i += 1;
        }
        if ends.is_empty() {
            return Ok(());
        }
        if !self.queued[l as usize] {
            self.queued[l as usize] = true;
            self.tasks.push(l);
        }
        Ok(())
    }

    /// Enumerate the SSA continuations from `s` that enter block `l`; `false` if some
    /// consistent continuation does not.
    fn ssa_paths(
        &mut self,
        mut s: St,
        l: u32,
        depth: u32,
        ends: &mut Vec<(St, Vec<ValId>)>,
    ) -> bool {
        if depth > 8 {
            self.why = "depth";
            return false;
        }
        if s.succ == NONE {
            let blk = &self.f.blocks[s.b as usize];
            if s.pend != Pend::None || self.retire_to(&mut s, blk.instrs.len() as u32).is_err() {
                // A side exit of the current instruction?
                self.why = "unretired instruction";
                self.why_b = s.b;
                return self.side_exit(&s, l, ends);
            }
            match &blk.term {
                SsaTerm::Jump { target, .. } => s.succ = target.0,
                SsaTerm::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    ..
                } => {
                    let (cond, t, f_) = (*cond, then_bb.0, else_bb.0);
                    match self.branch_known(&s, cond) {
                        Some(true) => s.succ = t,
                        Some(false) => s.succ = f_,
                        None => {
                            let node = self.pred_node(&s, cond);
                            if node == NONE {
                                self.why = "undecidable non-predicate condition";
                                self.why_b = s.b;
                                return false;
                            }
                            {
                                let mut d = alloc::format!(" [undecided b{} cond v{} node {}={}", s.b, cond.0, node, self.dbg_node(node, 4));
                                let mut fs = String::new();
                                let mut i = 0;
                                while i < s.facts.len() && i < 12 {
                                    let ft = s.facts[i];
                                    fs.push_str(&alloc::format!(" {:?}({}={:?},{}={:?})", ft.cond, ft.a, self.ar.get(ft.a), ft.b, self.ar.get(ft.b)));
                                    i += 1;
                                }
                                d.push_str(" facts:");
                                d.push_str(&fs);
                                d.push_str("]");
                                self.why_dbg = d;
                            }
                            let mut yes = s.clone();
                            yes.hyps.push((node, true));
                            yes.succ = t;
                            let mut no = s;
                            no.hyps.push((node, false));
                            no.succ = f_;
                            return self.ssa_paths(yes, l, depth + 1, ends)
                                && self.ssa_paths(no, l, depth + 1, ends);
                        }
                    }
                }
                // Spike rule (P1): a direct tail call to this function itself, implemented as a
                // jump back to the entry block's label with the arguments in the entry block's
                // parameter locations (the selector's self-tail-call loop).
                SsaTerm::TailCallDirect { callee, .. } if callee.0 == self.f.id.0 && l == 0 => {
                    s.succ = 0
                }
                _ => {
                    // Spike rule (P1, M2): a continuation ending in this block (return, tail
                    // call…) while the machine went to a merged label: kept, with its branch
                    // hypotheses, for a run of the label's code (not a cut).
                    if self.inline_depth < 4 {
                        self.m2_alts.push(s);
                        return true;
                    }
                    self.why = "terminator does not continue";
                    self.why_b = s.b;
                    return false;
                }
            }
        }
        let c = s.succ;
        if c == l {
            let args = edge_args(&self.f.blocks[s.b as usize].term, l);
            ends.push((s, args));
            return true;
        }
        // The SSA passes through `c` without the machine entering its code (jump threading
        // past a block that only forwards): follow the SSA semantics of `c` directly.
        self.fall_into(&mut s, c);
        self.ssa_paths(s, l, depth + 1, ends)
    }

    /// `l` as the side exit of the first unretired instruction.
    fn side_exit(&mut self, s: &St, l: u32, ends: &mut Vec<(St, Vec<ValId>)>) -> bool {
        let blk = &self.f.blocks[s.b as usize];
        if (s.k as usize) >= blk.instrs.len() {
            return false;
        }
        let ins = &blk.instrs[s.k as usize];
        match crate::lower_rt::instr_side_exit(ins) {
            Some(x) if x.0 == l => {}
            _ => return false,
        }
        // The exit is taken only when the instruction fails on this path.
        let ok = match ins {
            SsaInstr::UnboxI64 { src, .. } => {
                let x = self.sem(s, *src);
                self.bits_ne(s, x, 15, 15)
            }
            SsaInstr::Add { .. } | SsaInstr::Sub { .. } => {
                let mut uses: Vec<ValId> = Vec::new();
                crate::lower_rt::instr_uses(ins, &mut uses);
                let a = self.sem(s, uses[0]);
                let b = self.sem(s, uses[1]);
                let add = matches!(ins, SsaInstr::Add { .. });
                self.has_fact(s, Cond::Ovf, a, b, add)
            }
            _ => false,
        };
        if !ok {
            return false;
        }
        ends.push((s.clone(), Vec::new()));
        true
    }

    fn check_entry(&mut self, st: &mut St, l: u32, args: &[ValId]) -> Result<(), CompileError> {
        if !self.heap_settled(st) {
            return Err(self.err(st, "heap top not advanced past a new object"));
        }
        if st.delta != self.mf.frame_size as i32 {
            return Err(self.err(st, "block entered outside the frame"));
        }
        // E(l): parameters receive the edge arguments, live-ins stay in place, saved CSRs
        // stay in their slots and unsaved CSRs keep their entry values.
        let target = &self.f.blocks[l as usize];
        let mut i = 0;
        while i < target.params.len() {
            let p = target.params[i];
            if self.konst[p.0 as usize] == NONE && self.locs[p.0 as usize].is_some() {
                let m = self.read_loc(st, p);
                if i >= args.len() || !self.equiv(st, m, args[i]) {
                    return Err(self.err(st, "block parameter not in its location"));
                }
            }
            i += 1;
        }
        let live: Vec<ValId> = self.lv.live_in(l as usize).to_vec();
        let mut i = 0;
        while i < live.len() {
            let v = live[i];
            if self.kept_const(l, v) {
                let m = self.read_loc(st, v);
                if m != self.konst[v.0 as usize] {
                    self.deny.push((l, v.0));
                    self.retry = true;
                    return Err(self.err(st, "hoisted constant not in its location at block entry"));
                }
            } else if self.konst[v.0 as usize] == NONE
                && !contains_val(&target.params, v)
                && !self.denied(l, v)
            {
                let m = self.read_loc(st, v);
                if !self.equiv(st, m, v) {
                    if self.sinkable(v) {
                        // A pure, non-failing definition may be recomputed in `l` instead.
                        self.deny.push((l, v.0));
                        self.retry = true;
                    }
                    return Err(self.err(st, "live value not in its location at block entry"));
                }
            }
            i += 1;
        }
        self.check_csrs(st, false)?;
        Ok(())
    }

    /// Callee-saved discipline: unsaved CSRs keep their entry value; saved ones are in their
    /// slots (inside the frame) or restored (after `FrameExit`).
    fn check_csrs(&mut self, st: &St, restored: bool) -> Result<(), CompileError> {
        let mut i = 0;
        while i < self.csrs.len() {
            let c = self.ar.intern(Node::Csr(i as u8));
            let saved = self.mf.saved_csr_mask & (1u8 << i) != 0;
            let ok = if saved && !restored {
                get_kv(&st.slots, self.csr_slot(i)) == c
            } else {
                st.regs[self.csrs[i] as usize] == c
            };
            if !ok {
                return Err(self.err(st, "callee-saved register not preserved"));
            }
            i += 1;
        }
        Ok(())
    }

    fn ret(&mut self, st: &mut St) -> Result<(), CompileError> {
        self.settle(st);
        if st.pend == Pend::None && self.undecided(st) {
            // Every SSA continuation consistent with the facts must end in this return.
            let alts = self.terminal_alternatives(st)?;
            let mut i = 0;
            while i < alts.len() {
                let mut a = alts[i].clone();
                self.ret_at(&mut a)?;
                i += 1;
            }
            return Ok(());
        }
        self.ret_at(st)
    }

    /// The SSA terminator is a branch the facts do not decide.
    fn undecided(&mut self, st: &mut St) -> bool {
        if st.succ != NONE {
            return false;
        }
        let blk = &self.f.blocks[st.b as usize];
        matches!(blk.term, SsaTerm::Branch { .. } | SsaTerm::Jump { .. })
    }

    /// SSA continuations from `st` (through any blocks, splitting undecided branches into
    /// hypotheses) that reach a terminal terminator.
    fn terminal_alternatives(&mut self, st: &St) -> Result<Vec<St>, CompileError> {
        let mut out: Vec<St> = Vec::new();
        let mut work: Vec<(St, u32)> = Vec::new();
        work.push((st.clone(), 0));
        while !work.is_empty() {
            let n = work.len();
            let (mut s, depth) = work[n - 1].clone();
            work.resize(n - 1, (St::dummy(), 0));
            if depth > 8 {
                return Err(self.err(st, "SSA continuation too deep at a machine exit"));
            }
            if s.succ != NONE {
                let c = s.succ;
                self.fall_into(&mut s, c);
            }
            let blk = &self.f.blocks[s.b as usize];
            self.retire_to(&mut s, blk.instrs.len() as u32)?;
            match &blk.term {
                SsaTerm::Jump { target, .. } => {
                    s.succ = target.0;
                    work.push((s, depth + 1));
                }
                SsaTerm::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    ..
                } => {
                    let (cond, t, e) = (*cond, then_bb.0, else_bb.0);
                    match self.branch_known(&s, cond) {
                        Some(true) => {
                            s.succ = t;
                            work.push((s, depth + 1));
                        }
                        Some(false) => {
                            s.succ = e;
                            work.push((s, depth + 1));
                        }
                        None => {
                            let node = self.pred_node(&s, cond);
                            if node == NONE {
                                return Err(self.err(st, "undecidable branch at a machine exit"));
                            }
                            let mut y = s.clone();
                            y.hyps.push((node, true));
                            y.succ = t;
                            s.hyps.push((node, false));
                            s.succ = e;
                            work.push((y, depth + 1));
                            work.push((s, depth + 1));
                        }
                    }
                }
                _ => out.push(s),
            }
        }
        Ok(out)
    }

    fn ret_at(&mut self, st: &mut St) -> Result<(), CompileError> {
        if !self.heap_settled(st) {
            return Err(self.err(st, "heap top not advanced past a new object"));
        }
        if st.delta != 0 {
            return Err(self.err(st, "return inside the frame"));
        }
        self.check_csrs(st, true)?;
        let r0 = self.ri.rets[0] as usize;
        if st.pend == Pend::Raising {
            let nv = self.ar.imm(TERM_THE_NON_VALUE);
            let term_ret = !self.f.ret_types.is_empty() && self.f.ret_types[0] == ValType::Term;
            if term_ret && st.regs[r0] != nv {
                return Err(self.err(st, "exception propagated without THE_NON_VALUE"));
            }
            return Ok(());
        }
        if st.pend != Pend::None {
            return Err(self.err(st, "return with a pending call result"));
        }
        let blk = &self.f.blocks[st.b as usize];
        self.retire_to(st, blk.instrs.len() as u32)?;
        match &blk.term {
            SsaTerm::Return(vs) => {
                if vs.len() != 1 {
                    return Err(self.err(st, "multi-value return"));
                }
                let m = st.regs[r0];
                if !self.equiv(st, m, vs[0]) {
                    return Err(self.err(st, "returned value not in the return register"));
                }
                Ok(())
            }
            _ => Err(self.err(st, "machine return for a non-return terminator")),
        }
    }

    /// Spike (P1) diagnostics: a node tree to depth `d`.
    fn dbg_node(&self, n: u32, d: u32) -> String {
        if n == NONE {
            return String::from("_");
        }
        let node = self.ar.get(n);
        let mut out = alloc::format!("{}:{:?}", n, node);
        if d == 0 {
            return out;
        }
        let kids: Vec<u32> = match node {
            Node::Op(_, a, b) | Node::Fails(_, a, b) | Node::Add(a, b) | Node::Sub(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) | Node::Mul(a, b) => alloc::vec![a, b],
            Node::Load(a, b) => alloc::vec![a, b],
            _ => Vec::new(),
        };
        if !kids.is_empty() {
            out.push_str("{");
            let mut i = 0;
            while i < kids.len() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&self.dbg_node(kids[i], d - 1));
                i += 1;
            }
            out.push_str("}");
        }
        out
    }

    fn check_args(&mut self, st: &St, args: &[ValId]) -> Result<(), CompileError> {
        let mut i = 0;
        while i < args.len() {
            let m = if i < self.ri.args.len() {
                st.regs[self.ri.args[i] as usize]
            } else if i - self.ri.args.len() < CTX_X_REG_COUNT {
                get_kv(
                    &st.ctxw,
                    CTX_OFF_X_REGS + 8 * ((i - self.ri.args.len()) as i32),
                )
            } else {
                NONE
            };
            if m == NONE || !self.equiv(st, m, args[i]) {
                let sn = self.sem(st, args[i]);
                let ssa = alloc::format!("sem {} def {:?}", self.dbg_node(sn, 4), self.def_of(args[i]).map(|(b, k)| alloc::format!("b{} i{} {:?}", b, k, self.f.blocks[b as usize].instrs[k as usize])));
                let ex = match self.def_of(args[i]) {
                    Some((b, k)) => {
                        let ins = self.f.blocks[b as usize].instrs[k as usize].clone();
                        let e = self.expand(st, &ins);
                        let mut us: Vec<ValId> = Vec::new();
                        crate::lower_rt::instr_uses(&ins, &mut us);
                        let mut t = alloc::format!(" expand {}", self.dbg_node(e, 4));
                        let mut j = 0;
                        while j < us.len() {
                            let sj = self.sem(st, us[j]);
                            let we = self.word_expansion(st, sj);
                            t.push_str(&alloc::format!(" use v{}={} wexp {}", us[j].0, self.dbg_node(sj, 3), self.dbg_node(we, 4)));
                            j += 1;
                        }
                        let mut hw = String::new();
                        let mut j = 0;
                        while j < st.hwrites.len() {
                            hw.push_str(&alloc::format!(" @{}={}", st.hwrites[j].1, self.dbg_node(st.hwrites[j].2, 4)));
                            j += 1;
                        }
                        t.push_str(&alloc::format!(" hw [{}] heap {} epoch {}", hw, self.dbg_node(st.regs[self.ri.heap as usize], 2), st.epoch));
                        t
                    }
                    None => String::new(),
                };
                let cp = if st.start != NONE && (st.start as usize) < self.copies.len() { alloc::format!("{:?}", self.copies[st.start as usize]) } else { String::from("-") };
                let d = alloc::format!("call argument not in its ABI location [arg {} of {} mach {} ssa v{} -> {}{} loc {:?} start b{} copies {}]", i, args.len(), self.dbg_node(m, 4), args[i].0, ssa, ex, self.locs[args[i].0 as usize], st.start, cp);
                return Err(self.err(st, &d));
            }
            i += 1;
        }
        Ok(())
    }

    fn tail_call(&mut self, st: &mut St, func: u32) -> Result<(), CompileError> {
        self.settle(st);
        if st.pend == Pend::None && self.undecided(st) {
            let alts = self.terminal_alternatives(st)?;
            let mut i = 0;
            while i < alts.len() {
                let mut a = alts[i].clone();
                self.tail_call_at(&mut a, func)?;
                i += 1;
            }
            return Ok(());
        }
        self.tail_call_at(st, func)
    }

    fn tail_call_at(&mut self, st: &mut St, func: u32) -> Result<(), CompileError> {
        if !self.heap_settled(st) {
            return Err(self.err(st, "heap top not advanced past a new object"));
        }
        if st.delta != 0 {
            return Err(self.err(st, "tail call inside the frame"));
        }
        if st.pend != Pend::None {
            return Err(self.err(st, "tail call with a pending effect"));
        }
        self.check_csrs(st, true)?;
        let blk = &self.f.blocks[st.b as usize];
        self.retire_to(st, blk.instrs.len() as u32)?;
        match &blk.term {
            SsaTerm::TailCallDirect { callee, args } => {
                if callee.0 != func {
                    return Err(self.err(st, "tail call to the wrong function"));
                }
                self.check_args(st, args)
            }
            _ => Err(self.err(st, "machine tail call for a different terminator")),
        }
    }

    // ---------------------------------------------------------------------------------
    // Calls and safepoints.
    // ---------------------------------------------------------------------------------

    fn call_direct(&mut self, st: &mut St, func: u32, safepoint: u32) -> Result<(), CompileError> {
        self.settle(st);
        if !self.heap_settled(st) {
            return Err(self.err(st, "heap top not advanced past a new object"));
        }
        if st.pend != Pend::None {
            return Err(self.err(st, "call with a pending effect"));
        }
        let j = self.next_effect(st);
        let blk = &self.f.blocks[st.b as usize];
        if j as usize >= blk.instrs.len() {
            return Err(self.err(st, "machine call without an SSA call"));
        }
        self.retire_to(st, j)?;
        let (callee, args) = match &blk.instrs[j as usize] {
            SsaInstr::CallDirect { callee, args, .. } => (*callee, args.clone()),
            _ => return Err(self.err(st, "machine call without an SSA call")),
        };
        if callee.0 != func {
            return Err(self.err(st, "call to the wrong function"));
        }
        if st.delta != self.mf.frame_size as i32 {
            return Err(self.err(st, "call outside the frame"));
        }
        self.check_args(st, &args)?;
        self.safepoint(st, j, safepoint)?;
        // R-RT BEAM call: a callee signals an exception by setting `ctx.exc_class` (and
        // returning THE_NON_VALUE when its first result is a Term); it never clears it. The
        // class word is therefore only a valid exception flag when zero before the call.
        let zero = self.ar.imm(0);
        let cleared = get_kv(&st.ctxw, CTX_OFF_EXC_CLASS) == zero;
        let c = self.calls;
        self.calls += 1;
        self.clobber_after_call(st, true);
        let nr = self.ri.rets.len();
        let mut i = 0;
        while i < nr {
            st.regs[self.ri.rets[i] as usize] = self.ar.intern(Node::CallRet(c, i as u8));
            i += 1;
        }
        let ex = if cleared {
            self.ar.intern(Node::CallExc(c))
        } else {
            self.ar.fresh()
        };
        set_kv(&mut st.ctxw, CTX_OFF_EXC_CLASS, ex);
        st.pend = Pend::Call(j, c);
        let ci = callee.0 as usize;
        if ci < self.nothrow.len() && self.nothrow[ci] {
            // Proven nothrow callee (`compute_nothrow_sound`): no exception check needed.
            let mut dsts: Vec<ValId> = Vec::new();
            crate::lower_rt::instr_defs(&blk.instrs[j as usize], &mut dsts);
            let mut i = 0;
            while i < dsts.len() {
                let from = self.ar.intern(Node::CallRet(c, i as u8));
                let to = self.ar.val(dsts[i].0);
                subst(st, from, to);
                i += 1;
            }
            st.pend = Pend::None;
            st.k = j + 1;
            st.ek = st.k;
        }
        Ok(())
    }

    fn call_rt(&mut self, st: &mut St, sym: RtSym, safepoint: u32) -> Result<(), CompileError> {
        // A slow path of an instruction this block already retired (heap check) belongs to
        // the current block, not to the decided successor.
        let owed = sym == RtSym::GcAlloc && st.hc_owed.0 != NONE;
        if !owed {
            self.settle(st);
        }
        if !self.heap_settled(st) {
            return Err(self.err(st, "heap top not advanced past a new object"));
        }
        if st.pend != Pend::None {
            return Err(self.err(st, "runtime call with a pending effect"));
        }
        if sym == RtSym::Raise {
            return self.raise_term(st, safepoint);
        }
        // Which instruction does this helper implement? The first unretired instruction
        // whose rule allows `sym`.
        let blk = &self.f.blocks[st.b as usize];
        let mut j = st.k as usize;
        let mut found = usize::MAX;
        while j < blk.instrs.len() && found == usize::MAX {
            let ins = &blk.instrs[j];
            let ok = match (ins, sym) {
                (SsaInstr::RedsCheck { .. }, RtSym::Yield) => true,
                (SsaInstr::HeapCheck { .. }, RtSym::GcAlloc) => true,
                (SsaInstr::Add { lhs, rhs, .. }, RtSym::BifAdd)
                | (SsaInstr::Sub { lhs, rhs, .. }, RtSym::BifSub) => {
                    // The helper's operands identify which pending instruction it serves.
                    let a1 = st.regs[self.ri.args[1] as usize];
                    let a2 = st.regs[self.ri.args[2] as usize];
                    self.equiv(st, a1, *lhs) && self.equiv(st, a2, *rhs)
                }
                (
                    SsaInstr::Prim {
                        op: crate::ssa::PrimOp::Cmp(_),
                        args: pargs,
                        ..
                    },
                    RtSym::BifCmp,
                ) => {
                    let a1 = st.regs[self.ri.args[1] as usize];
                    let a2 = st.regs[self.ri.args[2] as usize];
                    pargs.len() == 2 && self.equiv(st, a1, pargs[0]) && self.equiv(st, a2, pargs[1])
                }
                _ => false,
            };
            if ok {
                found = j;
            } else if pure_dst(ins).is_none() && !is_marker(ins) {
                j = blk.instrs.len();
            }
            j += 1;
        }
        if found == usize::MAX && sym == RtSym::GcAlloc && st.hc_owed.0 != NONE {
            return self.owed_gc_alloc(st, safepoint);
        }
        if found == usize::MAX {
            return Err(self.err(st, "runtime call without an SSA instruction that needs it"));
        }
        let j = found as u32;
        self.retire_to(st, j)?;
        if st.delta != self.mf.frame_size as i32 {
            return Err(self.err(st, "runtime call outside the frame"));
        }
        let ins = blk.instrs[j as usize].clone();
        // R-RT: helpers that take `ctx` explicitly get it in the first C argument register.
        let explicit_ctx = match sym {
            RtSym::Yield | RtSym::GcAlloc | RtSym::BifCmp | RtSym::Raise => true,
            _ => false,
        };
        if explicit_ctx && self.ar.get(st.regs[self.ri.args[0] as usize]) != Node::Ctx {
            return Err(self.err(st, "runtime helper without its ctx argument"));
        }
        if let SsaInstr::HeapCheck { words } = &ins {
            let w = self.ar.imm(*words as u64);
            if st.regs[self.ri.args[1] as usize] != w {
                return Err(self.err(st, "GC request for a wrong number of words"));
            }
        }
        // Contract arguments (C ABI registers; `ctx` may be implicit).
        if let SsaInstr::Add { lhs, rhs, .. } | SsaInstr::Sub { lhs, rhs, .. } = &ins {
            let a1 = st.regs[self.ri.args[1] as usize];
            let a2 = st.regs[self.ri.args[2] as usize];
            if !self.equiv(st, a1, *lhs) || !self.equiv(st, a2, *rhs) {
                return Err(self.err(st, "runtime helper arguments do not match"));
            }
        }
        self.safepoint_ex(st, j, safepoint, sym != RtSym::BifCmp)?;
        let mut pre_args = [NONE; 4];
        let mut q = 0;
        while q < 4 && q < self.ri.args.len() {
            pre_args[q] = st.regs[self.ri.args[q] as usize];
            q += 1;
        }
        let c = self.calls;
        self.calls += 1;
        let no_gc = sym == RtSym::BifCmp;
        if no_gc {
            // BifCmp never collects (contract `rt_sym_needs_stack_map`): only caller-saved
            // registers are clobbered.
            self.clobber_c_call(st);
        } else {
            self.clobber_after_call(st, false);
        }
        st.regs[self.ri.cret as usize] = self.ar.intern(Node::CallRet(c, 0));
        match ins {
            SsaInstr::Add { .. } | SsaInstr::Sub { .. } => {
                st.pend = Pend::Helper(j, c);
            }
            SsaInstr::Prim {
                op: crate::ssa::PrimOp::Cmp(cmp),
                args: pargs,
                ..
            } => {
                // R-RT BifCmp(ctx, a, b, exact): 0 iff equal (exact), never raises / GCs.
                let exact = matches!(cmp, crate::ssa::CmpOp::EqExact | crate::ssa::CmpOp::NeExact);
                let want = self.ar.imm(exact as u64);
                if pre_args[3] != want
                    || !self.equiv(st, pre_args[1], pargs[0])
                    || !self.equiv(st, pre_args[2], pargs[1])
                {
                    return Err(self.err(st, "BifCmp arguments do not match"));
                }
                let a = self.sem(st, pargs[0]);
                let b = self.sem(st, pargs[1]);
                // The exactness flag is kept in the top bit of the call id.
                let tagged = if exact { c | (1u32 << 31) } else { c };
                self.cmp_calls.push((tagged, a, b));
                // The comparison is not retired here: its value is decided by the result.
            }
            SsaInstr::HeapCheck { words } => {
                // R-RT GcAlloc: on return `heap_top + 8 * words <= heap_limit`.
                let h = st.regs[self.ri.heap as usize];
                st.reserve = (h, 8 * (words as i64));
                self.rules[R_GC_ALLOC] += 1;
                st.k = j + 1;
                st.ek = st.k;
            }
            _ => {
                // Yield completes its instruction.
                st.k = j + 1;
                st.ek = st.k;
            }
        }
        Ok(())
    }

    /// The `Yield` slow path of a reduction decrement: an erased yield. Its safepoint belongs
    /// to the `RedsCheck` the decrement paid for (the first unretired one, or the last retired).
    fn yield_call(&mut self, st: &mut St, safepoint: u32) -> Result<(), CompileError> {
        if self.ar.get(st.regs[self.ri.args[0] as usize]) != Node::Ctx {
            return Err(self.err(st, "runtime helper without its ctx argument"));
        }
        let blk = &self.f.blocks[st.b as usize];
        let mut j = st.k as usize;
        let mut found = u32::MAX;
        while j < blk.instrs.len() && found == u32::MAX {
            if let SsaInstr::RedsCheck { .. } = blk.instrs[j] {
                found = j as u32;
            } else if pure_dst(&blk.instrs[j]).is_none() && !is_marker(&blk.instrs[j]) {
                j = blk.instrs.len();
            }
            j += 1;
        }
        if found == u32::MAX {
            // Paid for a RedsCheck already retired on this path: find it in a predecessor
            // block of the path is not tracked; accept only without a safepoint.
            if safepoint != NO_SAFEPOINT {
                let sp = self.find_reds_safepoint(st);
                if sp == NONE {
                    return Err(self.err(st, "yield safepoint without its RedsCheck"));
                }
                // The stack map is the owed RedsCheck's: its roots must be held now, and no
                // GC value may have been defined since (it would not be in that map).
                let (ob, ok_) = st.owed_at;
                if !self.no_new_term_since(ob, ok_, st.b, st.k) {
                    return Err(self.err(st, "deferred yield after a new GC value"));
                }
                self.safepoint_at(st, ob, ok_, safepoint, true)?;
            }
        } else {
            self.retire_to(st, found)?;
            self.safepoint(st, found, safepoint)?;
            st.k = found + 1;
            st.ek = st.k;
        }
        let c = self.calls;
        self.calls += 1;
        let _ = c;
        self.clobber_after_call(st, false);
        Ok(())
    }

    /// `Raise { class, reason }`: R-RT Raise(ctx, class, reason) records the exception and
    /// returns; the path must then propagate it (THE_NON_VALUE return).
    fn raise_term(&mut self, st: &mut St, safepoint: u32) -> Result<(), CompileError> {
        // Jump threading: the SSA may reach its `Raise` block through unconditional jumps
        // whose blocks the machine code does not keep (bounded like other continuations).
        let mut hops = 0;
        loop {
            if st.succ != NONE {
                let c = st.succ;
                self.fall_into(st, c);
            }
            let n = self.f.blocks[st.b as usize].instrs.len() as u32;
            self.retire_to(st, n)?;
            match &self.f.blocks[st.b as usize].term {
                SsaTerm::Jump { target, .. } if hops < 8 => {
                    st.succ = target.0;
                    hops += 1;
                }
                _ => break,
            }
        }
        let blk = &self.f.blocks[st.b as usize];
        let (class, reason) = match &blk.term {
            SsaTerm::Raise { class, reason } => (*class, *reason),
            _ => return Err(self.err(st, "raise helper for a non-raise terminator")),
        };
        if self.ar.get(st.regs[self.ri.args[0] as usize]) != Node::Ctx {
            return Err(self.err(st, "runtime helper without its ctx argument"));
        }
        let c = self.ar.imm(class);
        let r = st.regs[self.ri.args[2] as usize];
        if st.regs[self.ri.args[1] as usize] != c || !self.equiv(st, r, reason) {
            return Err(self.err(st, "raise helper arguments do not match"));
        }
        if st.delta != self.mf.frame_size as i32 {
            return Err(self.err(st, "runtime call outside the frame"));
        }
        let n = blk.instrs.len() as u32;
        self.safepoint(st, n, safepoint)?;
        self.calls += 1;
        self.clobber_after_call(st, false);
        st.pend = Pend::Raising;
        Ok(())
    }

    /// The `GcAlloc` slow path of a `HeapCheck` retired earlier on this path.
    fn owed_gc_alloc(&mut self, st: &mut St, safepoint: u32) -> Result<(), CompileError> {
        let (b, k, words) = st.hc_owed;
        if self.ar.get(st.regs[self.ri.args[0] as usize]) != Node::Ctx {
            return Err(self.err(st, "runtime helper without its ctx argument"));
        }
        let w = self.ar.imm(words as u64);
        if st.regs[self.ri.args[1] as usize] != w {
            return Err(self.err(st, "GC request for a wrong number of words"));
        }
        if safepoint != NO_SAFEPOINT {
            let lo = self.sp_base[b as usize] as usize;
            let hi = self.sp_base[b as usize + 1] as usize;
            let mut e = lo;
            let mut found = NONE;
            while e < hi && found == NONE {
                if self.low.safepoints[e].instr == k {
                    found = e as u32;
                }
                e += 1;
            }
            if found == NONE {
                return Err(self.err(st, "GC safepoint without its HeapCheck"));
            }
            self.safepoint_at(st, b, k, safepoint, true)?;
        }
        self.calls += 1;
        self.clobber_after_call(st, false);
        let h = st.regs[self.ri.heap as usize];
        st.reserve = (h, 8 * (words as i64));
        self.rules[R_GC_ALLOC] += 1;
        st.hc_owed = (NONE, NONE, 0);
        Ok(())
    }

    /// The LowerRt safepoint of the RedsCheck owed on this path (last retired one).
    /// No `Term` value is defined between instruction `ok` of block `ob` (exclusive) and
    /// instruction `k` of block `b` (exclusive): same block, or `b` a direct SSA successor of
    /// `ob` (the deferred yield's stack map is `ob`'s RedsCheck's).
    fn no_new_term_since(&self, ob: u32, ok: u32, b: u32, k: u32) -> bool {
        if ob == b {
            return k > ok && !self.term_defined_between(b, ok + 1, k);
        }
        let mut succs: Vec<BlockId> = Vec::new();
        crate::lower_rt::term_succs(&self.f.blocks[ob as usize].term, &mut succs);
        let mut direct = false;
        let mut i = 0;
        while i < succs.len() {
            if succs[i].0 == b {
                direct = true;
            }
            i += 1;
        }
        if !direct {
            return false;
        }
        // `b`'s parameters only rename edge arguments, which are older values (or new ones,
        // caught by the definition check).
        let n = self.f.blocks[ob as usize].instrs.len() as u32;
        !self.term_defined_between(ob, ok + 1, n) && !self.term_defined_between(b, 0, k)
    }

    /// Some instruction `lo..hi` of block `b` defines a `Term` value.
    fn term_defined_between(&self, b: u32, lo: u32, hi: u32) -> bool {
        let blk = &self.f.blocks[b as usize];
        let mut j = lo as usize;
        let mut defs: Vec<ValId> = Vec::new();
        while j < hi as usize && j < blk.instrs.len() {
            defs.clear();
            crate::lower_rt::instr_defs(&blk.instrs[j], &mut defs);
            let mut d = 0;
            while d < defs.len() {
                // Constants (immediates, literal-pool terms) are never collected.
                if self.f.val_types[defs[d].0 as usize] == ValType::Term
                    && self.konst[defs[d].0 as usize] == NONE
                {
                    return true;
                }
                d += 1;
            }
            j += 1;
        }
        false
    }

    fn find_reds_safepoint(&self, st: &St) -> u32 {
        let (b, k) = st.owed_at;
        if b == NONE {
            return NONE;
        }
        let lo = self.sp_base[b as usize] as usize;
        let hi = self.sp_base[b as usize + 1] as usize;
        let mut e = lo;
        while e < hi {
            if self.low.safepoints[e].instr == k {
                return e as u32;
            }
            e += 1;
        }
        NONE
    }

    /// Check the safepoint of a call made for instruction `j` of the current block.
    fn safepoint(&mut self, st: &St, j: u32, sp: u32) -> Result<(), CompileError> {
        self.safepoint_ex(st, j, sp, true)
    }

    fn safepoint_ex(&mut self, st: &St, j: u32, sp: u32, gc: bool) -> Result<(), CompileError> {
        let b = st.b;
        self.safepoint_at(st, b, j, sp, gc)
    }

    /// Safepoint `sp` of a call made for instruction `j` of block `b` (possibly a block the
    /// path left already: the machine state is checked against that instruction's roots, and
    /// everything else GC-typed is invalidated by the call).
    fn safepoint_at(
        &mut self,
        st: &St,
        b: u32,
        j: u32,
        sp: u32,
        gc: bool,
    ) -> Result<(), CompileError> {
        if sp != NO_SAFEPOINT {
            let lo = self.sp_base[b as usize] as usize;
            let hi = self.sp_base[b as usize + 1] as usize;
            let mut e = lo;
            let mut found = u32::MAX;
            while e < hi && found == u32::MAX {
                if self.low.safepoints[e].instr == j {
                    found = e as u32;
                }
                e += 1;
            }
            if found != u32::MAX {
                self.sp_pairs.push((sp, found));
                if (sp as usize) < self.mf.safepoints.len()
                    && self.mf.safepoints[sp as usize].line
                        != self.low.safepoints[found as usize].line
                {
                    return Err(self.err(st, "safepoint line does not match its instruction"));
                }
            }
        }
        if sp == NO_SAFEPOINT {
            return Ok(());
        }
        let spi = sp as usize;
        if spi >= self.mf.safepoints.len() {
            return Err(self.err(st, "safepoint index out of range"));
        }
        // The LowerRt entry of (b, j): its roots are exactly the GC values live across.
        let lo = self.sp_base[b as usize] as usize;
        let hi = self.sp_base[b as usize + 1] as usize;
        let mut e = lo;
        let mut found = usize::MAX;
        while e < hi && found == usize::MAX {
            if self.low.safepoints[e].instr == j {
                found = e;
            }
            e += 1;
        }
        if found == usize::MAX {
            return Err(self.err(st, "call has a safepoint but its instruction has none"));
        }
        if !gc {
            // The helper never collects (R-RT): only the owner is checked.
            return Ok(());
        }
        // A collecting safepoint: everything allocated so far must lie below the heap top
        // (every caller checks this; enforced here so none can skip it).
        if !self.heap_settled(st) {
            return Err(self.err(st, "collecting call with objects above the heap top"));
        }
        let nwant = self.low.safepoints[found].roots.len();
        let got = self.mf.safepoints[spi].roots.clone();
        // Words shown to represent a live GC value here (any root holding one is a term).
        let mut justified: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < nwant {
            let (x, kind) = self.low.safepoints[found].roots[i];
            if self.konst[x.0 as usize] == NONE && kind == GcRootKind::TaggedTerm {
                let vx = self.ar.val(x.0);
                // A value equal by definition to another one (e.g. `x = y + 0`) may be held
                // under the other's name: on a miss, accept the expansion of its definition.
                let mut ok = self.root_holds(st, &got, vx);
                let term_x = self.vtype(x) == ValType::Term;
                if ok && term_x {
                    justified.push(vx);
                }
                // A block parameter entered by fall-through is held under the edge argument's
                // word (`alias`).
                if !ok {
                    let w = self.sem(st, x);
                    ok = w != vx && w != NONE && self.root_holds(st, &got, w);
                    let typed = match self.ar.get(w) {
                        Node::Val(y) => self.f.val_types[y as usize] == ValType::Term,
                        _ => self.is_term_word(w),
                    };
                    if ok && term_x && typed {
                        justified.push(w);
                    }
                }
                if !ok {
                    if let Some((db, dk)) = self.def_of(x) {
                        if db != st.b || dk < st.k {
                            let ins = self.f.blocks[db as usize].instrs[dk as usize].clone();
                            let alt = self.expand(st, &ins);
                            ok = alt != NONE && self.root_holds(st, &got, alt);
                            if ok && term_x {
                                justified.push(alt);
                            }
                        }
                    }
                }
                if !ok {
                    // Spike diag: the value, its words, and what every mach root holds.
                    let w = self.sem(st, x);
                    let mut held = String::new();
                    let mut r = 0;
                    while r < got.len() {
                        let hw = self.root_word(st, &got[r]);
                        held.push_str(&alloc::format!(" {:?}#{}={}", got[r].loc_kind, got[r].reg_or_slot, if hw == NONE { String::from("NONE") } else { self.dbg_node(hw, 3) }));
                        r += 1;
                    }
                    let mut regs = String::new();
                    let mut q = 0;
                    while q < 16 {
                        regs.push_str(&alloc::format!(" r{}={}", q, self.dbg_node(st.regs[q], 2)));
                        q += 1;
                    }
                    let d = alloc::format!(
                        "live GC value without a root holding it at a safepoint [v{} ty {:?} val {} sem {} loc {:?} def {:?} | roots{} | regs{} | delta {}]",
                        x.0, self.vtype(x), self.dbg_node(vx, 1), if w == NONE { String::from("NONE") } else { self.dbg_node(w, 3) },
                        self.locs[x.0 as usize], self.def_of(x), held, regs, st.delta
                    );
                    return Err(self.err(st, &d));
                }
            }
            i += 1;
        }
        // Conversely, the collector scans every root: each must hold a valid term word (an SSA
        // term value or an immediate), never a stale or uninitialized word.
        let mut r = 0;
        while r < got.len() {
            let is_loc = matches!(
                got[r].loc_kind,
                crate::abi::GcLocKind::StackSlot | crate::abi::GcLocKind::PhysReg
            );
            if got[r].root_kind == GcRootKind::TaggedTerm && is_loc {
                let h = self.root_word(st, &got[r]);
                if !self.is_term_word(h) && !contains_u32(&justified, h) {
                    let what = if h == NONE {
                        "GC root location does not hold a term: never written"
                    } else {
                        match self.ar.get(h) {
                            Node::Val(_) => "GC root location does not hold a term: non-term value",
                            Node::Imm(_) => "GC root location does not hold a term: raw immediate",
                            Node::Fresh(_) => "GC root location does not hold a term: unknown word",
                            Node::Load(..) => "GC root location does not hold a term: heap load",
                            Node::CallRet(..) => {
                                "GC root location does not hold a term: call result"
                            }
                            Node::XEntry(_) => "GC root location does not hold a term: entry word",
                            Node::Csr(_) => {
                                "GC root location does not hold a term: callee-saved entry"
                            }
                            Node::Add(..) | Node::Sub(..) => {
                                "GC root location does not hold a term: sum"
                            }
                            _ => "GC root location does not hold a term: other",
                        }
                    };
                    return Err(self.err(st, what));
                }
            }
            r += 1;
        }
        Ok(())
    }

    fn root_word(&self, st: &St, root: &crate::abi::StackMapRoot) -> u32 {
        match root.loc_kind {
            crate::abi::GcLocKind::StackSlot => {
                get_kv(&st.slots, root.reg_or_slot as i32 - st.delta)
            }
            crate::abi::GcLocKind::PhysReg => {
                let idx = root.reg_or_slot as usize;
                if root.reg_or_slot >= 0 && idx < self.csrs.len() {
                    st.regs[self.csrs[idx] as usize]
                } else {
                    NONE
                }
            }
            _ => NONE,
        }
    }

    /// `w` is a word the collector may scan: an SSA `Term` value, an immediate term, or a
    /// literal-pool term (never moved).
    fn is_term_word(&self, w: u32) -> bool {
        if w == NONE {
            return false;
        }
        match self.ar.get(w) {
            Node::Val(y) => self.f.val_types[y as usize] == ValType::Term,
            Node::Imm(c) => c & 3 == 3,
            Node::Literal(_) => true,
            _ => false,
        }
    }

    /// Some tagged-term root location of `got` holds the word `w` on this path.
    fn root_holds(&self, st: &St, got: &[crate::abi::StackMapRoot], w: u32) -> bool {
        let mut r = 0;
        while r < got.len() {
            let root = &got[r];
            if root.root_kind == GcRootKind::TaggedTerm {
                let held = self.root_word(st, root);
                if held != NONE && held == w {
                    return true;
                }
            }
            r += 1;
        }
        false
    }

    /// After a call: caller-saved registers are clobbered, `heap`/`reds` are reloaded, a GC
    /// may have moved every object (only root locations keep their `Val`), loads are stale.
    fn clobber_after_call(&mut self, st: &mut St, beam_call: bool) {
        let mut r = 0;
        while r < 64 {
            let keep = r == self.ri.ctx as usize || is_csr_reg(self.csrs, r as u8);
            if !keep {
                st.regs[r] = self.ar.fresh();
            }
            r += 1;
        }
        let _ = beam_call;
        st.epoch = self.ar.fresh();
        st.flags = Flags::None;
        st.facts.clear();
        st.hwrites.clear();
        st.reserve = (NONE, 0);
        // Anything derived from a heap word is stale; `Val(x)` stays valid where it is a root
        // (checked at the safepoint) or not a pointer at all.
        let mut i = 0;
        while i < st.slots.len() {
            if self.stale(st.slots[i].1) {
                st.slots[i].1 = self.ar.fresh();
            }
            i += 1;
        }
        let mut r = 0;
        while r < 64 {
            if self.stale(st.regs[r]) {
                st.regs[r] = self.ar.fresh();
            }
            r += 1;
        }
        st.ctxw.clear();
    }

    /// A C call that does not collect: caller-saved registers (all but CSRs and pinned
    /// `ctx`/`heap`/`reds`, which the thunk reloads unchanged) are clobbered.
    fn clobber_c_call(&mut self, st: &mut St) {
        // R-RT BifCmp: `beamrt_bif_cmp_thunk` preserves every register but its four argument
        // registers and the C return register.
        let mut i = 0;
        while i < 4 {
            let r = self.ri.args[i] as usize;
            st.regs[r] = self.ar.fresh();
            i += 1;
        }
        st.regs[self.ri.cret as usize] = self.ar.fresh();
        st.flags = Flags::None;
    }

    fn stale(&self, s: u32) -> bool {
        match self.ar.get(s) {
            Node::Load(..)
            | Node::Add(..)
            | Node::Sub(..)
            | Node::And(..)
            | Node::Or(..)
            | Node::Xor(..)
            | Node::Mul(..)
            | Node::Shift(..) => true,
            _ => false,
        }
    }
}

impl St {
    fn dummy() -> St {
        St {
            pc: 0,
            regs: [0; 64],
            flags: Flags::None,
            delta: 0,
            slots: Vec::new(),
            ctxw: Vec::new(),
            epoch: 0,
            facts: Vec::new(),
            b: 0,
            k: 0,
            ek: 0,
            succ: NONE,
            pend: Pend::None,
            alias: Vec::new(),
            start: NONE,
            must_yield: false,
            reds_owed: false,
            owed_at: (NONE, NONE),
            hyps: Vec::new(),
            hwrites: Vec::new(),
            hc_owed: (NONE, NONE, 0),
            reserve: (NONE, 0),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Small helpers.
// ---------------------------------------------------------------------------------------------

fn get_kv(kv: &[(i32, u32)], k: i32) -> u32 {
    let mut i = 0;
    while i < kv.len() {
        if kv[i].0 == k {
            return kv[i].1;
        }
        i += 1;
    }
    NONE
}

fn set_kv(kv: &mut Vec<(i32, u32)>, k: i32, v: u32) {
    let mut i = 0;
    while i < kv.len() {
        if kv[i].0 == k {
            kv[i].1 = v;
            return;
        }
        i += 1;
    }
    kv.push((k, v));
}

/// A constant i64 that fits the 60-bit small-integer range.
fn imm_fits_small(c: Option<u64>) -> bool {
    match c {
        Some(c) => ((c << 4) as i64 >> 4) as u64 == c,
        None => false,
    }
}

fn is_predicate(op: u16) -> bool {
    op == OP_EQ_I64
        || op == OP_LT_I64
        || op == OP_TEST_ARITY
        || op == OP_IS_TAGGED_TUPLE
        || (op >= OP_TYPE_TEST && op < OP_TYPE_TEST + 17)
        || (op >= OP_CMP && op < OP_CMP + 6)
}

fn contains_u64(xs: &[u64], x: u64) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

fn all_in(xs: &[u64], ys: &[u64]) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if !contains_u64(ys, xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Word `w` occurs in a register, a slot, the flags or a fact of `st`.
fn mentions(st: &St, w: u32) -> bool {
    let mut r = 0;
    while r < 64 {
        if st.regs[r] == w {
            return true;
        }
        r += 1;
    }
    let mut i = 0;
    while i < st.slots.len() {
        if st.slots[i].1 == w {
            return true;
        }
        i += 1;
    }
    match st.flags {
        Flags::Cmp(x, y) => {
            if x == w || y == w {
                return true;
            }
        }
        _ => {}
    }
    let mut i = 0;
    while i < st.facts.len() {
        if st.facts[i].a == w || st.facts[i].b == w {
            return true;
        }
        i += 1;
    }
    false
}

fn contains_hyp(hs: &[(u32, bool)], h: (u32, bool)) -> bool {
    let mut i = 0;
    while i < hs.len() {
        if hs[i] == h {
            return true;
        }
        i += 1;
    }
    false
}

fn contains_fact(fs: &[Fact], f: Fact) -> bool {
    let mut i = 0;
    while i < fs.len() {
        if fs[i] == f {
            return true;
        }
        i += 1;
    }
    false
}

fn contains_u32(v: &[u32], x: u32) -> bool {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// Two states at one join may be merged: same SSA position and pending effects.
fn compatible(a: &St, b: &St) -> bool {
    a.b == b.b
        && a.k == b.k
        && a.ek == b.ek
        && a.succ == b.succ
        && a.pend == b.pend
        && a.alias == b.alias
        && a.start == b.start
        && a.delta == b.delta
        && a.must_yield == b.must_yield
        && a.reds_owed == b.reds_owed
        && a.owed_at == b.owed_at
        && a.hwrites == b.hwrites
        && a.hc_owed == b.hc_owed
        && a.reserve == b.reserve
        && a.epoch == b.epoch
}

fn subst(st: &mut St, from: u32, to: u32) {
    let mut r = 0;
    while r < 64 {
        if st.regs[r] == from {
            st.regs[r] = to;
        }
        r += 1;
    }
    let mut i = 0;
    while i < st.slots.len() {
        if st.slots[i].1 == from {
            st.slots[i].1 = to;
        }
        i += 1;
    }
}

fn is_csr_reg(csrs: &[u8], r: u8) -> bool {
    let mut i = 0;
    while i < csrs.len() {
        if csrs[i] == r {
            return true;
        }
        i += 1;
    }
    false
}

fn contains_val(vs: &[ValId], v: ValId) -> bool {
    let mut i = 0;
    while i < vs.len() {
        if vs[i].0 == v.0 {
            return true;
        }
        i += 1;
    }
    false
}

/// Destination of a pure (effect-free) instruction.
fn pure_dst(ins: &SsaInstr) -> Option<ValId> {
    match ins {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
        | SsaInstr::ConstLiteral { dst, .. }
        | SsaInstr::Add { dst, .. }
        | SsaInstr::Sub { dst, .. }
        | SsaInstr::CmpEq { dst, .. }
        | SsaInstr::CmpLt { dst, .. }
        | SsaInstr::TupleGet { dst, .. }
        | SsaInstr::ConsHead { dst, .. }
        | SsaInstr::ConsTail { dst, .. }
        | SsaInstr::MakeTuple { dst, .. }
        | SsaInstr::MakeCons { dst, .. }
        | SsaInstr::BoxI64 { dst, .. }
        | SsaInstr::UnboxI64 { dst, .. } => Some(*dst),
        SsaInstr::Prim {
            dsts,
            fail: None,
            op,
            ..
        } if dsts.len() == 1 => match op {
            crate::ssa::PrimOp::TypeTest(_)
            | crate::ssa::PrimOp::TestArity(_)
            | crate::ssa::PrimOp::IsTaggedTuple { .. }
            | crate::ssa::PrimOp::Cmp(_) => Some(dsts[0]),
            _ => None,
        },
        _ => None,
    }
}

fn const_dst(ins: &SsaInstr) -> Option<ValId> {
    match ins {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
        | SsaInstr::ConstLiteral { dst, .. } => Some(*dst),
        _ => None,
    }
}

fn is_marker(ins: &SsaInstr) -> bool {
    matches!(
        ins,
        SsaInstr::Line { .. } | SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. }
    )
}

fn edge_args(t: &SsaTerm, l: u32) -> Vec<ValId> {
    match t {
        SsaTerm::Jump { target, args } if target.0 == l => args.clone(),
        SsaTerm::TailCallDirect { args, .. } if l == 0 => args.clone(),
        SsaTerm::Branch {
            then_bb,
            then_args,
            else_bb,
            else_args,
            ..
        } => {
            if then_bb.0 == l {
                then_args.clone()
            } else if else_bb.0 == l {
                else_args.clone()
            } else {
                Vec::new()
            }
        }
        _ => Vec::new(),
    }
}

fn swap_cond(c: Cond) -> Cond {
    match c {
        Cond::Lt => Cond::Gt,
        Cond::Gt => Cond::Lt,
        Cond::Le => Cond::Ge,
        Cond::Ge => Cond::Le,
        Cond::Ult => Cond::Ugt,
        Cond::Ugt => Cond::Ult,
        Cond::Ule => Cond::Uge,
        Cond::Uge => Cond::Ule,
        other => other,
    }
}

fn eval_cond(c: Cond, a: u64, b: u64) -> bool {
    let (sa, sb) = (a as i64, b as i64);
    match c {
        Cond::Eq => a == b,
        Cond::Ne => a != b,
        Cond::Lt => sa < sb,
        Cond::Le => sa <= sb,
        Cond::Gt => sa > sb,
        Cond::Ge => sa >= sb,
        Cond::Ult => a < b,
        Cond::Ule => a <= b,
        Cond::Ugt => a > b,
        Cond::Uge => a >= b,
        Cond::Ovf => sa.checked_sub(sb).is_none(),
        Cond::NoOvf => sa.checked_sub(sb).is_some(),
        _ => false,
    }
}

#[allow(dead_code)]
fn shift_unused(_s: ShiftOp) {}
