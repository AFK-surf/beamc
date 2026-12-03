//! Per-function BEAM register machine -> block-parameter SSA lifter.
//!
//! Pipeline for one function:
//! 1. split the function's code into BEAM blocks at `label` instructions;
//! 2. compute the register-file layout (x / y / fr registers -> dense register ids);
//! 3. describe every instruction's register effects (`Eff`) once;
//! 4. forward analysis of the exception-handler stack (`try`/`catch` tags in Y registers);
//! 5. backward liveness fixpoint (including exception edges into handlers);
//! 6. lift each reachable block: its live-in registers become block parameters, side exits
//!    (fail labels, exception edges) go through zero-parameter trampoline blocks that jump to
//!    the target with the current register values;
//! 7. drop unreachable blocks, insert `RedsCheck` at loop headers.

use super::program::{
    bigint_node, int_node, lerr_at, small_fits, Callee, FuncInfo, ModCtx, ProgCtx, NONE, XA_ERLANG,
    XA_SEND, XA_TRY_CLAUSE,
};
use super::{
    BlockId, BsKind, BsSegment, CallConv, CmpOp, FloatOp, FuncId, LitNode, PrimOp, RecordRef,
    SsaBlock, SsaFunction, SsaInstr, SsaTerm, SwitchCase, SwitchKey, SwitchKind, TypeTest, ValId,
    ValType, BS_FLAG_LITTLE, BS_FLAG_NATIVE, BS_FLAG_SIGNED,
};
use crate::abi;
use crate::beam::opcodes::*;
use crate::beam::{BeamArg, BeamInstr, BeamModule, MAX_REG};
use crate::CompileError;
use alloc::vec::Vec;

/// Register effects of one BEAM instruction.
#[derive(Clone)]
struct Eff {
    uses: Vec<u32>,
    defs: Vec<u32>,
    /// Registers made undefined (catch tags cleared, ...).
    kills: Vec<u32>,
    /// All x registers are clobbered (calls).
    kill_x: bool,
    /// All y registers become undefined (allocate / deallocate).
    kill_y: bool,
    /// `trim N`: y(i + N) becomes y(i).
    trim: u32,
    /// Labels reachable from this instruction (fail labels, jump targets).
    edges: Vec<u32>,
    /// May raise to the innermost active handler.
    raises: bool,
    /// A guard BIF whose failure depends on this register's type.
    bif_type: Option<(u32, u16)>,
    /// The operand type proved that this BIF cannot take its failure edge.
    bif_total: bool,
    /// No fall-through.
    terminator: bool,
    /// `try`/`catch`: push (y reg number, handler label, is_catch).
    push: Option<(u32, u32, bool)>,
    /// `try_end`/`catch_end`/`try_case`: pop the handler held in this y reg number.
    pop: Option<u32>,
}

impl Eff {
    fn new() -> Self {
        Eff {
            uses: Vec::new(),
            defs: Vec::new(),
            kills: Vec::new(),
            kill_x: false,
            kill_y: false,
            trim: 0,
            edges: Vec::new(),
            raises: false,
            bif_type: None,
            bif_total: false,
            terminator: false,
            push: None,
            pop: None,
        }
    }
}

#[derive(Clone, Copy)]
struct Layout {
    nx: u32,
    ny: u32,
    nf: u32,
}

impl Layout {
    fn total(&self) -> u32 {
        self.nx + self.ny + self.nf
    }
    fn words(&self) -> usize {
        (self.total() as usize).div_ceil(64)
    }
}

type HStack = Vec<(u32, u32, bool)>;

// Facts are predicates that hold on every incoming path. Subtype facts include
// the supertype bits so intersections preserve e.g. Number at an integer/float join.
const TY_MAP: u16 = 1;
const TY_TUPLE: u16 = 1 << 1;
const TY_LIST: u16 = 1 << 2;
const TY_CONS: u16 = (1 << 3) | TY_LIST;
const TY_BITSTR: u16 = 1 << 4;
const TY_BINARY: u16 = (1 << 5) | TY_BITSTR;
const TY_NUMBER: u16 = 1 << 6;
const TY_INT: u16 = (1 << 7) | TY_NUMBER;
const TY_FLOAT: u16 = (1 << 8) | TY_NUMBER;
const TY_ATOM: u16 = 1 << 9;

fn max_reg_in(a: &BeamArg, mx: &mut u32, my: &mut u32, mf: &mut u32) {
    match a {
        BeamArg::XReg(r) => {
            if *r + 1 > *mx {
                *mx = *r + 1;
            }
        }
        BeamArg::YReg(r) => {
            if *r + 1 > *my {
                *my = *r + 1;
            }
        }
        BeamArg::FReg(r) => {
            if *r + 1 > *mf {
                *mf = *r + 1;
            }
        }
        BeamArg::TypedReg { reg, is_y, .. } => {
            if *is_y {
                if *reg + 1 > *my {
                    *my = *reg + 1;
                }
            } else if *reg + 1 > *mx {
                *mx = *reg + 1;
            }
        }
        BeamArg::List(items) => {
            let mut i = 0;
            while i < items.len() {
                max_reg_in(&items[i], mx, my, mf);
                i += 1;
            }
        }
        _ => {}
    }
}

fn uval(a: &BeamArg) -> u64 {
    match a {
        BeamArg::Unsigned(v) => *v,
        BeamArg::LiteralInt(v) => {
            if *v < 0 {
                0
            } else {
                *v as u64
            }
        }
        _ => 0,
    }
}

fn label_of(a: &BeamArg) -> u32 {
    match a {
        BeamArg::Label(l) => *l,
        _ => 0,
    }
}

fn list_of(a: &BeamArg) -> &[BeamArg] {
    match a {
        BeamArg::List(l) => l,
        _ => &[],
    }
}

fn unsigned_overflow(a: &BeamArg) -> bool {
    match a {
        BeamArg::BigInt(bytes) if bytes.len() > 8 && bytes[0] & 0x80 == 0 => {
            bytes.len() > 9 || bytes[0] != 0
        }
        _ => false,
    }
}

fn implicit_x(ins: &BeamInstr) -> u32 {
    let a0 = if ins.args.is_empty() {
        0
    } else {
        uval(&ins.args[0]) as u32
    };
    match ins.opcode {
        OP_CALL | OP_CALL_LAST | OP_CALL_ONLY | OP_CALL_EXT | OP_CALL_EXT_LAST
        | OP_CALL_EXT_ONLY => a0,
        OP_CALL_FUN => a0 + 1,
        OP_CALL_FUN2 => uval(&ins.args[1]) as u32,
        OP_APPLY | OP_APPLY_LAST => a0 + 2,
        OP_FUNC_INFO => uval(&ins.args[2]) as u32,
        OP_RAW_RAISE | OP_TRY_CASE => 3,
        OP_SEND => 2,
        OP_RETURN | OP_BS_INIT_WRITABLE | OP_BUILD_STACKTRACE | OP_LOOP_REC => 1,
        _ => 0,
    }
}

enum RegisterReadError {
    OutOfRange,
    Undefined,
}

fn read_register(regs: &[Option<ValId>], reg: u32) -> Result<ValId, RegisterReadError> {
    if reg as usize >= regs.len() {
        return Err(RegisterReadError::OutOfRange);
    }
    let value = regs[reg as usize];
    match value {
        Some(value) => Ok(value),
        None => Err(RegisterReadError::Undefined),
    }
}

fn collect_call_args(
    regs: &[Option<ValId>],
    count: u32,
) -> Result<Vec<ValId>, RegisterReadError> {
    let mut args = Vec::with_capacity(count as usize);
    let mut i = 0;
    let mut error = None;
    while i < count && error.is_none() {
        match read_register(regs, i) {
            Ok(value) => args.push(value),
            Err(failure) => error = Some(failure),
        }
        i += 1;
    }
    match error {
        Some(failure) => Err(failure),
        None => Ok(args),
    }
}

fn write_register(regs: &mut [Option<ValId>], reg: u32, value: ValId) {
    regs[reg as usize] = Some(value);
}

fn collect_edge_args(
    regs: &[Option<ValId>],
    param_regs: &[u32],
    x0: Option<ValId>,
) -> Option<Vec<ValId>> {
    let mut args = Vec::with_capacity(param_regs.len());
    let mut k = 0;
    let mut missing = false;
    while k < param_regs.len() && !missing {
        let r = param_regs[k];
        let value = match (r, x0) {
            (0, Some(value)) => Some(value),
            _ => regs[r as usize],
        };
        match value {
            Some(value) => args.push(value),
            None => missing = true,
        }
        k += 1;
    }
    if missing {
        None
    } else {
        Some(args)
    }
}

fn terminate_block(blocks: &mut [SsaBlock], current: &mut Option<u32>, term: SsaTerm) {
    if let Some(c) = *current {
        blocks[c as usize].term = term;
    }
    *current = None;
}

fn finish_jump(
    blocks: &mut [SsaBlock],
    current: &mut Option<u32>,
    target: BlockId,
    args: Vec<ValId>,
) {
    terminate_block(blocks, current, SsaTerm::Jump { target, args });
}

fn finish_branch(
    blocks: &mut [SsaBlock],
    current: &mut Option<u32>,
    cond: ValId,
    continuation: BlockId,
    failure: BlockId,
    failure_args: Vec<ValId>,
) {
    terminate_block(
        blocks,
        current,
        SsaTerm::Branch {
            cond,
            then_bb: continuation,
            then_args: Vec::new(),
            else_bb: failure,
            else_args: failure_args,
        },
    );
    *current = Some(continuation.0);
}

fn finish_switch(
    blocks: &mut [SsaBlock],
    current: &mut Option<u32>,
    val: ValId,
    kind: SwitchKind,
    cases: Vec<SwitchCase>,
    default: BlockId,
    default_args: Vec<ValId>,
) {
    terminate_block(
        blocks,
        current,
        SsaTerm::Switch {
            val,
            kind,
            cases,
            default,
            default_args,
        },
    );
}

enum TermConstant {
    Small(i64),
    Atom(u32),
    Nil,
    Literal(u32),
}

fn constant_instr(dst: ValId, constant: TermConstant) -> SsaInstr {
    match constant {
        TermConstant::Small(val) => SsaInstr::ConstSmall { dst, val },
        TermConstant::Atom(atom_id) => SsaInstr::ConstAtom { dst, atom_id },
        TermConstant::Nil => SsaInstr::ConstNil { dst },
        TermConstant::Literal(lit) => SsaInstr::ConstLiteral { dst, lit },
    }
}

#[allow(
    clippy::vec_init_then_push,
    reason = "Aeneas models Vec::push without the boxed array used by vec![value]"
)]
fn comparison_instr(dst: ValId, op: CmpOp, lhs: ValId, rhs: ValId) -> SsaInstr {
    let mut args = Vec::with_capacity(2);
    args.push(lhs);
    args.push(rhs);
    let mut dsts = Vec::with_capacity(1);
    dsts.push(dst);
    SsaInstr::Prim {
        dsts,
        op: PrimOp::Cmp(op),
        args,
        fail: None,
    }
}

fn make_tuple_instr(dst: ValId, elems: Vec<ValId>) -> SsaInstr {
    SsaInstr::MakeTuple {
        dst,
        elems,
        stack_alloc: false,
    }
}

fn tuple_element_instr(dst: ValId, tuple: ValId, idx: u32) -> SsaInstr {
    SsaInstr::TupleGet { dst, tuple, idx }
}

fn cons_element_instr(dst: ValId, list: ValId, head: bool) -> SsaInstr {
    if head {
        SsaInstr::ConsHead { dst, list }
    } else {
        SsaInstr::ConsTail { dst, list }
    }
}

#[allow(
    clippy::vec_init_then_push,
    reason = "Aeneas models Vec::push without the boxed array used by vec![value]"
)]
fn result_primitive(
    dst: ValId,
    op: PrimOp,
    args: Vec<ValId>,
    fail: Option<BlockId>,
) -> SsaInstr {
    let mut dsts = Vec::with_capacity(1);
    dsts.push(dst);
    SsaInstr::Prim {
        dsts,
        op,
        args,
        fail,
    }
}

fn effect_primitive(op: PrimOp, args: Vec<ValId>, fail: Option<BlockId>) -> SsaInstr {
    SsaInstr::Prim {
        dsts: Vec::new(),
        op,
        args,
        fail,
    }
}

#[inline]
fn map_put_instr(dst: ValId, args: Vec<ValId>, fail: Option<BlockId>, exact: bool) -> SsaInstr {
    let op = if exact {
        PrimOp::MapPutExact
    } else {
        PrimOp::MapPutAssoc
    };
    result_primitive(dst, op, args, fail)
}

#[inline]
fn record_update_instr(
    dst: ValId,
    args: Vec<ValId>,
    size: u32,
    idxs: Vec<u32>,
    inplace: bool,
) -> SsaInstr {
    result_primitive(
        dst,
        PrimOp::UpdateRecord {
            size,
            idxs,
            inplace,
        },
        args,
        None,
    )
}

#[inline]
fn bitstring_create_instr(
    dst: ValId,
    args: Vec<ValId>,
    fail: Option<BlockId>,
    unit: u32,
    segments: Vec<BsSegment>,
) -> SsaInstr {
    result_primitive(dst, PrimOp::BsCreateBin { unit, segments }, args, fail)
}

#[inline]
#[allow(
    clippy::vec_init_then_push,
    reason = "Aeneas models Vec::push without the boxed array used by vec![value]"
)]
fn get_exception_instr(class: ValId, reason: ValId, stack: ValId) -> SsaInstr {
    let mut dsts = Vec::with_capacity(3);
    dsts.push(class);
    dsts.push(reason);
    dsts.push(stack);
    SsaInstr::Prim {
        dsts,
        op: PrimOp::GetException,
        args: Vec::new(),
        fail: None,
    }
}

enum ArithmeticOp {
    Add,
    Sub,
    Mul,
}

fn bif_instr(
    dst: ValId,
    mod_atom: u32,
    fun_atom: u32,
    args: Vec<ValId>,
    exc: Option<BlockId>,
    arithmetic: Option<ArithmeticOp>,
) -> SsaInstr {
    match arithmetic {
        Some(ArithmeticOp::Add) => SsaInstr::Add {
            dst,
            lhs: args[0],
            rhs: args[1],
            overflow: None,
        },
        Some(ArithmeticOp::Sub) => SsaInstr::Sub {
            dst,
            lhs: args[0],
            rhs: args[1],
            overflow: None,
        },
        Some(ArithmeticOp::Mul) => SsaInstr::Mul {
            dst,
            lhs: args[0],
            rhs: args[1],
            overflow: None,
        },
        None => SsaInstr::CallBif {
            dst,
            mod_atom,
            fun_atom,
            args,
            exc,
        },
    }
}

fn make_fun_instr(dst: ValId, callee: FuncId, free: Vec<ValId>) -> SsaInstr {
    SsaInstr::MakeFun { dst, callee, free }
}

fn send_instr(dst: ValId, pid: ValId, msg: ValId) -> SsaInstr {
    SsaInstr::Send {
        dst,
        pid,
        msg,
        move_unique: false,
    }
}

fn receive_peek_instr(dst: ValId, has_msg: ValId) -> SsaInstr {
    SsaInstr::RecvPeek { dst, has_msg }
}

fn receive_wait_instr(timeout: Option<ValId>, timeout_bb: Option<BlockId>) -> SsaInstr {
    SsaInstr::RecvWait { timeout, timeout_bb }
}

fn finish_raise(
    blocks: &mut [SsaBlock],
    current: &mut Option<u32>,
    class: u64,
    reason: ValId,
) {
    terminate_block(blocks, current, SsaTerm::Raise { class, reason });
}

enum CallTarget {
    Direct(FuncId),
    Import { mod_atom: u32, fun_atom: u32 },
    Apply { mod_val: ValId, fun_val: ValId },
    Closure(ValId),
}

#[allow(
    clippy::vec_init_then_push,
    reason = "Aeneas models Vec::push without the boxed array used by vec![value]"
)]
fn call_instr(
    dst: ValId,
    target: CallTarget,
    args: Vec<ValId>,
    exc: Option<BlockId>,
) -> SsaInstr {
    match target {
        CallTarget::Direct(callee) => {
            let mut dsts = Vec::with_capacity(1);
            dsts.push(dst);
            SsaInstr::CallDirect {
                dsts,
                callee,
                args,
                exc,
            }
        }
        CallTarget::Import { mod_atom, fun_atom } => SsaInstr::CallBif {
            dst,
            mod_atom,
            fun_atom,
            args,
            exc,
        },
        CallTarget::Apply { mod_val, fun_val } => SsaInstr::CallApply {
            dst,
            mod_val,
            fun_val,
            args,
            exc,
        },
        CallTarget::Closure(fun_val) => SsaInstr::CallFun {
            dst,
            fun_val,
            args,
            exc,
        },
    }
}

fn finish_tail_call(
    blocks: &mut [SsaBlock],
    current: &mut Option<u32>,
    target: CallTarget,
    args: Vec<ValId>,
) {
    let term = match target {
        CallTarget::Direct(callee) => SsaTerm::TailCallDirect { callee, args },
        CallTarget::Import { mod_atom, fun_atom } => SsaTerm::TailCallBif {
            mod_atom,
            fun_atom,
            args,
        },
        CallTarget::Apply { mod_val, fun_val } => SsaTerm::TailCallApply {
            mod_val,
            fun_val,
            args,
        },
        CallTarget::Closure(fun_val) => SsaTerm::TailCallFun { fun_val, args },
    };
    terminate_block(blocks, current, term);
}

#[allow(
    clippy::vec_init_then_push,
    reason = "Aeneas models Vec::push without the boxed array used by vec![value]"
)]
fn finish_return(blocks: &mut [SsaBlock], current: &mut Option<u32>, value: ValId) {
    let mut values = Vec::with_capacity(1);
    values.push(value);
    terminate_block(blocks, current, SsaTerm::Return(values));
}

fn start_entry(
    blocks: &mut [SsaBlock],
    regs: &mut [Option<ValId>],
    current: &mut Option<u32>,
    entry: u32,
    params: &[ValId],
) {
    *current = Some(entry);
    blocks[entry as usize]
        .instrs
        .push(SsaInstr::RedsCheck { cost: 1 });
    let mut k = 0;
    while k < params.len() {
        regs[k] = Some(params[k]);
        k += 1;
    }
}

struct FnLift<'a, 'p> {
    ctx: &'a ProgCtx<'p>,
    m: &'a BeamModule,
    mc: &'a ModCtx,
    /// The program's literal pool as of this function (read-only; module literals).
    lits: &'a [LitNode],
    /// Literal nodes this function adds; node `k` gets pool index `lit_base + k`.
    new_lits: Vec<LitNode>,
    lit_base: u32,
    fi: FuncInfo,
    lay: Layout,
    // BEAM blocks
    bstart: Vec<usize>,
    bend: Vec<usize>,
    /// label -> BEAM block index (only labels of this function are meaningful).
    label_block: Vec<u32>,
    effs: Vec<Eff>,
    entry_state: Vec<Option<HStack>>,
    live: Vec<u64>,
    // SSA output
    blocks: Vec<SsaBlock>,
    val_types: Vec<ValType>,
    ssa_of: Vec<u32>,
    param_regs: Vec<Vec<u32>>,
    regs: Vec<Option<ValId>>,
    cur: Option<u32>,
    hstack: HStack,
}

/// Lift function `fid` against the read-only literal pool `lits`. Literal nodes the function
/// needs beyond the pool (big integers, floats; leaves only) are returned in order; the
/// `k`-th one is referenced as pool index `lits.len() + k`, so appending them to the pool
/// gives the sequential lifter's pool, and a function lifted against a shorter pool only
/// needs its `ConstLiteral`s at or above `lits.len()` shifted (`program::rebase_literals`).
pub fn lift_function(
    ctx: &ProgCtx,
    lits: &[LitNode],
    fid: FuncId,
) -> Result<(SsaFunction, Vec<LitNode>), CompileError> {
    let fi = ctx.funcs[fid.0 as usize];
    let m = &ctx.prog.modules[fi.module as usize];
    let mc = &ctx.mods[fi.module as usize];
    let mut label_block: Vec<u32> = Vec::new();
    label_block.resize(m.label_count as usize, NONE);
    let mut l = FnLift {
        ctx,
        m,
        mc,
        lits,
        new_lits: Vec::new(),
        lit_base: lits.len() as u32,
        fi,
        lay: Layout {
            nx: 0,
            ny: 0,
            nf: 0,
        },
        bstart: Vec::new(),
        bend: Vec::new(),
        label_block,
        effs: Vec::new(),
        entry_state: Vec::new(),
        live: Vec::new(),
        blocks: Vec::new(),
        val_types: Vec::new(),
        ssa_of: Vec::new(),
        param_regs: Vec::new(),
        regs: Vec::new(),
        cur: None,
        hstack: Vec::new(),
    };
    l.split_blocks()?;
    l.compute_layout();
    l.compute_effects()?;
    l.prune_guard_failures()?;
    l.handler_analysis()?;
    l.liveness();
    l.lift_all()?;
    let blocks = super::verify::compact_and_mark_loops(l.blocks)?;
    let new_lits = l.new_lits;
    let f = SsaFunction {
        id: fid,
        mod_atom: mc.mod_atom,
        fun_atom: fi.fun_atom,
        arity: fi.arity as u16,
        conv: CallConv::Boxed,
        param_types: alloc::vec![ValType::Term; fi.arity as usize],
        ret_types: alloc::vec![ValType::Term],
        blocks,
        val_types: l.val_types,
    };
    Ok((f, new_lits))
}

impl<'a, 'p> FnLift<'a, 'p> {
    fn err(&self, msg: &str, at: usize) -> CompileError {
        lerr_at(msg, &self.m.name, at as u64)
    }

    // ------------------------------------------------------------------ structure

    fn split_blocks(&mut self) -> Result<(), CompileError> {
        let mut i = self.fi.start;
        while i < self.fi.end {
            if self.m.code[i].opcode == OP_LABEL {
                let lab = uval(&self.m.code[i].args[0]) as usize;
                self.label_block[lab] = self.bstart.len() as u32;
                if !self.bstart.is_empty() {
                    let last = self.bend.len() - 1;
                    self.bend[last] = i;
                }
                self.bstart.push(i);
                self.bend.push(self.fi.end);
            } else if self.bstart.is_empty() {
                return Err(self.err("function does not start with a label", i));
            }
            i += 1;
        }
        Ok(())
    }

    fn compute_layout(&mut self) {
        let mut mx: u32 = if self.fi.arity > 3 { self.fi.arity } else { 3 };
        let mut my: u32 = 0;
        let mut mf: u32 = 0;
        let mut i = self.fi.start;
        while i < self.fi.end {
            let ins = &self.m.code[i];
            let mut k = 0;
            while k < ins.args.len() {
                max_reg_in(&ins.args[k], &mut mx, &mut my, &mut mf);
                k += 1;
            }
            let ix = implicit_x(ins);
            if ix > mx {
                mx = ix;
            }
            if ins.opcode == OP_ALLOCATE
                || ins.opcode == OP_ALLOCATE_ZERO
                || ins.opcode == OP_ALLOCATE_HEAP
                || ins.opcode == OP_ALLOCATE_HEAP_ZERO
            {
                let s = uval(&ins.args[0]) as u32;
                if s > my {
                    my = s;
                }
            }
            i += 1;
        }
        let cap = MAX_REG + 2;
        self.lay = Layout {
            nx: if mx > cap { cap } else { mx },
            ny: if my > cap { cap } else { my },
            nf: if mf > cap { cap } else { mf },
        };
    }

    fn rid(&self, a: &BeamArg) -> Option<u32> {
        match a {
            BeamArg::XReg(r) => Some(*r),
            BeamArg::YReg(r) => Some(self.lay.nx + *r),
            BeamArg::FReg(r) => Some(self.lay.nx + self.lay.ny + *r),
            BeamArg::TypedReg { reg, is_y, .. } => {
                if *is_y {
                    Some(self.lay.nx + *reg)
                } else {
                    Some(*reg)
                }
            }
            _ => None,
        }
    }

    fn y_num(&self, a: &BeamArg) -> u32 {
        match a {
            BeamArg::YReg(r) => *r,
            BeamArg::TypedReg { reg, .. } => *reg,
            _ => NONE,
        }
    }

    fn use_arg(&self, e: &mut Eff, a: &BeamArg) {
        if let Some(r) = self.rid(a) {
            e.uses.push(r);
        }
    }

    fn def_arg(&self, e: &mut Eff, a: &BeamArg) {
        if let Some(r) = self.rid(a) {
            e.defs.push(r);
        }
    }

    fn fail_arg(&self, e: &mut Eff, a: &BeamArg) {
        match a {
            BeamArg::Label(0) => e.raises = true,
            BeamArg::Label(l) => e.edges.push(*l),
            _ => {}
        }
    }

    fn uses_x_range(e: &mut Eff, n: u32) {
        let mut i = 0;
        while i < n {
            e.uses.push(i);
            i += 1;
        }
    }

    fn effect_of(&self, idx: usize) -> Result<Eff, CompileError> {
        let ins = &self.m.code[idx];
        let a = &ins.args;
        let mut e = Eff::new();
        match ins.opcode {
            OP_LABEL
            | OP_LINE
            | OP_EXECUTABLE_LINE
            | OP_DEBUG_LINE
            | OP_ON_LOAD
            | OP_FCLEARERROR
            | OP_FCHECKERROR
            | OP_TEST_HEAP
            | OP_REMOVE_MESSAGE
            | OP_TIMEOUT
            | OP_RECV_MARKER_RESERVE => {
                if ins.opcode == OP_RECV_MARKER_RESERVE {
                    self.def_arg(&mut e, &a[0]);
                }
            }
            OP_NIF_START => {
                // The loaded-NIF path passes the stub's arguments on (`lift_nif_start`).
                if (self.fi.arity as usize) < abi::CTX_X_MAX_ARGS {
                    Self::uses_x_range(&mut e, self.fi.arity);
                }
            }
            OP_FUNC_INFO | OP_IF_END => {
                e.terminator = true;
                e.raises = ins.opcode == OP_IF_END;
            }
            OP_CALL | OP_CALL_EXT | OP_APPLY | OP_CALL_FUN => {
                let n = implicit_x(ins);
                Self::uses_x_range(&mut e, n);
                e.kill_x = true;
                e.defs.push(0);
                e.raises = true;
            }
            OP_CALL_FUN2 => {
                Self::uses_x_range(&mut e, uval(&a[1]) as u32);
                self.use_arg(&mut e, &a[2]);
                e.kill_x = true;
                e.defs.push(0);
                e.raises = true;
            }
            OP_CALL_LAST | OP_CALL_ONLY | OP_CALL_EXT_LAST | OP_CALL_EXT_ONLY | OP_APPLY_LAST => {
                let n = implicit_x(ins);
                Self::uses_x_range(&mut e, n);
                e.terminator = true;
            }
            OP_BIF0 => self.def_arg(&mut e, &a[1]),
            OP_BIF1 | OP_BIF2 | OP_BIF3 | OP_GC_BIF1 | OP_GC_BIF2 | OP_GC_BIF3 => {
                self.fail_arg(&mut e, &a[0]);
                let start = match ins.opcode {
                    OP_GC_BIF1 | OP_GC_BIF2 | OP_GC_BIF3 => 3,
                    _ => 2,
                };
                e.bif_type = self.bif_operand_type(&a[start - 1], &a[start..a.len() - 1]);
                let mut k = start;
                while k + 1 < a.len() {
                    self.use_arg(&mut e, &a[k]);
                    k += 1;
                }
                self.def_arg(&mut e, &a[a.len() - 1]);
            }
            OP_ALLOCATE | OP_ALLOCATE_HEAP | OP_ALLOCATE_ZERO | OP_ALLOCATE_HEAP_ZERO => {
                e.kill_y = true;
                if ins.opcode == OP_ALLOCATE_ZERO || ins.opcode == OP_ALLOCATE_HEAP_ZERO {
                    let n = uval(&a[0]) as u32;
                    let mut y = 0;
                    while y < n {
                        e.defs.push(self.lay.nx + y);
                        y += 1;
                    }
                }
            }
            OP_INIT => self.def_arg(&mut e, &a[0]),
            OP_INIT_YREGS => {
                let l = list_of(&a[0]);
                let mut k = 0;
                while k < l.len() {
                    self.def_arg(&mut e, &l[k]);
                    k += 1;
                }
            }
            OP_DEALLOCATE => e.kill_y = true,
            OP_TRIM => e.trim = uval(&a[0]) as u32,
            OP_RETURN => {
                e.uses.push(0);
                e.terminator = true;
            }
            OP_SEND => {
                e.uses.push(0);
                e.uses.push(1);
                e.kill_x = true;
                e.defs.push(0);
                e.raises = true;
            }
            OP_LOOP_REC => {
                e.edges.push(label_of(&a[0]));
                self.def_arg(&mut e, &a[1]);
            }
            OP_LOOP_REC_END | OP_WAIT | OP_JUMP => {
                e.edges.push(label_of(&a[0]));
                e.terminator = true;
            }
            OP_WAIT_TIMEOUT => {
                e.edges.push(label_of(&a[0]));
                self.use_arg(&mut e, &a[1]);
                // An invalid timeout raises `error:timeout_value` (PrimOp::CheckTimeout).
                e.raises = true;
            }
            OP_IS_LT
            | OP_IS_GE
            | OP_IS_EQ
            | OP_IS_NE
            | OP_IS_EQ_EXACT
            | OP_IS_NE_EXACT
            | OP_IS_INTEGER
            | OP_IS_FLOAT
            | OP_IS_NUMBER
            | OP_IS_ATOM
            | OP_IS_PID
            | OP_IS_REFERENCE
            | OP_IS_PORT
            | OP_IS_NIL
            | OP_IS_BINARY
            | OP_IS_LIST
            | OP_IS_NONEMPTY_LIST
            | OP_IS_TUPLE
            | OP_TEST_ARITY
            | OP_IS_FUNCTION
            | OP_IS_BOOLEAN
            | OP_IS_FUNCTION2
            | OP_IS_BITSTR
            | OP_IS_MAP
            | OP_IS_TAGGED_TUPLE
            | OP_IS_ANY_NATIVE_RECORD
            | OP_IS_NATIVE_RECORD
            | OP_IS_RECORD_ACCESSIBLE
            | OP_BS_TEST_TAIL2
            | OP_BS_TEST_UNIT
            | OP_BS_MATCH_STRING => {
                e.edges.push(label_of(&a[0]));
                let mut k = 1;
                while k < a.len() {
                    self.use_arg(&mut e, &a[k]);
                    k += 1;
                }
            }
            OP_HAS_MAP_FIELDS => {
                e.edges.push(label_of(&a[0]));
                self.use_arg(&mut e, &a[1]);
                let l = list_of(&a[2]);
                let mut k = 0;
                while k < l.len() {
                    self.use_arg(&mut e, &l[k]);
                    k += 1;
                }
            }
            OP_SELECT_VAL | OP_SELECT_TUPLE_ARITY => {
                self.use_arg(&mut e, &a[0]);
                e.edges.push(label_of(&a[1]));
                let l = list_of(&a[2]);
                let mut k = 1;
                while k < l.len() {
                    e.edges.push(label_of(&l[k]));
                    k += 2;
                }
                e.terminator = true;
            }
            OP_CATCH | OP_TRY => {
                let y = self.y_num(&a[0]);
                self.def_arg(&mut e, &a[0]);
                e.push = Some((y, label_of(&a[1]), ins.opcode == OP_CATCH));
            }
            OP_CATCH_END | OP_TRY_END => {
                if let Some(r) = self.rid(&a[0]) {
                    e.kills.push(r);
                }
                e.pop = Some(self.y_num(&a[0]));
            }
            OP_TRY_CASE => {
                if let Some(r) = self.rid(&a[0]) {
                    e.kills.push(r);
                }
                e.pop = Some(self.y_num(&a[0]));
                e.kill_x = true;
                e.defs.push(0);
                e.defs.push(1);
                e.defs.push(2);
            }
            OP_MOVE | OP_GET_HD | OP_GET_TL => {
                self.use_arg(&mut e, &a[0]);
                self.def_arg(&mut e, &a[1]);
            }
            OP_GET_LIST => {
                self.use_arg(&mut e, &a[0]);
                self.def_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[2]);
            }
            OP_GET_TUPLE_ELEMENT => {
                self.use_arg(&mut e, &a[0]);
                self.def_arg(&mut e, &a[2]);
            }
            OP_SET_TUPLE_ELEMENT => {
                self.use_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[1]);
            }
            OP_PUT_LIST => {
                self.use_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[2]);
            }
            OP_PUT_TUPLE2 => {
                let l = list_of(&a[1]);
                let mut k = 0;
                while k < l.len() {
                    self.use_arg(&mut e, &l[k]);
                    k += 1;
                }
                self.def_arg(&mut e, &a[0]);
            }
            OP_BADMATCH | OP_CASE_END | OP_TRY_CASE_END | OP_BADRECORD => {
                self.use_arg(&mut e, &a[0]);
                e.raises = true;
                e.terminator = true;
            }
            OP_MAKE_FUN3 => {
                let l = list_of(&a[2]);
                let mut k = 0;
                while k < l.len() {
                    self.use_arg(&mut e, &l[k]);
                    k += 1;
                }
                self.def_arg(&mut e, &a[1]);
            }
            OP_FMOVE => {
                self.use_arg(&mut e, &a[0]);
                self.def_arg(&mut e, &a[1]);
            }
            OP_FCONV => {
                self.use_arg(&mut e, &a[0]);
                self.def_arg(&mut e, &a[1]);
                e.raises = true;
            }
            OP_FADD | OP_FSUB | OP_FMUL | OP_FDIV => {
                self.use_arg(&mut e, &a[1]);
                self.use_arg(&mut e, &a[2]);
                self.def_arg(&mut e, &a[3]);
                e.raises = true;
            }
            OP_FNEGATE => {
                self.use_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[2]);
                e.raises = true;
            }
            OP_RAISE => {
                self.use_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                e.raises = true;
                e.terminator = true;
            }
            OP_RAW_RAISE => {
                Self::uses_x_range(&mut e, 3);
                e.defs.push(0);
                e.raises = true;
            }
            OP_BUILD_STACKTRACE | OP_BS_INIT_WRITABLE => {
                e.uses.push(0);
                e.kill_x = true;
                e.defs.push(0);
            }
            OP_SWAP => {
                self.use_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[0]);
                self.def_arg(&mut e, &a[1]);
            }
            OP_RECV_MARKER_BIND => {
                self.use_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
            }
            OP_RECV_MARKER_USE | OP_RECV_MARKER_CLEAR => self.use_arg(&mut e, &a[0]),
            OP_BS_START_MATCH3 => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[3]);
            }
            OP_BS_START_MATCH4 => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[2]);
                self.def_arg(&mut e, &a[3]);
            }
            OP_BS_GET_POSITION | OP_BS_GET_TAIL => {
                self.use_arg(&mut e, &a[0]);
                self.def_arg(&mut e, &a[1]);
            }
            OP_BS_SET_POSITION => {
                self.use_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
            }
            OP_BS_GET_INTEGER2 | OP_BS_GET_FLOAT2 | OP_BS_GET_BINARY2 => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.use_arg(&mut e, &a[3]);
                self.def_arg(&mut e, &a[6]);
            }
            OP_BS_SKIP_BITS2 => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.use_arg(&mut e, &a[2]);
            }
            OP_BS_GET_UTF8 | OP_BS_GET_UTF16 | OP_BS_GET_UTF32 => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[4]);
            }
            OP_BS_SKIP_UTF8 | OP_BS_SKIP_UTF16 | OP_BS_SKIP_UTF32 => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
            }
            OP_BS_MATCH => {
                e.edges.push(label_of(&a[0]));
                self.use_arg(&mut e, &a[1]);
                let l = list_of(&a[2]);
                let mut k = 0;
                while k < l.len() {
                    let n = self.bs_cmd_len(&l[k], idx)?;
                    if k + n >= l.len() {
                        return Err(self.err("truncated bs_match command", idx));
                    }
                    // The destination register is always the last operand of a defining command.
                    if self.bs_cmd_defines(&l[k]) {
                        self.def_arg(&mut e, &l[k + n]);
                    }
                    k += n + 1;
                }
            }
            OP_BS_CREATE_BIN => {
                self.fail_arg(&mut e, &a[0]);
                let l = list_of(&a[5]);
                let mut k = 0;
                while k + 5 < l.len() {
                    self.use_arg(&mut e, &l[k + 4]);
                    self.use_arg(&mut e, &l[k + 5]);
                    k += 6;
                }
                self.def_arg(&mut e, &a[4]);
            }
            OP_PUT_MAP_ASSOC | OP_PUT_MAP_EXACT => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                let l = list_of(&a[4]);
                let mut k = 0;
                while k < l.len() {
                    self.use_arg(&mut e, &l[k]);
                    k += 1;
                }
                self.def_arg(&mut e, &a[2]);
            }
            OP_GET_MAP_ELEMENTS => {
                e.edges.push(label_of(&a[0]));
                self.use_arg(&mut e, &a[1]);
                let l = list_of(&a[2]);
                let mut k = 0;
                while k + 1 < l.len() {
                    self.use_arg(&mut e, &l[k]);
                    self.def_arg(&mut e, &l[k + 1]);
                    k += 2;
                }
            }
            OP_GET_RECORD_ELEMENTS => {
                e.edges.push(label_of(&a[0]));
                self.use_arg(&mut e, &a[1]);
                let l = list_of(&a[2]);
                let mut k = 0;
                while k + 1 < l.len() {
                    self.def_arg(&mut e, &l[k + 1]);
                    k += 2;
                }
            }
            OP_PUT_RECORD => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[2]);
                let l = list_of(&a[5]);
                let mut k = 0;
                while k + 1 < l.len() {
                    self.use_arg(&mut e, &l[k + 1]);
                    k += 2;
                }
                self.def_arg(&mut e, &a[3]);
            }
            OP_UPDATE_RECORD => {
                self.use_arg(&mut e, &a[2]);
                let l = list_of(&a[4]);
                let mut k = 0;
                while k + 1 < l.len() {
                    self.use_arg(&mut e, &l[k + 1]);
                    k += 2;
                }
                self.def_arg(&mut e, &a[3]);
            }
            OP_GET_RECORD_FIELD => {
                self.fail_arg(&mut e, &a[0]);
                self.use_arg(&mut e, &a[1]);
                self.def_arg(&mut e, &a[4]);
            }
            _ => {
                let mut s = alloc::string::String::from("unsupported opcode ");
                s.push_str(OPCODES[ins.opcode as usize].name);
                return Err(self.err(&s, idx));
            }
        }
        Ok(e)
    }

    fn atom_name(&self, a: &BeamArg) -> &str {
        match a {
            BeamArg::Atom(i) => &self.m.atoms[*i as usize],
            _ => "",
        }
    }

    /// Number of operands following a `bs_match` command atom.
    fn bs_cmd_len(&self, a: &BeamArg, at: usize) -> Result<usize, CompileError> {
        let name = self.atom_name(a);
        if name == "ensure_at_least" {
            Ok(2)
        } else if name == "ensure_exactly" || name == "skip" {
            Ok(1)
        } else if name == "integer" || name == "binary" {
            Ok(5)
        } else if name == "get_tail" || name == "=:=" {
            Ok(3)
        } else {
            Err(self.err("unknown bs_match command", at))
        }
    }

    fn bs_cmd_defines(&self, a: &BeamArg) -> bool {
        let name = self.atom_name(a);
        name == "integer" || name == "binary" || name == "get_tail"
    }

    fn compute_effects(&mut self) -> Result<(), CompileError> {
        let mut i = self.fi.start;
        while i < self.fi.end {
            let e = self.effect_of(i)?;
            self.effs.push(e);
            i += 1;
        }
        Ok(())
    }

    fn eff(&self, idx: usize) -> &Eff {
        &self.effs[idx - self.fi.start]
    }

    // ------------------------------------------------------------------ register type facts

    fn bif_operand_type(&self, import: &BeamArg, args: &[BeamArg]) -> Option<(u32, u16)> {
        let b = self.m.imports.get(uval(import) as usize)?;
        if self.m.atoms[b.mod_atom as usize] != "erlang" {
            return None;
        }
        // These BIFs succeed on every value of the required input type.
        let (arg, ty) = match (self.m.atoms[b.fun_atom as usize].as_str(), args) {
            ("is_map_key", [_, arg]) | ("map_size", [arg]) => (arg, TY_MAP),
            ("tuple_size", [arg]) => (arg, TY_TUPLE),
            ("hd" | "tl", [arg]) => (arg, TY_CONS),
            ("bit_size" | "byte_size", [arg]) => (arg, TY_BITSTR),
            ("round" | "trunc" | "ceil" | "floor", [arg]) => (arg, TY_NUMBER),
            ("bnot", [arg]) => (arg, TY_INT),
            _ => return None,
        };
        Some((self.rid(arg)?, ty))
    }

    fn forget_writes(e: &Eff, types: &mut [u16]) {
        let mut k = 0;
        while k < e.kills.len() {
            types[e.kills[k] as usize] = 0;
            k += 1;
        }
        k = 0;
        while k < e.defs.len() {
            types[e.defs[k] as usize] = 0;
            k += 1;
        }
    }

    /// Transfer facts along normal fall-through, including a successful type test.
    fn transfer_types(&self, idx: usize, e: &Eff, types: &mut [u16]) {
        let ins = &self.m.code[idx];
        let nx = self.lay.nx as usize;
        let ny = self.lay.ny as usize;
        let moved = if ins.opcode == OP_MOVE {
            match self.rid(&ins.args[0]) {
                Some(r) => types[r as usize],
                None => 0,
            }
        } else {
            0
        };

        if e.kill_x {
            let mut x = 0;
            while x < nx {
                types[x] = 0;
                x += 1;
            }
        }
        if e.kill_y || e.trim > 0 {
            let trim = e.trim as usize;
            let mut y = 0;
            while y < ny {
                types[nx + y] = if !e.kill_y && y + trim < ny {
                    types[nx + y + trim]
                } else {
                    0
                };
                y += 1;
            }
        }
        Self::forget_writes(e, types);
        if ins.opcode == OP_MOVE {
            if let Some(dst) = self.rid(&ins.args[1]) {
                types[dst as usize] = moved;
            }
        }

        let tested = match ins.opcode {
            OP_IS_MAP => TY_MAP,
            OP_IS_TUPLE => TY_TUPLE,
            OP_IS_NONEMPTY_LIST => TY_CONS,
            OP_IS_LIST => TY_LIST,
            OP_IS_BINARY => TY_BINARY,
            OP_IS_BITSTR => TY_BITSTR,
            OP_IS_INTEGER => TY_INT,
            OP_IS_FLOAT => TY_FLOAT,
            OP_IS_NUMBER => TY_NUMBER,
            OP_IS_ATOM => TY_ATOM,
            _ => 0,
        };
        if tested != 0 {
            if let Some(r) = self.rid(&ins.args[1]) {
                types[r as usize] |= tested;
            }
        }
    }

    fn merge_types(
        entry: &mut Option<Vec<u16>>,
        incoming: &[u16],
        work: &mut Vec<usize>,
        block: usize,
    ) {
        match entry {
            Some(old) => {
                let mut changed = false;
                let mut r = 0;
                while r < old.len() {
                    let both = old[r] & incoming[r];
                    changed |= both != old[r];
                    old[r] = both;
                    r += 1;
                }
                if changed {
                    work.push(block);
                }
            }
            None => {
                *entry = Some(incoming.to_vec());
                work.push(block);
            }
        }
    }

    /// Forward must-analysis over register types. After a block is first reached,
    /// its entry can only lose facts. An edge initially ruled out can become
    /// reachable when a join loses a fact, so prune the effects after convergence.
    fn prune_guard_failures(&mut self) -> Result<(), CompileError> {
        let mut g = 0;
        while g < self.effs.len() && self.effs[g].bif_type.is_none() {
            g += 1;
        }
        if g == self.effs.len() {
            return Ok(());
        }
        let unknown = alloc::vec![0; self.lay.total() as usize];
        let mut entries = alloc::vec![None; self.bstart.len()];
        let mut work = Vec::new();
        let entry_instruction = self.fi.info_idx + 1;
        let entry_label = uval(&self.m.code[entry_instruction].args[0]) as u32;
        let entry = self.block_of_label(entry_label, entry_instruction)?;
        Self::merge_types(&mut entries[0], &unknown, &mut work, 0);
        Self::merge_types(&mut entries[entry], &unknown, &mut work, entry);
        let mut wi = 0;
        while wi < work.len() {
            let b = work[wi];
            wi += 1;
            self.propagate_types(b, &unknown, &mut entries, &mut work)?;
        }
        let mut i = 0;
        while i < self.effs.len() {
            let e = &mut self.effs[i];
            if e.bif_total {
                e.raises = false;
                e.edges = Vec::new();
            }
            i += 1;
        }
        Ok(())
    }

    fn propagate_types(
        &mut self,
        b: usize,
        unknown: &[u16],
        entries: &mut [Option<Vec<u16>>],
        work: &mut Vec<usize>,
    ) -> Result<(), CompileError> {
        let mut types = entries[b].as_ref().unwrap().clone();
        let mut i = self.bstart[b];
        let mut fallthrough = true;
        while i < self.bend[b] && fallthrough {
            let ei = i - self.fi.start;
            let e = &self.effs[ei];
            let total = match e.bif_type {
                Some((r, ty)) => types[r as usize] & ty == ty,
                None => false,
            };
            let mut failure = Vec::new();
            let branch_types = if !total
                && !e.edges.is_empty()
                && (!e.defs.is_empty() || !e.kills.is_empty())
            {
                // Some instructions can write destinations before failing.
                failure.extend_from_slice(&types);
                Self::forget_writes(e, &mut failure);
                &failure
            } else {
                &types
            };
            let mut k = 0;
            while k < e.edges.len() {
                let target = self.block_of_label(e.edges[k], i)?;
                if !total {
                    Self::merge_types(&mut entries[target], branch_types, work, target);
                }
                k += 1;
            }
            if let Some((_, lab, _)) = e.push {
                let target = self.block_of_label(lab, i)?;
                // The handler may be entered from any instruction in the try body.
                Self::merge_types(&mut entries[target], unknown, work, target);
            }
            fallthrough = !e.terminator;
            self.transfer_types(i, e, &mut types);
            self.effs[ei].bif_total = total;
            i += 1;
        }
        if fallthrough && b + 1 < entries.len() {
            Self::merge_types(&mut entries[b + 1], &types, work, b + 1);
        }
        Ok(())
    }

    fn block_of_label(&self, lab: u32, at: usize) -> Result<usize, CompileError> {
        if lab == 0
            || lab as usize >= self.label_block.len()
            || self.label_block[lab as usize] == NONE
        {
            return Err(self.err("jump to a label outside the function", at));
        }
        Ok(self.label_block[lab as usize] as usize)
    }

    // ------------------------------------------------------------------ handler stack

    fn apply_stack(st: &mut HStack, e: &Eff) -> bool {
        if let Some(p) = e.push {
            st.push(p);
        }
        if let Some(y) = e.pop {
            // The popped handler must be the innermost one.
            if st.is_empty() || st[st.len() - 1].0 != y {
                return false;
            }
            let n = st.len() - 1;
            let mut out: HStack = Vec::with_capacity(n);
            let mut k = 0;
            while k < n {
                out.push(st[k]);
                k += 1;
            }
            *st = out;
        }
        if e.trim > 0 {
            let mut k = 0;
            while k < st.len() {
                if st[k].0 < e.trim {
                    return false;
                }
                st[k].0 -= e.trim;
                k += 1;
            }
        }
        true
    }

    fn propagate(
        &mut self,
        work: &mut Vec<u32>,
        b: usize,
        st: &HStack,
        at: usize,
    ) -> Result<(), CompileError> {
        match &self.entry_state[b] {
            None => {
                self.entry_state[b] = Some(st.clone());
                work.push(b as u32);
                Ok(())
            }
            Some(old) => {
                if old != st {
                    Err(self.err("inconsistent exception handler state at label", at))
                } else {
                    Ok(())
                }
            }
        }
    }

    fn handler_analysis(&mut self) -> Result<(), CompileError> {
        let nb = self.bstart.len();
        self.entry_state.resize(nb, None);
        let mut work: Vec<u32> = Vec::new();
        let empty: HStack = Vec::new();
        self.propagate(&mut work, 0, &empty, self.fi.start)?;
        let entry_b = self.block_of_label(
            uval(&self.m.code[self.fi.info_idx + 1].args[0]) as u32,
            self.fi.info_idx,
        )?;
        self.propagate(&mut work, entry_b, &empty, self.fi.info_idx)?;
        let mut wi = 0;
        while wi < work.len() {
            let b = work[wi] as usize;
            wi += 1;
            self.handler_block(&mut work, b)?;
        }
        Ok(())
    }

    fn propagate_edges(
        &mut self,
        work: &mut Vec<u32>,
        edges: &[u32],
        st: &HStack,
        at: usize,
    ) -> Result<(), CompileError> {
        let mut k = 0;
        while k < edges.len() {
            let t = self.block_of_label(edges[k], at)?;
            self.propagate(work, t, st, at)?;
            k += 1;
        }
        Ok(())
    }

    fn handler_block(&mut self, work: &mut Vec<u32>, b: usize) -> Result<(), CompileError> {
        let mut st = match &self.entry_state[b] {
            Some(s) => s.clone(),
            None => return Ok(()),
        };
        let mut i = self.bstart[b];
        let mut live = true;
        while i < self.bend[b] && live {
            let e = self.eff(i).clone();
            if !Self::apply_stack(&mut st, &e) {
                return Err(self.err("unbalanced try/catch handler stack", i));
            }
            self.propagate_edges(work, &e.edges, &st, i)?;
            if let Some((_, lab, _)) = e.push {
                let t = self.block_of_label(lab, i)?;
                self.propagate(work, t, &st, i)?;
            }
            if e.terminator {
                live = false;
            }
            i += 1;
        }
        if live && b + 1 < self.bstart.len() {
            let at = self.bend[b];
            self.propagate(work, b + 1, &st, at)?;
        }
        Ok(())
    }

    /// Innermost handler `(label, is_catch)` before each instruction of block `b`.
    fn block_handler_tops(&self, b: usize) -> Vec<(u32, bool)> {
        let mut tops = Vec::with_capacity(self.bend[b] - self.bstart[b]);
        let mut st = match &self.entry_state[b] {
            Some(s) => s.clone(),
            None => Vec::new(),
        };
        let mut i = self.bstart[b];
        while i < self.bend[b] {
            if st.is_empty() {
                tops.push((0, false));
            } else {
                let t = st[st.len() - 1];
                tops.push((t.1, t.2));
            }
            let e = self.eff(i);
            if !Self::apply_stack(&mut st, e) {
                st = Vec::new();
            }
            i += 1;
        }
        tops
    }

    // ------------------------------------------------------------------ liveness

    fn live_in(&self, b: usize) -> &[u64] {
        let w = self.lay.words();
        &self.live[b * w..(b + 1) * w]
    }

    fn or_into(dst: &mut [u64], src: &[u64]) {
        let mut k = 0;
        while k < dst.len() {
            dst[k] |= src[k];
            k += 1;
        }
    }

    fn set_bit(v: &mut [u64], r: u32, on: bool) {
        let w = (r / 64) as usize;
        if w >= v.len() {
            return;
        }
        let mask = 1u64 << (r % 64);
        if on {
            v[w] |= mask;
        } else {
            v[w] &= !mask;
        }
    }

    fn get_bit(v: &[u64], r: u32) -> bool {
        let w = (r / 64) as usize;
        w < v.len() && (v[w] >> (r % 64)) & 1 == 1
    }

    /// Registers needed on an exception edge into handler `lab`.
    fn handler_need(&self, lab: u32, is_catch: bool, out: &mut [u64]) {
        if lab == 0
            || lab as usize >= self.label_block.len()
            || self.label_block[lab as usize] == NONE
        {
            return;
        }
        let hb = self.label_block[lab as usize] as usize;
        let src = self.live_in(hb);
        let mut k = 0;
        while k < out.len() {
            out[k] |= src[k];
            k += 1;
        }
        if is_catch && !out.is_empty() {
            // x0 is produced by `CatchValue` on the exception edge.
            out[0] &= !1u64;
        }
    }

    fn block_live_in(&self, b: usize) -> Vec<u64> {
        let w = self.lay.words();
        let mut live: Vec<u64> = Vec::new();
        live.resize(w, 0);
        if b + 1 < self.bstart.len() {
            live.copy_from_slice(self.live_in(b + 1));
        }
        let tops = self.block_handler_tops(b);
        let mut i = self.bend[b];
        while i > self.bstart[b] {
            i -= 1;
            let e = self.eff(i);
            let mut before: Vec<u64> = Vec::new();
            before.resize(w, 0);
            if !e.terminator {
                before.copy_from_slice(&live);
                // remove defs/kills
                let mut k = 0;
                while k < e.defs.len() {
                    Self::set_bit(&mut before, e.defs[k], false);
                    k += 1;
                }
                k = 0;
                while k < e.kills.len() {
                    Self::set_bit(&mut before, e.kills[k], false);
                    k += 1;
                }
                if e.kill_x {
                    let mut r = 0;
                    while r < self.lay.nx {
                        Self::set_bit(&mut before, r, false);
                        r += 1;
                    }
                }
                if e.kill_y || e.trim > 0 {
                    let mut renamed: Vec<u64> = Vec::new();
                    renamed.resize(w, 0);
                    let mut y = 0;
                    while y < self.lay.ny {
                        let r = self.lay.nx + y;
                        if e.trim > 0
                            && Self::get_bit(&before, r)
                            && y.saturating_add(e.trim) < self.lay.ny
                        {
                            Self::set_bit(&mut renamed, self.lay.nx + y + e.trim, true);
                        }
                        Self::set_bit(&mut before, r, false);
                        y += 1;
                    }
                    Self::or_into(&mut before, &renamed);
                }
            }
            let mut k = 0;
            while k < e.edges.len() {
                let lab = e.edges[k];
                if lab != 0
                    && (lab as usize) < self.label_block.len()
                    && self.label_block[lab as usize] != NONE
                {
                    Self::or_into(
                        &mut before,
                        self.live_in(self.label_block[lab as usize] as usize),
                    );
                }
                k += 1;
            }
            let top = tops[i - self.bstart[b]];
            if e.raises && top.0 != 0 {
                let mut need: Vec<u64> = Vec::new();
                need.resize(w, 0);
                self.handler_need(top.0, top.1, &mut need);
                Self::or_into(&mut before, &need);
            }
            k = 0;
            while k < e.uses.len() {
                Self::set_bit(&mut before, e.uses[k], true);
                k += 1;
            }
            live = before;
        }
        live
    }

    fn liveness(&mut self) {
        let w = self.lay.words();
        let nb = self.bstart.len();
        self.live.resize(nb * w, 0);
        let mut changed = true;
        while changed {
            changed = false;
            let mut b = nb;
            while b > 0 {
                b -= 1;
                if self.entry_state[b].is_some() {
                    let li = self.block_live_in(b);
                    let mut k = 0;
                    while k < w {
                        if self.live[b * w + k] != li[k] {
                            self.live[b * w + k] = li[k];
                            changed = true;
                        }
                        k += 1;
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------------ SSA building

    fn new_val(&mut self, t: ValType) -> ValId {
        self.val_types.push(t);
        ValId((self.val_types.len() - 1) as u32)
    }

    fn new_block(&mut self) -> u32 {
        let id = self.blocks.len() as u32;
        self.blocks.push(SsaBlock {
            id: BlockId(id),
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::Unreachable,
        });
        id
    }

    fn emit(&mut self, ins: SsaInstr) {
        if let Some(c) = self.cur {
            self.blocks[c as usize].instrs.push(ins);
        }
    }

    fn emit_in(&mut self, b: u32, ins: SsaInstr) {
        self.blocks[b as usize].instrs.push(ins);
    }

    fn terminate(&mut self, t: SsaTerm) {
        terminate_block(&mut self.blocks, &mut self.cur, t);
    }

    fn reg_val(&self, r: u32, at: usize) -> Result<ValId, CompileError> {
        read_register(&self.regs, r).map_err(|error| self.register_error(error, at))
    }

    fn register_error(&self, error: RegisterReadError, at: usize) -> CompileError {
        let message = match error {
            RegisterReadError::OutOfRange => "register outside the function's register file",
            RegisterReadError::Undefined => "read of undefined register",
        };
        self.err(message, at)
    }

    fn lit_root(&self, i: u32) -> u32 {
        self.mc.lit_map[i as usize]
    }

    fn push_lit(&mut self, n: LitNode) -> u32 {
        self.new_lits.push(n);
        self.lit_base + (self.new_lits.len() - 1) as u32
    }

    /// Pool node `i` (a module literal, or one this function added).
    fn lit(&self, i: u32) -> &LitNode {
        let k = i as usize;
        if k < self.lits.len() {
            &self.lits[k]
        } else {
            &self.new_lits[k - self.lit_base as usize]
        }
    }

    fn emit_constant(&mut self, constant: TermConstant) -> ValId {
        let d = self.new_val(ValType::Term);
        self.emit(constant_instr(d, constant));
        d
    }

    fn const_small(&mut self, v: i64) -> ValId {
        if small_fits(v) {
            self.emit_constant(TermConstant::Small(v))
        } else {
            let lit = self.push_lit(int_node(v));
            self.emit_constant(TermConstant::Literal(lit))
        }
    }

    fn const_atom_g(&mut self, g: u32) -> ValId {
        self.emit_constant(TermConstant::Atom(g))
    }

    /// Read a source operand as a `Term` value.
    fn read(&mut self, a: &BeamArg, at: usize) -> Result<ValId, CompileError> {
        if let Some(r) = self.rid(a) {
            return self.reg_val(r, at);
        }
        match a {
            BeamArg::Atom(i) => {
                let g = self.mc.atom_map[*i as usize];
                Ok(self.const_atom_g(g))
            }
            BeamArg::Nil => Ok(self.emit_constant(TermConstant::Nil)),
            BeamArg::LiteralInt(v) => Ok(self.const_small(*v)),
            BeamArg::Char(c) => Ok(self.const_small(*c as i64)),
            BeamArg::Unsigned(v) => {
                if *v > i64::MAX as u64 {
                    return Err(self.err("unsigned operand too large", at));
                }
                Ok(self.const_small(*v as i64))
            }
            BeamArg::BigInt(bytes) => {
                let lit = self.push_lit(bigint_node(bytes));
                Ok(self.emit_constant(TermConstant::Literal(lit)))
            }
            BeamArg::LiteralRef(i) => {
                let lit = self.lit_root(*i);
                Ok(self.emit_constant(TermConstant::Literal(lit)))
            }
            BeamArg::FloatBits(b) => {
                let lit = self.push_lit(LitNode::FloatBits(*b));
                Ok(self.emit_constant(TermConstant::Literal(lit)))
            }
            _ => Err(self.err("operand is not a readable source", at)),
        }
    }

    /// Read an operand as an unboxed float (`F64`).
    fn read_f(&mut self, a: &BeamArg, at: usize) -> Result<ValId, CompileError> {
        if let BeamArg::FReg(_) = a {
            let r = match self.rid(a) {
                Some(r) => r,
                None => return Err(self.err("bad float register", at)),
            };
            return self.reg_val(r, at);
        }
        let bits = match a {
            BeamArg::FloatBits(b) => Some(*b),
            BeamArg::LiteralRef(i) => match *self.lit(self.lit_root(*i)) {
                LitNode::FloatBits(b) => Some(b),
                _ => None,
            },
            _ => None,
        };
        match bits {
            Some(b) => {
                let d = self.new_val(ValType::F64);
                self.emit(SsaInstr::ConstFloatBits { dst: d, bits: b });
                Ok(d)
            }
            None => {
                let t = self.read(a, at)?;
                Ok(self.prim1(PrimOp::FloatUnbox, alloc::vec![t], ValType::F64, None))
            }
        }
    }

    fn write(&mut self, a: &BeamArg, v: ValId, at: usize) -> Result<(), CompileError> {
        match self.rid(a) {
            Some(r) => {
                write_register(&mut self.regs, r, v);
                Ok(())
            }
            None => Err(self.err("destination is not a register", at)),
        }
    }

    fn prim1(&mut self, op: PrimOp, args: Vec<ValId>, t: ValType, fail: Option<BlockId>) -> ValId {
        let d = self.new_val(t);
        self.emit(result_primitive(d, op, args, fail));
        d
    }

    fn prim0(&mut self, op: PrimOp, args: Vec<ValId>, fail: Option<BlockId>) {
        self.emit(effect_primitive(op, args, fail));
    }

    fn clobber_x(&mut self) {
        let mut r = 0;
        while r < self.lay.nx {
            self.regs[r as usize] = None;
            r += 1;
        }
    }

    fn kill_y(&mut self) {
        let mut y = 0;
        while y < self.lay.ny {
            self.regs[(self.lay.nx + y) as usize] = None;
            y += 1;
        }
    }

    /// Arguments for an edge into BEAM block `b` (`x0` optionally replaced).
    fn edge_args(
        &self,
        b: usize,
        x0: Option<ValId>,
        at: usize,
    ) -> Result<Vec<ValId>, CompileError> {
        match collect_edge_args(&self.regs, &self.param_regs[b], x0) {
            Some(args) => Ok(args),
            None => Err(self.err("register undefined on edge to label", at)),
        }
    }

    fn target(&self, lab: u32, at: usize) -> Result<(BlockId, Vec<ValId>), CompileError> {
        let b = self.block_of_label(lab, at)?;
        if self.ssa_of[b] == NONE {
            return Err(self.err("edge to unreachable block", at));
        }
        Ok((BlockId(self.ssa_of[b]), self.edge_args(b, None, at)?))
    }

    /// Zero-parameter trampoline block that jumps to `lab` with the current registers.
    fn trampoline(&mut self, lab: u32, at: usize) -> Result<BlockId, CompileError> {
        let (tb, args) = self.target(lab, at)?;
        let t = self.new_block();
        self.blocks[t as usize].term = SsaTerm::Jump { target: tb, args };
        Ok(BlockId(t))
    }

    /// Exception edge to the innermost active handler (`None` = propagate to the caller).
    fn exc_edge(&mut self, at: usize) -> Result<Option<BlockId>, CompileError> {
        if self.hstack.is_empty() {
            return Ok(None);
        }
        let (_, lab, is_catch) = self.hstack[self.hstack.len() - 1];
        if !is_catch {
            return Ok(Some(self.trampoline(lab, at)?));
        }
        let b = self.block_of_label(lab, at)?;
        if self.ssa_of[b] == NONE {
            return Err(self.err("catch handler unreachable", at));
        }
        let t = self.new_block();
        let v = self.new_val(ValType::Term);
        self.emit_in(
            t,
            SsaInstr::Prim {
                dsts: alloc::vec![v],
                op: PrimOp::CatchValue,
                args: Vec::new(),
                fail: None,
            },
        );
        let args = self.edge_args(b, Some(v), at)?;
        self.blocks[t as usize].term = SsaTerm::Jump {
            target: BlockId(self.ssa_of[b]),
            args,
        };
        Ok(Some(BlockId(t)))
    }

    fn fail_edge(&mut self, a: &BeamArg, at: usize) -> Result<Option<BlockId>, CompileError> {
        match a {
            BeamArg::Label(0) => self.exc_edge(at),
            BeamArg::Label(l) => Ok(Some(self.trampoline(*l, at)?)),
            _ => self.exc_edge(at),
        }
    }

    /// Branch on `cond`: fall through into a fresh block when true, else go to `fail_lab`.
    fn branch_on(&mut self, cond: ValId, fail_lab: u32, at: usize) -> Result<(), CompileError> {
        let (eb, eargs) = self.target(fail_lab, at)?;
        let cont = self.new_block();
        finish_branch(
            &mut self.blocks,
            &mut self.cur,
            cond,
            BlockId(cont),
            eb,
            eargs,
        );
        Ok(())
    }

    fn test(
        &mut self,
        op: PrimOp,
        args: Vec<ValId>,
        fail_lab: u32,
        at: usize,
    ) -> Result<(), CompileError> {
        let c = self.prim1(op, args, ValType::Bool, None);
        self.branch_on(c, fail_lab, at)
    }

    fn raise_error(&mut self, reason: ValId, at: usize) -> Result<(), CompileError> {
        match self.exc_edge(at)? {
            Some(t) => {
                self.prim0(
                    PrimOp::Raise {
                        class: abi::EXC_ERROR,
                    },
                    alloc::vec![reason],
                    Some(t),
                );
                self.terminate(SsaTerm::Unreachable);
            }
            None => finish_raise(&mut self.blocks, &mut self.cur, abi::EXC_ERROR, reason),
        }
        Ok(())
    }

    fn raise_tagged(&mut self, tag_atom: u32, a: &BeamArg, at: usize) -> Result<(), CompileError> {
        let v = self.read(a, at)?;
        let t = self.const_atom_g(tag_atom);
        let d = self.new_val(ValType::Term);
        self.emit(SsaInstr::MakeTuple {
            dst: d,
            elems: alloc::vec![t, v],
            stack_alloc: false,
        });
        self.raise_error(d, at)
    }

    fn x_args(&self, n: u32, at: usize) -> Result<Vec<ValId>, CompileError> {
        collect_call_args(&self.regs, n).map_err(|error| self.register_error(error, at))
    }

    fn call_target(&mut self, callee: Callee) -> CallTarget {
        match callee {
            Callee::Direct(callee) => CallTarget::Direct(callee),
            Callee::Bif { mod_atom, fun_atom } => CallTarget::Import { mod_atom, fun_atom },
            Callee::Apply { mod_atom, fun_atom } => {
                let mod_val = self.const_atom_g(mod_atom);
                let fun_val = self.const_atom_g(fun_atom);
                CallTarget::Apply { mod_val, fun_val }
            }
        }
    }

    fn read_list(&mut self, l: &[BeamArg], at: usize) -> Result<Vec<ValId>, CompileError> {
        let mut v = Vec::with_capacity(l.len());
        let mut k = 0;
        while k < l.len() {
            v.push(self.read(&l[k], at)?);
            k += 1;
        }
        Ok(v)
    }

    fn global_atom(&self, a: &BeamArg, at: usize) -> Result<u32, CompileError> {
        match a {
            BeamArg::Atom(i) => Ok(self.mc.atom_map[*i as usize]),
            _ => Err(self.err("expected atom operand", at)),
        }
    }

    fn local_callee(&self, lab: u32, at: usize) -> Result<FuncId, CompileError> {
        if lab as usize >= self.mc.label_func.len() || self.mc.label_func[lab as usize] == NONE {
            return Err(self.err("call target is not a function entry", at));
        }
        Ok(FuncId(self.mc.label_func[lab as usize]))
    }

    fn import(&self, a: &BeamArg) -> Callee {
        self.mc.imports[uval(a) as usize]
    }

    fn lit_atom_name(&self, node: u32) -> &str {
        match *self.lit(node) {
            LitNode::Atom(g) => &self.ctx.atoms.names[g as usize],
            _ => "",
        }
    }

    /// Decode binary segment flags (`u` bit set, `[]`, or a literal list of flag atoms).
    fn bs_flags(&self, a: &BeamArg) -> u32 {
        match a {
            BeamArg::Unsigned(v) => *v as u32,
            BeamArg::LiteralRef(i) => {
                let mut flags = 0;
                let mut cur = self.lit_root(*i);
                let mut guard = 0;
                while guard < 64 {
                    guard += 1;
                    match self.lit(cur) {
                        LitNode::Cons { head, tail } => {
                            let name = self.lit_atom_name(*head);
                            if name == "little" {
                                flags |= BS_FLAG_LITTLE;
                            } else if name == "signed" {
                                flags |= BS_FLAG_SIGNED;
                            } else if name == "native" {
                                flags |= BS_FLAG_NATIVE;
                            }
                            cur = *tail;
                        }
                        _ => guard = 64,
                    }
                }
                flags
            }
            _ => 0,
        }
    }

    fn record_ref(&self, a: &BeamArg, at: usize) -> Result<Option<RecordRef>, CompileError> {
        match a {
            BeamArg::Atom(i) => {
                if self.m.atoms[*i as usize] == "_" {
                    Ok(None)
                } else {
                    Ok(Some(RecordRef {
                        mod_atom: self.mc.mod_atom,
                        name_atom: self.mc.atom_map[*i as usize],
                    }))
                }
            }
            BeamArg::LiteralRef(i) => {
                let root = self.lit_root(*i);
                match self.lit(root) {
                    LitNode::Tuple(el) if el.len() == 2 => {
                        match (self.lit(el[0]), self.lit(el[1])) {
                            (LitNode::Atom(mg), LitNode::Atom(ng)) => Ok(Some(RecordRef {
                                mod_atom: *mg,
                                name_atom: *ng,
                            })),
                            _ => Err(self.err("invalid native record id literal", at)),
                        }
                    }
                    _ => Err(self.err("invalid native record id literal", at)),
                }
            }
            _ => Err(self.err("invalid native record id", at)),
        }
    }

    fn heap_words(a: &BeamArg) -> u32 {
        match a {
            BeamArg::Unsigned(v) => *v as u32,
            BeamArg::AllocList(items) => {
                let mut w: u32 = 0;
                let mut k = 0;
                while k < items.len() {
                    let (kind, n) = items[k];
                    w = w.saturating_add(match kind {
                        0 => n,
                        1 => n.saturating_mul(2),
                        _ => n.saturating_mul(4),
                    });
                    k += 1;
                }
                w
            }
            _ => 0,
        }
    }

    // ------------------------------------------------------------------ driver

    fn lift_all(&mut self) -> Result<(), CompileError> {
        let nb = self.bstart.len();
        let total = self.lay.total();
        self.regs.resize(total as usize, None);
        // Entry block 0: function parameters x0..x(arity-1).
        let entry = self.new_block();
        let mut params = Vec::with_capacity(self.fi.arity as usize);
        let mut i = 0;
        while i < self.fi.arity {
            params.push(self.new_val(ValType::Term));
            i += 1;
        }
        self.blocks[entry as usize].params = params.clone();
        // One SSA block per reachable BEAM block, with live-in registers as parameters.
        self.ssa_of.resize(nb, NONE);
        let mut b = 0;
        while b < nb {
            let mut pr = Vec::new();
            if self.entry_state[b].is_some() {
                let id = self.new_block();
                self.ssa_of[b] = id;
                let mut ps = Vec::new();
                let mut r = 0;
                while r < total {
                    if Self::get_bit(self.live_in(b), r) {
                        pr.push(r);
                        let t = if r >= self.lay.nx + self.lay.ny {
                            ValType::F64
                        } else {
                            ValType::Term
                        };
                        ps.push(self.new_val(t));
                    }
                    r += 1;
                }
                self.blocks[id as usize].params = ps;
            }
            self.param_regs.push(pr);
            b += 1;
        }
        // Entry: reduction check, then jump to the entry label.
        start_entry(
            &mut self.blocks,
            &mut self.regs,
            &mut self.cur,
            entry,
            &params,
        );
        let entry_lab = uval(&self.m.code[self.fi.info_idx + 1].args[0]) as u32;
        let (tb, args) = self.target(entry_lab, self.fi.info_idx)?;
        finish_jump(&mut self.blocks, &mut self.cur, tb, args);
        b = 0;
        while b < nb {
            if self.ssa_of[b] != NONE {
                self.lift_block(b)?;
            }
            b += 1;
        }
        Ok(())
    }

    fn lift_block(&mut self, b: usize) -> Result<(), CompileError> {
        let mut r = 0;
        while r < self.regs.len() {
            self.regs[r] = None;
            r += 1;
        }
        let ps = self.blocks[self.ssa_of[b] as usize].params.clone();
        let mut k = 0;
        while k < ps.len() {
            self.regs[self.param_regs[b][k] as usize] = Some(ps[k]);
            k += 1;
        }
        self.hstack = match &self.entry_state[b] {
            Some(s) => s.clone(),
            None => Vec::new(),
        };
        self.cur = Some(self.ssa_of[b]);
        let mut i = self.bstart[b] + 1;
        while i < self.bend[b] && self.cur.is_some() {
            let consumed = self.lift_instr(i, b)?;
            i += 1 + consumed;
        }
        if self.cur.is_some() {
            if b + 1 >= self.bstart.len() || self.ssa_of[b + 1] == NONE {
                return Err(self.err("control falls off the end of the function", self.bend[b]));
            }
            let args = self.edge_args(b + 1, None, self.bend[b])?;
            let t = BlockId(self.ssa_of[b + 1]);
            self.terminate(SsaTerm::Jump { target: t, args });
        }
        Ok(())
    }

    fn apply_hstack(&mut self, idx: usize) -> Result<(), CompileError> {
        let e = self.eff(idx).clone();
        let mut st = self.hstack.clone();
        if !Self::apply_stack(&mut st, &e) {
            return Err(self.err("unbalanced try/catch handler stack", idx));
        }
        self.hstack = st;
        Ok(())
    }

    /// Is `call_fun*` at `idx` followed by `[deallocate N] return` (BEAM loader tail call)?
    fn tail_after(&self, idx: usize, b: usize) -> usize {
        let mut j = idx + 1;
        let mut n = 0;
        if j < self.bend[b] && self.m.code[j].opcode == OP_DEALLOCATE {
            j += 1;
            n += 1;
        }
        if j < self.bend[b] && self.m.code[j].opcode == OP_RETURN && self.hstack.is_empty() {
            n + 1
        } else {
            0
        }
    }

    /// `nif_start` of a `-nifs` stub `M:F/A`: `loaded = Prim NifStart [M, F, A]` asks the
    /// runtime whether a NIF is loaded for the stub; if so the stub tail-calls `M:F(Args)`
    /// through the dynamic resolver (`beamrt_apply_mfa`, which runs NIFs first, including
    /// dirty-NIF migration), otherwise it falls through into the Erlang fallback body. Direct
    /// local calls (`f(X)`), local funs and remote calls thus all reach the loaded NIF.
    /// Stubs inside a handler region (which `nif_start` never is in practice) keep the legacy
    /// no-op marker.
    fn lift_nif_start(&mut self, idx: usize) -> Result<(), CompileError> {
        let arity = self.fi.arity;
        if arity as usize >= abi::CTX_X_MAX_ARGS || !self.hstack.is_empty() {
            self.prim0(PrimOp::NifStart, Vec::new(), None);
            return Ok(());
        }
        let args = self.x_args(arity, idx)?;
        let mv = self.const_atom_g(self.mc.mod_atom);
        let fv = self.const_atom_g(self.fi.fun_atom);
        let av = self.const_small(arity as i64);
        let loaded = self.new_val(ValType::Bool);
        self.emit(SsaInstr::Prim {
            dsts: alloc::vec![loaded],
            op: PrimOp::NifStart,
            args: alloc::vec![mv, fv, av],
            fail: None,
        });
        let nif_bb = self.new_block();
        let cont = self.new_block();
        self.terminate(SsaTerm::Branch {
            cond: loaded,
            then_bb: BlockId(nif_bb),
            then_args: Vec::new(),
            else_bb: BlockId(cont),
            else_args: Vec::new(),
        });
        self.cur = Some(nif_bb);
        self.terminate(SsaTerm::TailCallApply {
            mod_val: mv,
            fun_val: fv,
            args,
        });
        self.cur = Some(cont);
        Ok(())
    }

    /// Lift instruction `idx`; returns how many following instructions it consumed.
    fn lift_instr(&mut self, idx: usize, b: usize) -> Result<usize, CompileError> {
        let ins = &self.m.code[idx];
        let a = &ins.args;
        let op = ins.opcode;
        let mut consumed = 0;
        match op {
            OP_LINE | OP_EXECUTABLE_LINE => {
                let li = uval(&a[0]) as usize;
                if li > 0 && li < self.m.lines.len() && self.m.lines[li].line > 0 {
                    let line = self.m.lines[li].line;
                    self.emit(SsaInstr::Line { line });
                }
            }
            OP_DEBUG_LINE => {
                let li = uval(&a[1]) as usize;
                if li > 0 && li < self.m.lines.len() && self.m.lines[li].line > 0 {
                    let line = self.m.lines[li].line;
                    self.emit(SsaInstr::Line { line });
                }
            }
            OP_ON_LOAD | OP_FCLEARERROR | OP_FCHECKERROR | OP_LABEL => {}
            OP_NIF_START => self.lift_nif_start(idx)?,
            OP_FUNC_INFO => {
                let r = self.const_atom_g(abi::ATOM_FUNCTION_CLAUSE);
                finish_raise(&mut self.blocks, &mut self.cur, abi::EXC_ERROR, r);
            }
            OP_CALL => {
                let n = uval(&a[0]) as u32;
                let callee = self.local_callee(label_of(&a[1]), idx)?;
                let args = self.x_args(n, idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(call_instr(d, CallTarget::Direct(callee), args, exc));
                self.clobber_x();
                self.regs[0] = Some(d);
            }
            OP_CALL_LAST | OP_CALL_ONLY => {
                let n = uval(&a[0]) as u32;
                let callee = self.local_callee(label_of(&a[1]), idx)?;
                let args = self.x_args(n, idx)?;
                finish_tail_call(
                    &mut self.blocks,
                    &mut self.cur,
                    CallTarget::Direct(callee),
                    args,
                );
            }
            OP_CALL_EXT => {
                let n = uval(&a[0]) as u32;
                let args = self.x_args(n, idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.new_val(ValType::Term);
                let target = self.call_target(self.import(&a[1]));
                self.emit(call_instr(d, target, args, exc));
                self.clobber_x();
                self.regs[0] = Some(d);
            }
            OP_CALL_EXT_LAST | OP_CALL_EXT_ONLY => {
                let n = uval(&a[0]) as u32;
                let args = self.x_args(n, idx)?;
                let target = self.call_target(self.import(&a[1]));
                finish_tail_call(&mut self.blocks, &mut self.cur, target, args);
            }
            OP_BIF0 => {
                let (mod_atom, fun_atom) = self.bif_mfa(&a[0], idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(SsaInstr::CallBif {
                    dst: d,
                    mod_atom,
                    fun_atom,
                    args: Vec::new(),
                    exc: None,
                });
                self.write(&a[1], d, idx)?;
            }
            OP_BIF1 | OP_BIF2 | OP_BIF3 => {
                let n = a.len() - 3;
                self.lift_bif(&a[0], &a[1], &a[2..2 + n], &a[a.len() - 1], idx)?;
            }
            OP_GC_BIF1 | OP_GC_BIF2 | OP_GC_BIF3 => {
                let n = a.len() - 4;
                self.lift_bif(&a[0], &a[2], &a[3..3 + n], &a[a.len() - 1], idx)?;
            }
            OP_ALLOCATE | OP_ALLOCATE_ZERO => {
                self.kill_y();
                if op == OP_ALLOCATE_ZERO {
                    self.init_y_nil(uval(&a[0]) as u32);
                }
            }
            OP_ALLOCATE_HEAP | OP_ALLOCATE_HEAP_ZERO => {
                self.kill_y();
                let words = Self::heap_words(&a[1]);
                self.emit(SsaInstr::HeapCheck { words });
                if op == OP_ALLOCATE_HEAP_ZERO {
                    self.init_y_nil(uval(&a[0]) as u32);
                }
            }
            OP_TEST_HEAP => {
                let words = Self::heap_words(&a[0]);
                self.emit(SsaInstr::HeapCheck { words });
            }
            OP_INIT => {
                let d = self.new_val(ValType::Term);
                self.emit(SsaInstr::ConstNil { dst: d });
                self.write(&a[0], d, idx)?;
            }
            OP_INIT_YREGS => {
                let l = list_of(&a[0]);
                let mut k = 0;
                while k < l.len() {
                    let d = self.new_val(ValType::Term);
                    self.emit(SsaInstr::ConstNil { dst: d });
                    self.write(&l[k], d, idx)?;
                    k += 1;
                }
            }
            OP_DEALLOCATE => self.kill_y(),
            OP_TRIM => {
                let n = uval(&a[0]) as u32;
                let ny = self.lay.ny;
                let mut y = 0;
                while y < ny {
                    let src = y.saturating_add(n);
                    let v = if src < ny {
                        self.regs[(self.lay.nx + src) as usize]
                    } else {
                        None
                    };
                    self.regs[(self.lay.nx + y) as usize] = v;
                    y += 1;
                }
                self.apply_hstack(idx)?;
            }
            OP_RETURN => {
                let v = self.reg_val(0, idx)?;
                finish_return(&mut self.blocks, &mut self.cur, v);
            }
            OP_SEND => {
                let pid = self.reg_val(0, idx)?;
                let msg = self.reg_val(1, idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.new_val(ValType::Term);
                match exc {
                    None => self.emit(send_instr(d, pid, msg)),
                    Some(_) => {
                        let mod_atom = self.ctx.extra[XA_ERLANG];
                        let fun_atom = self.ctx.extra[XA_SEND];
                        self.emit(SsaInstr::CallBif {
                            dst: d,
                            mod_atom,
                            fun_atom,
                            args: alloc::vec![pid, msg],
                            exc,
                        });
                    }
                }
                self.clobber_x();
                self.regs[0] = Some(d);
            }
            OP_REMOVE_MESSAGE => self.emit(SsaInstr::RecvRemove),
            OP_TIMEOUT => self.prim0(PrimOp::RecvTimeout, Vec::new(), None),
            OP_LOOP_REC => {
                let msg = self.new_val(ValType::Term);
                let has = self.new_val(ValType::Bool);
                self.emit(receive_peek_instr(msg, has));
                self.branch_on(has, label_of(&a[0]), idx)?;
                self.write(&a[1], msg, idx)?;
            }
            OP_LOOP_REC_END => {
                self.prim0(PrimOp::RecvNext, Vec::new(), None);
                let (t, args) = self.target(label_of(&a[0]), idx)?;
                self.terminate(SsaTerm::Jump { target: t, args });
            }
            OP_WAIT => {
                self.emit(receive_wait_instr(None, None));
                let (t, args) = self.target(label_of(&a[0]), idx)?;
                self.terminate(SsaTerm::Jump { target: t, args });
            }
            OP_WAIT_TIMEOUT => {
                let tv = self.read(&a[1], idx)?;
                // Validate the timeout first so a bad value reaches a local try/catch handler;
                // RecvWait itself never raises.
                let exc = self.exc_edge(idx)?;
                self.prim0(PrimOp::CheckTimeout, alloc::vec![tv], exc);
                let cont = self.new_block();
                self.emit(receive_wait_instr(Some(tv), Some(BlockId(cont))));
                let (t, args) = self.target(label_of(&a[0]), idx)?;
                self.terminate(SsaTerm::Jump { target: t, args });
                self.cur = Some(cont);
            }
            OP_IS_LT | OP_IS_GE | OP_IS_EQ | OP_IS_NE | OP_IS_EQ_EXACT | OP_IS_NE_EXACT => {
                let cop = match op {
                    OP_IS_LT => CmpOp::Lt,
                    OP_IS_GE => CmpOp::Ge,
                    OP_IS_EQ => CmpOp::Eq,
                    OP_IS_NE => CmpOp::Ne,
                    OP_IS_EQ_EXACT => CmpOp::EqExact,
                    _ => CmpOp::NeExact,
                };
                let x = self.read(&a[1], idx)?;
                let y = self.read(&a[2], idx)?;
                let cond = self.new_val(ValType::Bool);
                self.emit(comparison_instr(cond, cop, x, y));
                self.branch_on(cond, label_of(&a[0]), idx)?;
            }
            OP_IS_INTEGER
            | OP_IS_FLOAT
            | OP_IS_NUMBER
            | OP_IS_ATOM
            | OP_IS_PID
            | OP_IS_REFERENCE
            | OP_IS_PORT
            | OP_IS_NIL
            | OP_IS_BINARY
            | OP_IS_LIST
            | OP_IS_NONEMPTY_LIST
            | OP_IS_TUPLE
            | OP_IS_FUNCTION
            | OP_IS_BOOLEAN
            | OP_IS_BITSTR
            | OP_IS_MAP
            | OP_IS_ANY_NATIVE_RECORD => {
                let tt = match op {
                    OP_IS_INTEGER => TypeTest::Integer,
                    OP_IS_FLOAT => TypeTest::Float,
                    OP_IS_NUMBER => TypeTest::Number,
                    OP_IS_ATOM => TypeTest::Atom,
                    OP_IS_PID => TypeTest::Pid,
                    OP_IS_REFERENCE => TypeTest::Reference,
                    OP_IS_PORT => TypeTest::Port,
                    OP_IS_NIL => TypeTest::Nil,
                    OP_IS_BINARY => TypeTest::Binary,
                    OP_IS_LIST => TypeTest::List,
                    OP_IS_NONEMPTY_LIST => TypeTest::NonEmptyList,
                    OP_IS_TUPLE => TypeTest::Tuple,
                    OP_IS_FUNCTION => TypeTest::Function,
                    OP_IS_BOOLEAN => TypeTest::Boolean,
                    OP_IS_BITSTR => TypeTest::Bitstring,
                    OP_IS_MAP => TypeTest::Map,
                    _ => TypeTest::AnyNativeRecord,
                };
                let v = self.read(&a[1], idx)?;
                self.test(PrimOp::TypeTest(tt), alloc::vec![v], label_of(&a[0]), idx)?;
            }
            OP_TEST_ARITY => {
                let v = self.read(&a[1], idx)?;
                self.test(
                    PrimOp::TestArity(uval(&a[2]) as u32),
                    alloc::vec![v],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_IS_FUNCTION2 => {
                let v = self.read(&a[1], idx)?;
                let ar = self.read(&a[2], idx)?;
                self.test(
                    PrimOp::IsFunctionArity,
                    alloc::vec![v, ar],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_IS_TAGGED_TUPLE => {
                let v = self.read(&a[1], idx)?;
                let tag_atom = self.global_atom(&a[3], idx)?;
                let arity = uval(&a[2]) as u32;
                self.test(
                    PrimOp::IsTaggedTuple { arity, tag_atom },
                    alloc::vec![v],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_IS_NATIVE_RECORD => {
                let v = self.read(&a[1], idx)?;
                let mod_atom = self.global_atom(&a[2], idx)?;
                let name_atom = self.global_atom(&a[3], idx)?;
                self.test(
                    PrimOp::IsNativeRecord(RecordRef {
                        mod_atom,
                        name_atom,
                    }),
                    alloc::vec![v],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_IS_RECORD_ACCESSIBLE => {
                let v = self.read(&a[1], idx)?;
                let s = self.read(&a[2], idx)?;
                self.test(
                    PrimOp::IsRecordAccessible,
                    alloc::vec![v, s],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_HAS_MAP_FIELDS => {
                let mut args = alloc::vec![self.read(&a[1], idx)?];
                let keys = self.read_list(list_of(&a[2]), idx)?;
                args.extend_from_slice(&keys);
                self.test(PrimOp::HasMapFields, args, label_of(&a[0]), idx)?;
            }
            OP_SELECT_VAL | OP_SELECT_TUPLE_ARITY => self.lift_select(idx)?,
            OP_JUMP => {
                let (t, args) = self.target(label_of(&a[0]), idx)?;
                finish_jump(&mut self.blocks, &mut self.cur, t, args);
            }
            OP_CATCH | OP_TRY => {
                if let Some(r) = self.rid(&a[0]) {
                    self.regs[r as usize] = None;
                }
                self.apply_hstack(idx)?;
            }
            OP_CATCH_END | OP_TRY_END => {
                if let Some(r) = self.rid(&a[0]) {
                    self.regs[r as usize] = None;
                }
                self.apply_hstack(idx)?;
            }
            OP_TRY_CASE => {
                if let Some(r) = self.rid(&a[0]) {
                    self.regs[r as usize] = None;
                }
                self.apply_hstack(idx)?;
                let c = self.new_val(ValType::Term);
                let rsn = self.new_val(ValType::Term);
                let st = self.new_val(ValType::Term);
                self.emit(get_exception_instr(c, rsn, st));
                self.clobber_x();
                self.regs[0] = Some(c);
                self.regs[1] = Some(rsn);
                self.regs[2] = Some(st);
            }
            OP_TRY_CASE_END => {
                let tag = self.ctx.extra[XA_TRY_CLAUSE];
                self.raise_tagged(tag, &a[0], idx)?;
            }
            OP_BADMATCH => self.raise_tagged(abi::ATOM_BADMATCH, &a[0], idx)?,
            OP_CASE_END => self.raise_tagged(abi::ATOM_CASE_CLAUSE, &a[0], idx)?,
            OP_BADRECORD => self.raise_tagged(abi::ATOM_BADRECORD, &a[0], idx)?,
            OP_IF_END => {
                let r = self.const_atom_g(abi::ATOM_IF_CLAUSE);
                self.raise_error(r, idx)?;
            }
            OP_MOVE => {
                let v = self.read(&a[0], idx)?;
                self.write(&a[1], v, idx)?;
            }
            OP_SWAP => {
                let x = self.read(&a[0], idx)?;
                let y = self.read(&a[1], idx)?;
                self.write(&a[0], y, idx)?;
                self.write(&a[1], x, idx)?;
            }
            OP_GET_LIST => {
                let s = self.read(&a[0], idx)?;
                let h = self.new_val(ValType::Term);
                let t = self.new_val(ValType::Term);
                self.emit(SsaInstr::ConsHead { dst: h, list: s });
                self.emit(SsaInstr::ConsTail { dst: t, list: s });
                self.write(&a[1], h, idx)?;
                self.write(&a[2], t, idx)?;
            }
            OP_GET_HD | OP_GET_TL => {
                let s = self.read(&a[0], idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(cons_element_instr(d, s, op == OP_GET_HD));
                self.write(&a[1], d, idx)?;
            }
            OP_GET_TUPLE_ELEMENT => {
                let s = self.read(&a[0], idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(tuple_element_instr(d, s, uval(&a[1]) as u32));
                self.write(&a[2], d, idx)?;
            }
            OP_SET_TUPLE_ELEMENT => {
                let v = self.read(&a[0], idx)?;
                let t = self.read(&a[1], idx)?;
                let d = self.prim1(
                    PrimOp::TupleSetElement {
                        idx: uval(&a[2]) as u32,
                    },
                    alloc::vec![t, v],
                    ValType::Term,
                    None,
                );
                self.write(&a[1], d, idx)?;
            }
            OP_PUT_LIST => {
                let h = self.read(&a[0], idx)?;
                let t = self.read(&a[1], idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(SsaInstr::MakeCons {
                    dst: d,
                    head: h,
                    tail: t,
                });
                self.write(&a[2], d, idx)?;
            }
            OP_PUT_TUPLE2 => {
                let elems = self.read_list(list_of(&a[1]), idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(make_tuple_instr(d, elems));
                self.write(&a[0], d, idx)?;
            }
            OP_CALL_FUN | OP_CALL_FUN2 => {
                let (n, f) = if op == OP_CALL_FUN {
                    let n = uval(&a[0]) as u32;
                    (n, self.reg_val(n, idx)?)
                } else {
                    (uval(&a[1]) as u32, self.read(&a[2], idx)?)
                };
                let args = self.x_args(n, idx)?;
                let tail = self.tail_after(idx, b);
                if tail > 0 {
                    finish_tail_call(&mut self.blocks, &mut self.cur, CallTarget::Closure(f), args);
                    consumed = tail;
                } else {
                    let exc = self.exc_edge(idx)?;
                    let d = self.new_val(ValType::Term);
                    self.emit(call_instr(d, CallTarget::Closure(f), args, exc));
                    self.clobber_x();
                    self.regs[0] = Some(d);
                }
            }
            OP_APPLY => {
                let n = uval(&a[0]) as u32;
                let args = self.x_args(n, idx)?;
                let mv = self.reg_val(n, idx)?;
                let fv = self.reg_val(n + 1, idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(SsaInstr::CallApply {
                    dst: d,
                    mod_val: mv,
                    fun_val: fv,
                    args,
                    exc,
                });
                self.clobber_x();
                self.regs[0] = Some(d);
            }
            OP_APPLY_LAST => {
                let n = uval(&a[0]) as u32;
                let args = self.x_args(n, idx)?;
                let mv = self.reg_val(n, idx)?;
                let fv = self.reg_val(n + 1, idx)?;
                self.terminate(SsaTerm::TailCallApply {
                    mod_val: mv,
                    fun_val: fv,
                    args,
                });
            }
            OP_MAKE_FUN3 => {
                let fe = self.m.funs[uval(&a[0]) as usize];
                let callee = self.local_callee(fe.label, idx)?;
                let free = self.read_list(list_of(&a[2]), idx)?;
                if free.len() as u32 != fe.num_free {
                    return Err(self.err("make_fun3 environment size differs from FunT", idx));
                }
                let d = self.new_val(ValType::Term);
                self.emit(make_fun_instr(d, callee, free));
                self.write(&a[1], d, idx)?;
            }
            OP_FMOVE => {
                let src_f = matches!(a[0], BeamArg::FReg(_));
                let dst_f = matches!(a[1], BeamArg::FReg(_));
                if src_f && dst_f {
                    let v = self.read_f(&a[0], idx)?;
                    self.write(&a[1], v, idx)?;
                } else if src_f {
                    let v = self.read_f(&a[0], idx)?;
                    let d = self.prim1(PrimOp::FloatBox, alloc::vec![v], ValType::Term, None);
                    self.write(&a[1], d, idx)?;
                } else if dst_f {
                    let v = self.read_f(&a[0], idx)?;
                    self.write(&a[1], v, idx)?;
                } else {
                    let v = self.read(&a[0], idx)?;
                    self.write(&a[1], v, idx)?;
                }
            }
            OP_FCONV => {
                let v = self.read(&a[0], idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.prim1(PrimOp::FloatFromTerm, alloc::vec![v], ValType::F64, exc);
                self.write(&a[1], d, idx)?;
            }
            OP_FADD | OP_FSUB | OP_FMUL | OP_FDIV => {
                let fop = match op {
                    OP_FADD => FloatOp::Add,
                    OP_FSUB => FloatOp::Sub,
                    OP_FMUL => FloatOp::Mul,
                    _ => FloatOp::Div,
                };
                let x = self.read_f(&a[1], idx)?;
                let y = self.read_f(&a[2], idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.prim1(
                    PrimOp::FloatArith(fop),
                    alloc::vec![x, y],
                    ValType::F64,
                    exc,
                );
                self.write(&a[3], d, idx)?;
            }
            OP_FNEGATE => {
                let x = self.read_f(&a[1], idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.prim1(
                    PrimOp::FloatArith(FloatOp::Neg),
                    alloc::vec![x],
                    ValType::F64,
                    exc,
                );
                self.write(&a[2], d, idx)?;
            }
            OP_RAISE => {
                let tr = self.read(&a[0], idx)?;
                let v = self.read(&a[1], idx)?;
                let exc = self.exc_edge(idx)?;
                self.prim0(PrimOp::ReRaise, alloc::vec![tr, v], exc);
                self.terminate(SsaTerm::Unreachable);
            }
            OP_RAW_RAISE => {
                let args = self.x_args(3, idx)?;
                let exc = self.exc_edge(idx)?;
                let d = self.prim1(PrimOp::RawRaise, args, ValType::Term, exc);
                self.regs[0] = Some(d);
            }
            OP_BUILD_STACKTRACE => {
                let v = self.reg_val(0, idx)?;
                let d = self.prim1(PrimOp::BuildStacktrace, alloc::vec![v], ValType::Term, None);
                self.clobber_x();
                self.regs[0] = Some(d);
            }
            OP_BS_INIT_WRITABLE => {
                let v = self.reg_val(0, idx)?;
                let d = self.prim1(PrimOp::BsInitWritable, alloc::vec![v], ValType::Term, None);
                self.clobber_x();
                self.regs[0] = Some(d);
            }
            OP_RECV_MARKER_RESERVE => {
                let d = self.prim1(PrimOp::RecvMarkerReserve, Vec::new(), ValType::Term, None);
                self.write(&a[0], d, idx)?;
            }
            OP_RECV_MARKER_BIND => {
                let mk = self.read(&a[0], idx)?;
                let r = self.read(&a[1], idx)?;
                self.prim0(PrimOp::RecvMarkerBind, alloc::vec![mk, r], None);
            }
            OP_RECV_MARKER_USE | OP_RECV_MARKER_CLEAR => {
                let r = self.read(&a[0], idx)?;
                let pop = if op == OP_RECV_MARKER_USE {
                    PrimOp::RecvMarkerUse
                } else {
                    PrimOp::RecvMarkerClear
                };
                self.prim0(pop, alloc::vec![r], None);
            }
            OP_BS_START_MATCH3 | OP_BS_START_MATCH4 => {
                let (fail_arg, src_arg, dst_arg) = if op == OP_BS_START_MATCH3 {
                    (&a[0], &a[1], &a[3])
                } else {
                    (&a[0], &a[2], &a[3])
                };
                let s = self.read(src_arg, idx)?;
                let fail = match fail_arg {
                    BeamArg::Label(_) => self.fail_edge(fail_arg, idx)?,
                    _ => None,
                };
                let d = self.prim1(PrimOp::BsStartMatch, alloc::vec![s], ValType::Term, fail);
                self.write(dst_arg, d, idx)?;
            }
            OP_BS_GET_POSITION | OP_BS_GET_TAIL => {
                let c = self.read(&a[0], idx)?;
                let pop = if op == OP_BS_GET_POSITION {
                    PrimOp::BsGetPosition
                } else {
                    PrimOp::BsGetTail
                };
                let d = self.prim1(pop, alloc::vec![c], ValType::Term, None);
                self.write(&a[1], d, idx)?;
            }
            OP_BS_SET_POSITION => {
                let c = self.read(&a[0], idx)?;
                let p = self.read(&a[1], idx)?;
                self.prim0(PrimOp::BsSetPosition, alloc::vec![c, p], None);
            }
            OP_BS_TEST_TAIL2 => {
                let c = self.read(&a[1], idx)?;
                self.test(
                    PrimOp::BsTestTail { bits: uval(&a[2]) },
                    alloc::vec![c],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_BS_TEST_UNIT => {
                let c = self.read(&a[1], idx)?;
                self.test(
                    PrimOp::BsTestUnit {
                        unit: uval(&a[2]) as u32,
                    },
                    alloc::vec![c],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_BS_MATCH_STRING => {
                let c = self.read(&a[1], idx)?;
                let bits = uval(&a[2]);
                let off = uval(&a[3]) as usize;
                let nbytes = bits.div_ceil(8) as usize;
                if off > self.m.strings.len() || nbytes > self.m.strings.len() - off {
                    return Err(self.err("bs_match_string outside the string table", idx));
                }
                let bytes = self.m.strings[off..off + nbytes].to_vec();
                self.test(
                    PrimOp::BsMatchString { bits, bytes },
                    alloc::vec![c],
                    label_of(&a[0]),
                    idx,
                )?;
            }
            OP_BS_GET_INTEGER2 | OP_BS_GET_FLOAT2 | OP_BS_GET_BINARY2 => {
                let kind = match op {
                    OP_BS_GET_INTEGER2 => BsKind::Integer,
                    OP_BS_GET_FLOAT2 => BsKind::Float,
                    _ => BsKind::Binary,
                };
                let c = self.read(&a[1], idx)?;
                let sz = self.read(&a[3], idx)?;
                let fail = self.fail_edge(&a[0], idx)?;
                let pop = PrimOp::BsGet {
                    kind,
                    unit: uval(&a[4]) as u32,
                    flags: self.bs_flags(&a[5]),
                };
                let d = self.prim1(pop, alloc::vec![c, sz], ValType::Term, fail);
                self.write(&a[6], d, idx)?;
            }
            OP_BS_SKIP_BITS2 => {
                let c = self.read(&a[1], idx)?;
                let sz = self.read(&a[2], idx)?;
                let fail = self.fail_edge(&a[0], idx)?;
                let pop = PrimOp::BsSkip {
                    kind: BsKind::Integer,
                    unit: uval(&a[3]) as u32,
                    flags: self.bs_flags(&a[4]),
                };
                self.prim0(pop, alloc::vec![c, sz], fail);
            }
            OP_BS_GET_UTF8 | OP_BS_GET_UTF16 | OP_BS_GET_UTF32 => {
                let kind = match op {
                    OP_BS_GET_UTF8 => BsKind::Utf8,
                    OP_BS_GET_UTF16 => BsKind::Utf16,
                    _ => BsKind::Utf32,
                };
                let c = self.read(&a[1], idx)?;
                let fail = self.fail_edge(&a[0], idx)?;
                let d = self.prim1(
                    PrimOp::BsGet {
                        kind,
                        unit: 0,
                        flags: self.bs_flags(&a[3]),
                    },
                    alloc::vec![c],
                    ValType::Term,
                    fail,
                );
                self.write(&a[4], d, idx)?;
            }
            OP_BS_SKIP_UTF8 | OP_BS_SKIP_UTF16 | OP_BS_SKIP_UTF32 => {
                let kind = match op {
                    OP_BS_SKIP_UTF8 => BsKind::Utf8,
                    OP_BS_SKIP_UTF16 => BsKind::Utf16,
                    _ => BsKind::Utf32,
                };
                let c = self.read(&a[1], idx)?;
                let fail = self.fail_edge(&a[0], idx)?;
                self.prim0(
                    PrimOp::BsSkip {
                        kind,
                        unit: 0,
                        flags: self.bs_flags(&a[3]),
                    },
                    alloc::vec![c],
                    fail,
                );
            }
            OP_BS_MATCH => self.lift_bs_match(idx)?,
            OP_BS_CREATE_BIN => self.lift_bs_create(idx)?,
            OP_PUT_MAP_ASSOC | OP_PUT_MAP_EXACT => {
                let mut args = alloc::vec![self.read(&a[1], idx)?];
                let kv = self.read_list(list_of(&a[4]), idx)?;
                args.extend_from_slice(&kv);
                let fail = self.fail_edge(&a[0], idx)?;
                let d = self.new_val(ValType::Term);
                self.emit(map_put_instr(d, args, fail, op == OP_PUT_MAP_EXACT));
                self.write(&a[2], d, idx)?;
            }
            OP_GET_MAP_ELEMENTS => {
                let l = list_of(&a[2]);
                let mut args = alloc::vec![self.read(&a[1], idx)?];
                let mut dsts = Vec::new();
                let mut k = 0;
                while k + 1 < l.len() {
                    args.push(self.read(&l[k], idx)?);
                    dsts.push(self.new_val(ValType::Term));
                    k += 2;
                }
                let fail = Some(self.trampoline(label_of(&a[0]), idx)?);
                self.emit(SsaInstr::Prim {
                    dsts: dsts.clone(),
                    op: PrimOp::MapGetElements,
                    args,
                    fail,
                });
                k = 0;
                while k < dsts.len() {
                    self.write(&l[2 * k + 1], dsts[k], idx)?;
                    k += 1;
                }
            }
            OP_GET_RECORD_ELEMENTS => {
                let l = list_of(&a[2]);
                let src = self.read(&a[1], idx)?;
                let mut keys = Vec::new();
                let mut dsts = Vec::new();
                let mut k = 0;
                while k + 1 < l.len() {
                    keys.push(self.global_atom(&l[k], idx)?);
                    dsts.push(self.new_val(ValType::Term));
                    k += 2;
                }
                let fail = Some(self.trampoline(label_of(&a[0]), idx)?);
                self.emit(SsaInstr::Prim {
                    dsts: dsts.clone(),
                    op: PrimOp::GetRecordElements { keys },
                    args: alloc::vec![src],
                    fail,
                });
                k = 0;
                while k < dsts.len() {
                    self.write(&l[2 * k + 1], dsts[k], idx)?;
                    k += 1;
                }
            }
            OP_PUT_RECORD => {
                let record = self.record_ref(&a[1], idx)?;
                let create = matches!(a[2], BeamArg::Nil);
                let l = list_of(&a[5]);
                let mut args = Vec::new();
                if !create {
                    args.push(self.read(&a[2], idx)?);
                }
                let mut keys = Vec::new();
                let mut k = 0;
                while k + 1 < l.len() {
                    keys.push(self.global_atom(&l[k], idx)?);
                    args.push(self.read(&l[k + 1], idx)?);
                    k += 2;
                }
                let fail = self.fail_edge(&a[0], idx)?;
                let d = self.prim1(
                    PrimOp::PutRecord {
                        record,
                        create,
                        keys,
                    },
                    args,
                    ValType::Term,
                    fail,
                );
                self.write(&a[3], d, idx)?;
            }
            OP_UPDATE_RECORD => {
                let inplace =
                    self.atom_name(&a[0]) == "inplace" || self.atom_name(&a[0]) == "reuse";
                let size = uval(&a[1]) as u32;
                let l = list_of(&a[4]);
                let mut args = alloc::vec![self.read(&a[2], idx)?];
                let mut idxs = Vec::new();
                let mut k = 0;
                while k + 1 < l.len() {
                    let pos = self.uarg(&l[k], idx)? as u32;
                    if pos == 0 || pos > size {
                        return Err(self.err("update_record index out of range", idx));
                    }
                    idxs.push(pos - 1);
                    args.push(self.read(&l[k + 1], idx)?);
                    k += 2;
                }
                let d = self.new_val(ValType::Term);
                self.emit(record_update_instr(d, args, size, idxs, inplace));
                self.write(&a[3], d, idx)?;
            }
            OP_GET_RECORD_FIELD => {
                let src = self.read(&a[1], idx)?;
                let record = self.record_ref(&a[2], idx)?;
                let field = self.global_atom(&a[3], idx)?;
                let fail = self.fail_edge(&a[0], idx)?;
                let d = self.prim1(
                    PrimOp::GetRecordField { record, field },
                    alloc::vec![src],
                    ValType::Term,
                    fail,
                );
                self.write(&a[4], d, idx)?;
            }
            _ => {
                let mut s = alloc::string::String::from("unsupported opcode ");
                s.push_str(OPCODES[op as usize].name);
                return Err(self.err(&s, idx));
            }
        }
        Ok(consumed)
    }

    /// Non-negative integer operand embedded in an operand list (strict: no silent default).
    fn uarg(&self, a: &BeamArg, at: usize) -> Result<u64, CompileError> {
        match a {
            BeamArg::Unsigned(v) => Ok(*v),
            BeamArg::LiteralInt(v) if *v >= 0 => Ok(*v as u64),
            _ => Err(self.err("expected a non-negative integer operand", at)),
        }
    }

    fn init_y_nil(&mut self, n: u32) {
        let mut y = 0;
        while y < n && y < self.lay.ny {
            let d = self.new_val(ValType::Term);
            self.emit(SsaInstr::ConstNil { dst: d });
            self.regs[(self.lay.nx + y) as usize] = Some(d);
            y += 1;
        }
    }

    fn bif_mfa(&self, a: &BeamArg, at: usize) -> Result<(u32, u32), CompileError> {
        let im = self.m.imports[uval(a) as usize];
        if im.arity > 3 {
            return Err(self.err("bif import arity out of range", at));
        }
        Ok((
            self.mc.atom_map[im.mod_atom as usize],
            self.mc.atom_map[im.fun_atom as usize],
        ))
    }

    fn lift_bif(
        &mut self,
        fail: &BeamArg,
        bif: &BeamArg,
        args_a: &[BeamArg],
        dst: &BeamArg,
        at: usize,
    ) -> Result<(), CompileError> {
        let (mod_atom, fun_atom) = self.bif_mfa(bif, at)?;
        let args = self.read_list(args_a, at)?;
        let exc = if self.eff(at).bif_total {
            None
        } else {
            self.fail_edge(fail, at)?
        };
        let d = self.new_val(ValType::Term);
        // Full Erlang arithmetic on terms (contract: Term + overflow None) when no local
        // handler / fail label needs the failure edge.
        let arithmetic = if exc.is_none() && args.len() == 2 && mod_atom == self.ctx.extra[XA_ERLANG] {
            let name: &str = &self.ctx.atoms.names[fun_atom as usize];
            match name {
                "+" => Some(ArithmeticOp::Add),
                "-" => Some(ArithmeticOp::Sub),
                "*" => Some(ArithmeticOp::Mul),
                _ => None,
            }
        } else {
            None
        };
        self.emit(bif_instr(d, mod_atom, fun_atom, args, exc, arithmetic));
        self.write(dst, d, at)
    }

    fn lift_select(&mut self, idx: usize) -> Result<(), CompileError> {
        let a = &self.m.code[idx].args;
        let is_arity = self.m.code[idx].opcode == OP_SELECT_TUPLE_ARITY;
        let v = self.read(&a[0], idx)?;
        let l = list_of(&a[2]);
        let (db, dargs) = self.target(label_of(&a[1]), idx)?;
        let mut cases = Vec::with_capacity(l.len() / 2);
        let mut all_keys_ok = true;
        let mut k = 0;
        while k + 1 < l.len() {
            let key = match &l[k] {
                BeamArg::LiteralInt(x) if small_fits(*x) => Some(SwitchKey::Small(*x)),
                BeamArg::Unsigned(x) if *x < (1u64 << 59) => Some(SwitchKey::Small(*x as i64)),
                BeamArg::Atom(i) => Some(SwitchKey::Atom(self.mc.atom_map[*i as usize])),
                _ => None,
            };
            let (tb, targs) = self.target(label_of(&l[k + 1]), idx)?;
            match key {
                Some(key) => cases.push(SwitchCase {
                    key,
                    target: tb,
                    args: targs,
                }),
                None => all_keys_ok = false,
            }
            k += 2;
        }
        if all_keys_ok {
            let kind = if is_arity {
                SwitchKind::TupleArity
            } else {
                SwitchKind::Exact
            };
            finish_switch(&mut self.blocks, &mut self.cur, v, kind, cases, db, dargs);
            return Ok(());
        }
        // Fallback: compare chain (keys that are not small integers or atoms).
        k = 0;
        while k + 1 < l.len() {
            let kv = self.read(&l[k], idx)?;
            let c = self.prim1(
                PrimOp::Cmp(CmpOp::EqExact),
                alloc::vec![v, kv],
                ValType::Bool,
                None,
            );
            let (tb, targs) = self.target(label_of(&l[k + 1]), idx)?;
            let next = self.new_block();
            self.terminate(SsaTerm::Branch {
                cond: c,
                then_bb: tb,
                then_args: targs,
                else_bb: BlockId(next),
                else_args: Vec::new(),
            });
            self.cur = Some(next);
            k += 2;
        }
        self.terminate(SsaTerm::Jump {
            target: db,
            args: dargs,
        });
        Ok(())
    }

    fn lift_bs_match(&mut self, idx: usize) -> Result<(), CompileError> {
        let a = &self.m.code[idx].args;
        let fail_lab = label_of(&a[0]);
        let ctx_v = self.read(&a[1], idx)?;
        let l = list_of(&a[2]);
        let mut k = 0;
        while k < l.len() {
            let n = self.bs_cmd_len(&l[k], idx)?;
            if k + n >= l.len() {
                return Err(self.err("truncated bs_match command", idx));
            }
            let name = self.atom_name(&l[k]);
            if name == "ensure_at_least" || name == "ensure_exactly" {
                let size = &l[k + 1];
                let unit = if name == "ensure_at_least" {
                    Some(self.uarg(&l[k + 2], idx)? as u32)
                } else {
                    None
                };
                if unsigned_overflow(size) {
                    // No bitstring can contain this many bits on the target.
                    let zero = self.const_small(0);
                    self.test(
                        PrimOp::Cmp(CmpOp::NeExact),
                        alloc::vec![zero, zero],
                        fail_lab,
                        idx,
                    )?;
                } else {
                    let bits = self.uarg(size, idx)?;
                    let op = match unit {
                        Some(unit) => PrimOp::BsEnsureAtLeast { bits, unit },
                        None => PrimOp::BsEnsureExactly { bits },
                    };
                    self.test(op, alloc::vec![ctx_v], fail_lab, idx)?;
                }
            } else if name == "integer" || name == "binary" {
                let kind = if name == "integer" {
                    BsKind::Integer
                } else {
                    BsKind::Binary
                };
                let flags = self.bs_flags(&l[k + 2]);
                let sz = self.read(&l[k + 3], idx)?;
                let unit = self.uarg(&l[k + 4], idx)? as u32;
                let d = self.prim1(
                    PrimOp::BsGet { kind, unit, flags },
                    alloc::vec![ctx_v, sz],
                    ValType::Term,
                    None,
                );
                self.write(&l[k + 5], d, idx)?;
            } else if name == "skip" {
                let sz = self.read(&l[k + 1], idx)?;
                self.prim0(
                    PrimOp::BsSkip {
                        kind: BsKind::Integer,
                        unit: 1,
                        flags: 0,
                    },
                    alloc::vec![ctx_v, sz],
                    None,
                );
            } else if name == "get_tail" {
                let d = self.prim1(PrimOp::BsGetTail, alloc::vec![ctx_v], ValType::Term, None);
                self.write(&l[k + 3], d, idx)?;
            } else {
                // "=:="
                let bits = self.uarg(&l[k + 2], idx)?;
                if bits > 64 {
                    return Err(self.err("bs_match =:= wider than 64 bits", idx));
                }
                let value = self.uarg(&l[k + 3], idx)?;
                self.test(
                    PrimOp::BsEqual {
                        bits: bits as u32,
                        value,
                    },
                    alloc::vec![ctx_v],
                    fail_lab,
                    idx,
                )?;
            }
            k += n + 1;
        }
        Ok(())
    }

    fn lift_bs_create(&mut self, idx: usize) -> Result<(), CompileError> {
        let a = &self.m.code[idx].args;
        let l = list_of(&a[5]);
        if l.len() % 6 != 0 {
            return Err(self.err("malformed bs_create_bin segment list", idx));
        }
        let mut segments = Vec::with_capacity(l.len() / 6);
        let mut args = Vec::new();
        let mut k = 0;
        while k < l.len() {
            let tname = self.atom_name(&l[k]);
            let kind = if tname == "integer" {
                BsKind::Integer
            } else if tname == "binary" {
                BsKind::Binary
            } else if tname == "float" {
                BsKind::Float
            } else if tname == "string" {
                BsKind::String
            } else if tname == "utf8" {
                BsKind::Utf8
            } else if tname == "utf16" {
                BsKind::Utf16
            } else if tname == "utf32" {
                BsKind::Utf32
            } else if tname == "append" {
                BsKind::Append
            } else if tname == "private_append" {
                BsKind::PrivateAppend
            } else {
                return Err(self.err("unknown bs_create_bin segment type", idx));
            };
            let unit = self.uarg(&l[k + 2], idx)? as u32;
            let flags = self.bs_flags(&l[k + 3]);
            let mut bytes = Vec::new();
            if kind == BsKind::String {
                let off = self.uarg(&l[k + 4], idx)? as usize;
                let len = self.uarg(&l[k + 5], idx)? as usize;
                if off > self.m.strings.len() || len > self.m.strings.len() - off {
                    return Err(self.err("bs_create_bin string outside the string table", idx));
                }
                bytes = self.m.strings[off..off + len].to_vec();
            } else {
                args.push(self.read(&l[k + 4], idx)?);
                args.push(self.read(&l[k + 5], idx)?);
            }
            segments.push(BsSegment {
                kind,
                unit,
                flags,
                bytes,
            });
            k += 6;
        }
        let fail = self.fail_edge(&a[0], idx)?;
        let unit = uval(&a[3]) as u32;
        let d = self.new_val(ValType::Term);
        self.emit(bitstring_create_instr(d, args, fail, unit, segments));
        self.write(&a[4], d, idx)
    }
}
