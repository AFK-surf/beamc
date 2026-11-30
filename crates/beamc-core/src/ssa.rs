//! V2: CoreSSA IR & BEAM -> CoreSSA lifter (Track 1: opus-frontend).

use alloc::string::String;
use alloc::vec::Vec;
use crate::beam::BeamProgram;
use crate::CompileError;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct FuncId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct BlockId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ValId(pub u32);

/// Value representation in CoreSSA / OptSSA.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValType {
    /// Generic 64-bit tagged BEAM term (`Eterm`).
    Term,
    /// Unboxed signed 64-bit integer (proven within fixnum or checked via overflow edge).
    I64,
    /// Unboxed IEEE-754 float64 (bit pattern in FP register).
    F64,
    /// Unboxed boolean (0 or 1).
    Bool,
    /// Direct heap pointer to a statically known tuple/record/binary layout.
    RawHeapPtr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsaProgram {
    pub atom_table: Vec<String>,
    pub functions: Vec<SsaFunction>,
    pub exports: Vec<(u32, u32, u32, FuncId)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallConv {
    /// Generic 64-bit tagged `Eterm` ABI (`f_boxed`).
    Boxed,
    /// Specialized unboxed worker ABI (`f_spec_k`).
    UnboxedWorker,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsaFunction {
    pub id: FuncId,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub conv: CallConv,
    pub param_types: Vec<ValType>,
    pub ret_types: Vec<ValType>,
    pub blocks: Vec<SsaBlock>,
    pub val_types: Vec<ValType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsaBlock {
    pub id: BlockId,
    pub params: Vec<ValId>,
    pub instrs: Vec<SsaInstr>,
    pub term: SsaTerm,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SsaInstr {
    ConstSmall { dst: ValId, val: i64 },
    ConstAtom { dst: ValId, atom_id: u32 },
    ConstNil { dst: ValId },
    ConstFloatBits { dst: ValId, bits: u64 },
    BoxI64 { dst: ValId, src: ValId },
    UnboxI64 { dst: ValId, src: ValId, fail: BlockId },
    Add { dst: ValId, lhs: ValId, rhs: ValId, overflow: Option<BlockId> },
    Sub { dst: ValId, lhs: ValId, rhs: ValId, overflow: Option<BlockId> },
    Mul { dst: ValId, lhs: ValId, rhs: ValId, overflow: Option<BlockId> },
    IntDiv { dst: ValId, lhs: ValId, rhs: ValId, fail: BlockId },
    IntRem { dst: ValId, lhs: ValId, rhs: ValId, fail: BlockId },
    CmpEq { dst: ValId, lhs: ValId, rhs: ValId },
    CmpLt { dst: ValId, lhs: ValId, rhs: ValId },
    MakeTuple { dst: ValId, elems: Vec<ValId>, stack_alloc: bool },
    TupleGet { dst: ValId, tuple: ValId, idx: u32 },
    MakeCons { dst: ValId, head: ValId, tail: ValId },
    ConsHead { dst: ValId, list: ValId },
    ConsTail { dst: ValId, list: ValId },
    CallDirect { dsts: Vec<ValId>, callee: FuncId, args: Vec<ValId>, exc: Option<BlockId> },
    CallBif { dst: ValId, mod_atom: u32, fun_atom: u32, args: Vec<ValId>, exc: Option<BlockId> },
    CallApply { dst: ValId, mod_val: ValId, fun_val: ValId, args: Vec<ValId>, exc: Option<BlockId> },
    Send { dst: ValId, pid: ValId, msg: ValId, move_unique: bool },
    RecvPeek { dst: ValId, has_msg: ValId },
    RecvWait { timeout: Option<ValId>, timeout_bb: Option<BlockId> },
    RecvRemove,
    RedsCheck { cost: u32 },
    HeapCheck { words: u32 },
    Line { line: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SsaTerm {
    Return(Vec<ValId>),
    Jump { target: BlockId, args: Vec<ValId> },
    Branch { cond: ValId, then_bb: BlockId, then_args: Vec<ValId>, else_bb: BlockId, else_args: Vec<ValId> },
    TailCallDirect { callee: FuncId, args: Vec<ValId> },
    Raise { class: u64, reason: ValId },
    Unreachable,
}

/// Lift decoded OTP 29 `BeamProgram` into `SsaProgram`.
pub fn lift_program(_prog: &BeamProgram) -> Result<SsaProgram, CompileError> {
    Ok(SsaProgram {
        atom_table: Vec::new(),
        functions: Vec::new(),
        exports: Vec::new(),
    })
}
