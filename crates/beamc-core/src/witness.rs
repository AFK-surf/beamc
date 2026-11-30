//! Serializable untrusted Oracle witness structures passed from `beamc-oracle` to `beamc-core`.
//! `beamc-core` ALWAYS validates witnesses before trusting them (zero-TCB oracle isolation).

use alloc::vec::Vec;
use crate::ssa::{BlockId, FuncId, ValId, ValType};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProgramWitness {
    pub type_hints: Vec<FuncTypeWitness>,
    pub inline_sites: Vec<InlineSitePlan>,
    pub escape_hints: Vec<EscapeWitness>,
    pub regalloc: Vec<FuncRegAllocWitness>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncTypeWitness {
    pub func: FuncId,
    pub specialize_unboxed: bool,
    pub param_types: Vec<ValType>,
    pub ret_types: Vec<ValType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineSitePlan {
    pub caller: FuncId,
    pub block: BlockId,
    pub instr_idx: u32,
    pub callee: FuncId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EscapeKind {
    StackAlloc,
    InPlaceReuse { dead_src: ValId },
    MoveOnSend,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EscapeWitness {
    pub func: FuncId,
    pub val: ValId,
    pub kind: EscapeKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhysLoc {
    Reg(u8),
    SpillSlot(i32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncRegAllocWitness {
    pub func: FuncId,
    pub frame_size: u32,
    /// Sorted by `ValId.0` for O(log N) binary lookup in `beamc-core` (no HashMap!).
    pub assignments: Vec<(ValId, PhysLoc)>,
}
