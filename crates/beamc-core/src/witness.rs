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
    /// Interprocedural value-range / shape certificate (Track 3 extension).
    pub value_facts: Vec<FuncFactsWitness>,
    /// SROA multi-value return plans (Track 3 extension).
    pub sroa_returns: Vec<SroaReturnPlan>,
    /// Non-escaping parameter summaries backing `EscapeKind::StackAlloc` (Track 3 extension).
    pub noescape_params: Vec<NoEscapeParam>,
    /// Route B certificates, one per selected function (CUT-SWITCH, `beamc-oracle::cut_cert`):
    /// untrusted; the certified build with `build_mode::CUT_SWITCH` accepts function `i` only if
    /// `certcheck_mach::check_mach` returns `VALID` for `cut_certs[i]` on the segments core
    /// produces itself (`certcheck_mach::check_program_cut`).
    pub cut_certs: Vec<crate::certfmt::Cert>,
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

// ---------------------------------------------------------------------------
// Additive Track-3 extensions (all reachable through `ProgramWitness::default()`).
// ---------------------------------------------------------------------------

/// Abstract fact about the runtime value of one SSA value.
///
/// Facts describe the *mathematical* value regardless of representation: a `SmallInt`
/// fact on a `ValType::Term` value means "a tagged fixnum in `[lo, hi]`", on a
/// `ValType::I64` value it means "a raw integer in `[lo, hi]`". `lo`/`hi` are always
/// inside the 60-bit fixnum range. On `ValType::Bool` values, `Atom { id: ATOM_TRUE }`
/// means `true`.
///
/// Facts are untrusted: `beamc_core::opt::facts` re-checks them as an inductive
/// certificate (one O(N) pass) and downgrades the facts of any function that fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValFact {
    Any,
    SmallInt {
        lo: i64,
        hi: i64,
    },
    Atom {
        id: u32,
    },
    /// Atom `true` or atom `false`.
    Boolean,
    Nil,
    Tuple {
        arity: u32,
    },
    Float,
}

/// Dense per-function fact certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncFactsWitness {
    pub func: FuncId,
    /// Indexed by `ValId.0`; length must equal `SsaFunction::val_types.len()`.
    pub vals: Vec<ValFact>,
    /// One fact per return value; length must equal `SsaFunction::ret_types.len()`.
    pub rets: Vec<ValFact>,
}

/// SROA multi-value return plan: `func` always returns a fresh `MakeTuple` of `arity`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SroaReturnPlan {
    pub func: FuncId,
    pub arity: u32,
}

/// Claim: the `param`-th parameter of `func` never escapes `func` (only read).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NoEscapeParam {
    pub func: FuncId,
    pub param: u32,
}

/// Facts, SROA plans and escape summaries that extend `ProgramWitness`.
impl ProgramWitness {
    pub fn is_empty(&self) -> bool {
        self.type_hints.is_empty()
            && self.inline_sites.is_empty()
            && self.escape_hints.is_empty()
            && self.regalloc.is_empty()
            && self.value_facts.is_empty()
            && self.sroa_returns.is_empty()
            && self.noescape_params.is_empty()
    }
}
