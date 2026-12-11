//! The shared segment engine's input (LV cutsim v0.2 §5; placement settled 2026-12-11 with
//! V2 and P1): a side's execution between two cuts as **data**, so one engine checks
//! SSA → SSA (`opt_verify::cut`) and SSA → Mach (`mach_verify`) without closures and without
//! the Opt slice referring to Mach types.
//!
//! * The SSA side produces `SymStep`s with `ssa_sym::ssa::instr_sym` / `term_sym`
//!   (`opt_verify::cut`); the Mach side's producer lives above the Mach slice (`mach_verify`,
//!   which sees Opt and Mach as external) and translates `MachOp`s in advance.
//! * Symbols (`u32`) are nodes of one `ssa_sym::sym::Arena` shared by both sides of a check.
//! * Within a segment a side may branch without a label of its own (Mach: fused `Cmp; Jcc` to
//!   a cold fragment, fast/slow box paths that rejoin), so a segment is a small DAG of steps
//!   (`Branch` / `Join`), not a list.
//! * `Side` selects the relation at barriers (`EqRel` for SSA → SSA, `Repr ∧ Roots` for
//!   SSA → Mach) and whether one-sided barriers are allowed (GC safepoints on the Mach side
//!   only); it does not select the instruction translation (that is the producer's).
//!
//! DRAFT for the format freeze (2026-12-11 20:00 UTC): types only, no engine yet.

use alloc::vec::Vec;

/// Which check the engine runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    /// SSA → SSA (optimizer stages): barriers related by symbol equality (`EqRel`); no
    /// one-sided barriers (yields / `RedsCheck` / `HeapCheck` / `Line` are `Stutter`).
    SsaSsa,
    /// SSA → Mach (instruction selection): barriers related by `Repr ∧ Roots`; one-sided GC
    /// barriers allowed on the Mach side (roots covered, words reinterpreted after the GC).
    SsaMach,
}

/// A location a step writes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Loc {
    /// An SSA value id, or a Mach register / virtual register id (the producer's numbering).
    Reg(u32),
    /// `width` bytes of memory at address node `addr` (heap field stores into the reserved
    /// region, frame spills, `ctx` x-register slots).
    Mem { addr: u32, width: u8 },
    /// The condition flags (`Flags := Cmp(a, b)` as a node).
    Flags,
}

/// One write: `loc` holds node `val` after the step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Write {
    pub loc: Loc,
    pub val: u32,
}

/// What a step is, for the engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StepKind {
    /// No observable effect: its writes are its value semantics. `fails != NONE`: the step
    /// leaves to `exit` when the failure predicate `fails` holds (a fallible arithmetic row).
    Float,
    /// Erasable: no value semantics and no observable event after `eraseRuntimeEvents`
    /// (yield / `RedsCheck`, `Line`, an SSA `HeapCheck`); either side may have any number.
    Stutter,
    /// A synchronizing effect, paired in order with the other side's barrier. `op` and `imm`
    /// identify it (SSA: instruction shape class and its non-operand fields; Mach: the call /
    /// runtime entry and its immediates), `args` are its operand nodes; its results are the
    /// step's `writes`, which the engine rebinds to fresh nodes shared by both sides.
    Barrier { op: u32, imm: Vec<u64>, args: Vec<u32> },
    /// A GC safepoint with its id and the nodes it must keep (Mach side, one-sided under
    /// `Side::SsaMach`): the engine checks root coverage and reinterprets words afterwards.
    Gc { sp: u32, roots: Vec<u32> },
    /// Control inside a segment: continue at step `then_step` when node `cond` holds, else at
    /// `else_step` (indices into the same `Segment.steps`).
    Branch { cond: u32, then_step: u32, else_step: u32 },
    /// A point two branches of the segment rejoin; no effect.
    Join,
    /// The segment ends here, at the side's cut edge or exit (`SegEnd`).
    End,
}

/// One step. `next` is the following step's index (`NONE` after `Branch` / `End`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymStep {
    pub kind: StepKind,
    pub writes: Vec<Write>,
    /// Failure predicate node (`NONE`: cannot fail).
    pub fails: u32,
    /// Where a failing step goes: the producer's block / label id (`NONE`: none).
    pub exit: u32,
    pub next: u32,
}

/// How a segment ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SegEnd {
    /// Into block `block` with argument nodes `args` (bound to its parameters).
    Edge { block: u32, args: Vec<u32> },
    /// Return of `vals`.
    Return { vals: Vec<u32> },
    /// Tail call of `callee` (`imm`: the producer's non-operand fields) with `args`.
    TailCall { callee: u32, imm: Vec<u64>, args: Vec<u32> },
    /// Raise of class `class` with reason node `reason`.
    Raise { class: u64, reason: u32 },
    Unreachable,
}

/// A side's execution from one cut to the next: a DAG of steps from `steps[0]`, whose `End`
/// steps are listed in `ends` (index of the `End` step, how it ends).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Segment {
    pub steps: Vec<SymStep>,
    pub ends: Vec<(u32, SegEnd)>,
}

pub const NONE: u32 = u32::MAX;
