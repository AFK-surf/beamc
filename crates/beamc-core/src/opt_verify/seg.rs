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
//! * **Acyclic by index** (checked by `check_segment`, rejected otherwise): every successor
//!   of step `i` (`next`, a `Branch`'s `then_step` / `else_step`) has an index `> i`, so a
//!   `Join` is reached only from smaller indices and the remaining-index count is a rank
//!   inside a segment.
//! * **Reads are explicit leaves.** A producer translating in advance does not know which node
//!   a location holds, so it builds values on the arena's read leaves `Node::InReg(r)`,
//!   `Node::InFlags`, `Node::InMem(addr, width)`; the engine substitutes the current state for
//!   them as it walks the DAG. Within a step every node (writes, `fails`, barrier `args`, branch
//!   `cond`) is read in the state **before** the step (read, then write). The SSA producer may
//!   use `Node::Val` directly instead (an SSA value never changes).
//! * **Memory is versioned by the path.** `InMem(addr, width)` means "read `width` bytes at
//!   `addr` in the memory state before this step"; the engine resolves it against the chain
//!   of `Loc::Mem` writes earlier on the path: the latest write to an equal address node and
//!   width gives its value, a write the normalizer cannot prove disjoint (same base, disjoint
//!   byte ranges) makes the engine reject, and with none it is a read of the cut's entry
//!   memory (`Node::Load` in the current heap epoch). Producers make no alias decisions.
//! * **Clobbers** are writes of `NONE` (`Write.val == NONE`): the location gets a fresh node
//!   equal to nothing (caller-saved registers after a non-tail call, `s0` / the target
//!   register / flags of a jump-table dispatch, flags left undefined by x86 arithmetic). They
//!   are one-sided: a `Barrier`'s other writes are rebound to fresh nodes shared by both
//!   sides, its clobbers only on its own side.
//!
//! DRAFT for the format freeze (2026-12-11 20:00 UTC): types only, no engine yet.

use alloc::vec::Vec;

/// Which check the engine runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    /// SSA → SSA (optimizer stages): barriers related by symbol equality (`EqRel`); no
    /// one-sided barriers (yields / `RedsCheck` / `HeapCheck` / `Line` are `Stutter` on this
    /// side only).
    SsaSsa,
    /// SSA → Mach (instruction selection): barriers related by `Repr ∧ Roots`; one-sided GC
    /// barriers allowed on the Mach side (roots covered, words reinterpreted after the GC).
    /// A Mach yield (the `RedsCheck` cold path) is a GC point (`gc::collect_at_suspend`) and
    /// is produced as `Gc`, not `Stutter`.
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

/// One write: `loc` holds node `val` after the step (`val == NONE`: clobbered, a fresh node
/// equal to nothing).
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
    /// (`Line`, an SSA `HeapCheck`, a yield / `RedsCheck` under `Side::SsaSsa`); either side
    /// may have any number.
    Stutter,
    /// A synchronizing effect, paired in order with the other side's barrier. `op` and `imm`
    /// identify it (SSA: instruction shape class and its non-operand fields; Mach: the call /
    /// runtime entry and its immediates), `args` are its operand nodes; its results are the
    /// step's `writes`, which the engine rebinds to fresh nodes shared by both sides.
    Barrier { op: u32, imm: Vec<u64>, args: Vec<u32> },
    /// A GC safepoint (Mach side, one-sided under `Side::SsaMach`; a Mach yield included):
    /// `roots` are the stack-map row's term locations (registers, frame slots), `kept` the
    /// locations of non-term lanes (`I64` / `Bool` / `F64`) the safepoint preserves. The engine
    /// checks every live term of the relation is held at some root location (by the node the
    /// location holds before the step), rebinds each root location to the relocated term of
    /// its old node, keeps `kept` locations, and clobbers every other location holding a term.
    Gc { sp: u32, roots: Vec<Loc>, kept: Vec<Loc> },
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
    /// Where the step goes when it fails or raises: the producer's block / label id (a
    /// fallible `Float` row's failure edge, a `Barrier` call's exception handler); `NONE`:
    /// the exception propagates out of the function.
    pub exit: u32,
    pub next: u32,
}

/// How a segment ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SegEnd {
    /// Into block `block` with argument nodes `args` (bound to its parameters). SSA: the edge's
    /// arguments. Mach edges carry no arguments (state passes in the locations of the target
    /// block's contract `E(b)`): the Mach producer lists the read leaves of those contract
    /// locations in contract order, so the engine compares both sides through `args` alike and
    /// resolves the leaves against its state.
    /// The listed locations are exactly the contract's own (`fc.loc`), never copies the
    /// engine's block-entry meet derives.
    Edge { block: u32, args: Vec<u32> },
    /// Return of `vals`.
    Return { vals: Vec<u32> },
    /// Tail call of `callee` (`imm`: the producer's non-operand fields) with `args`.
    TailCall { callee: Callee, imm: Vec<u64>, args: Vec<u32> },
    /// Raise with class node `class` (an atom constant, or a runtime value for
    /// `erlang:raise/3` and rethrow) and reason node `reason`.
    Raise { class: u32, reason: u32 },
    Unreachable,
}

/// The target of a tail call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Callee {
    /// A function of this module (its index).
    Direct(u32),
    /// An exported function of another module through the import table (`callImport`).
    Import(u32),
    /// A fun or `apply` target held in node `n`.
    Ind(u32),
}

/// A side's execution from one cut to the next: a DAG of steps from `steps[0]`, whose `End`
/// steps are listed in `ends` (index of the `End` step, how it ends).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Segment {
    pub steps: Vec<SymStep>,
    pub ends: Vec<(u32, SegEnd)>,
}

pub const NONE: u32 = u32::MAX;

/// The segment's data invariants (module docs): steps exist, every successor of step `i` has
/// an index `> i` and in range, only `Branch` / `End` have `next == NONE`, and `ends` lists
/// every `End` step exactly once (and nothing else).
pub fn check_segment(s: &Segment) -> bool {
    let n = s.steps.len();
    let mut ok = n > 0;
    let mut listed: Vec<u32> = Vec::new();
    listed.resize(n, 0);
    let mut e = 0;
    while e < s.ends.len() && ok {
        let k = s.ends[e].0 as usize;
        if k >= n || s.steps[k].kind != StepKind::End {
            ok = false;
        } else {
            listed[k] += 1;
        }
        e += 1;
    }
    let mut i = 0;
    while i < n && ok {
        let st = &s.steps[i];
        ok = match &st.kind {
            StepKind::End => st.next == NONE && listed[i] == 1,
            StepKind::Branch { then_step, else_step, .. } => {
                st.next == NONE && listed[i] == 0 && fwd(*then_step, i, n) && fwd(*else_step, i, n)
            }
            _ => listed[i] == 0 && fwd(st.next, i, n),
        };
        i += 1;
    }
    ok
}

/// Is `t` a step index after `i` within `n` steps?
fn fwd(t: u32, i: usize, n: usize) -> bool {
    t != NONE && (t as usize) > i && (t as usize) < n
}
