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
//!   a location holds, so it builds values on the arena's read leaves `in_reg(r)`,
//!   `in_flags()`, `in_mem(addr, width)` (`certcheck_mach`); the engine substitutes the current state for
//!   them as it walks the DAG. Within a step every node (writes, `fails`, barrier `args`, branch
//!   `cond`) is read in the state **before** the step (read, then write). The SSA producer may
//!   use `Node::Val` directly instead (an SSA value never changes).
//! * **Memory is versioned by the path.** `InMem(addr, width)` means "read `width` bytes at
//!   `addr` in the memory state before this step"; the engine resolves it against the chain
//!   of `Loc::Mem` writes earlier on the path: the latest write to an equal address node and
//!   width gives its value, a write the normalizer cannot prove disjoint (same base, disjoint
//!   byte ranges) makes the engine reject, and with none it is a read of the cut's entry
//!   memory (`Node::Load` in the current heap epoch). Producers make no alias decisions.
//!   `Load(a, e)` denotes the 64-bit word at address `a` of the **machine memory** at the
//!   start of epoch `e` (P1 `DenoteW`, `WEnv.memAt e`; ctx, frame and heap alike). Every
//!   `Barrier` and every `Gc` step starts a new epoch on its side: after one, a read with no
//!   write earlier on the path since that step resolves to `Load` in the new epoch (an older
//!   epoch's word reaches past a `Gc` only through its roots).
//! * **Flags** (P1 `DenoteW`, `FlagsW`): a `Loc::Flags` write is `Node::Sub(a, b)` (compare
//!   `a` with `b`; logical ops leaving `(r, 0)` write `Sub(r, Imm(0))`), `Node::Add(a, b)` (the
//!   flags of `a + b`), `Node::InFlags` (unchanged), or a clobber (`NONE`: shifts that zero,
//!   float compares, multiply-overflow and anything else). `check_segment` rejects any other
//!   shape. The nodes are interned as built (`Arena::intern(Node::Sub(a, b))`), never through
//!   a normalizing constructor: Lt, overflow and carry depend on both operands, not only on the
//!   difference.
//! * **Conditions on flags**: a Mach `Jcc c` is `Branch { cond }` with
//!   `cond = SetCC(cond_code(c), InFlags, InFlags)`, denoting condition `c` of the flags before
//!   the step (`Reads.condition`). Substituting the current flags, the engine rewrites the
//!   condition to `SetCC(c, a, b)` (the compare) **only** when the flags node is `Sub(a, b)`.
//!   It never substitutes mechanically otherwise (`SetCC(c, F, F)` denotes `cmpCond c w w`:
//!   Eq always true, Ovf always false): `Add(a, b)` flags are decided by the addition rule
//!   (`FlagSrc.add`: Eq/Ne on whether the sum is zero, Ovf/NoOvf on signed overflow) or stay
//!   undecided, and a clobbered (`Fresh`) source is always undecided.
//! * **Clobbers** are writes of `NONE` (`Write.val == NONE`): the location gets a fresh node
//!   equal to nothing (caller-saved registers after a non-tail call, `s0` / the target
//!   register / flags of a jump-table dispatch, flags left undefined by x86 arithmetic). They
//!   are one-sided: a `Barrier`'s other writes are rebound to fresh nodes shared by both
//!   sides, its clobbers only on its own side.
//!
//! DRAFT for the format freeze (2026-12-11 20:00 UTC): types only, no engine yet.

#![allow(clippy::slow_vector_initialization, clippy::needless_bool)]

use crate::ssa_sym::sym::{Arena, Node};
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
    /// The condition flags. A write's node must be `Node::Sub(a, b)` (a compare of `a` with `b`),
    /// `Node::Add(a, b)` (the flags of an addition), `Node::InFlags` (unchanged) or `NONE`
    /// (clobbered); `check_segment` rejects any other shape (P1 `SsaSym/DenoteW.lean`, `FlagsW`).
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
    /// Erasable: no value semantics and no observable event after `eraseInternalEvents`
    /// (`Line`, an SSA `HeapCheck`, a yield / `RedsCheck` under `Side::SsaSsa`); either side
    /// may have any number.
    Stutter,
    /// A synchronizing effect, paired in order with the other side's barrier. `op` and `imm`
    /// identify it (SSA: instruction shape class and its non-operand fields; Mach: the call /
    /// runtime entry and its immediates), `args` are its operand nodes; its results are the
    /// step's `writes`, which the engine rebinds to fresh nodes shared by both sides.
    ///
    /// `roots` (Mach side): for a barrier that may collect (`certcheck_mach::barrier_collects`),
    /// the call site's safepoint roots, the same locations a `Gc` step carries; the engine keeps
    /// a register the barrier does not write only if it is a root holding a value or a GC-stable
    /// word, or a GC-stable word (`certcheck_mach::gc_stable`). Empty for a barrier that does
    /// not collect, and on the SSA side.
    Barrier { op: u32, imm: Vec<u64>, args: Vec<u32>, roots: Vec<Loc> },
    /// A GC safepoint (Mach side, one-sided under `Side::SsaMach`; a Mach yield included):
    /// `roots` are the stack-map row's term locations (registers, frame slots), `kept` the
    /// locations of non-term lanes (`I64` / `Bool` / `F64`) the safepoint preserves. The engine
    /// checks every live term of the relation is held at some root location (by the node the
    /// location holds before the step), rebinds each root location to the relocated term of
    /// its old node, keeps `kept` locations, and clobbers every other location holding a term.
    ///
    /// `room`: bytes the heap has free above the heap-top register right after the step
    /// (`GcAlloc`'s and the inline heap check's guarantee `heap_top + room <= heap_limit`); 0:
    /// none known.
    Gc { sp: u32, roots: Vec<Loc>, kept: Vec<Loc>, room: u32 },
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
/// an index `> i` and in range, only `Branch` / `End` have `next == NONE`, `ends` lists
/// every `End` step exactly once (and nothing else), and every write to `Loc::Flags` has one of
/// the `FlagsW` shapes (`flags_shape_ok`) in `ar`.
pub fn check_segment(ar: &Arena, s: &Segment) -> bool {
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
        let li = listed[i];
        let nx = s.steps[i].next;
        let (shape, t, e2) = step_shape(&s.steps[i].kind);
        ok = if shape == 0 {
            nx == NONE && li == 1
        } else if shape == 1 {
            nx == NONE && li == 0 && fwd(t, i, n) && fwd(e2, i, n)
        } else {
            li == 0 && fwd(nx, i, n)
        };
        if ok {
            ok = flags_shape_ok(ar, &s.steps[i].writes);
        }
        if ok {
            ok = step_tree_ok(ar, &s.steps[i]);
        }
        i += 1;
    }
    let mut e = 0;
    while e < s.ends.len() && ok {
        ok = end_tree_ok(ar, &s.ends[e].1);
        e += 1;
    }
    ok
}

/// **`MachTree`** (the input shape `subst_sound` relates): every node a segment step or end
/// carries is built only from `Imm`, environment leaves (`Fresh`, `SpEntry`, `Ctx`, `Csr`,
/// `CallRet`, `CallExc`, `Literal`, `XEntry`, `XRet`, `PrimDesc`), the word ops
/// `Add` / `Sub` / `And` / `Or` / `Xor` / `Mul`, a `Shift` with a shift code `ssa_sym::sym`
/// defines, a `SetCC` on the ordinary flags (`Eq` .. `NoOvf`, codes 0..=11) or `MulOvf` (code 12;
/// not `Unord` / `Ord`), and the three read leaves (`in_reg`, `in_flags`,
/// `in_mem` of width 1, 2, 4 or 8; `in_flags` only as both operands of a `SetCC`). Value-side nodes (`Val`, `Int`,
/// `AtomC`, ... , `Op`, `Fails`: a target step never computes a src value; src values meet
/// target words only through the entry contract and barrier results), `Load` and every other
/// `Opaque` (the checker's own `OPQ_FLAGS_COND`, `OPQ_LOAD_NARROW`, ...) are refused.
/// Iterative over the DAG.
pub fn mach_tree_ok(ar: &Arena, n: u32) -> bool {
    if n == NONE {
        return true;
    }
    let mut stack: Vec<u32> = Vec::new();
    let mut seen: Vec<u32> = Vec::new();
    stack.push(n);
    let mut ok = true;
    while ok && !stack.is_empty() {
        let len = stack.len();
        let x = stack[len - 1];
        stack.resize(len - 1, 0);
        if x == NONE || contains(&seen, x) {
            continue;
        }
        seen.push(x);
        if !ar.has(x) {
            ok = false;
            continue;
        }
        let node = ar.get(x);
        let (a, b) = match node {
            Node::Imm(_)
            | Node::Fresh(_)
            | Node::SpEntry
            | Node::Ctx
            | Node::Csr(_)
            | Node::CallRet(_, _)
            | Node::CallExc(_)
            | Node::Literal(_)
            | Node::XEntry(_)
            | Node::XRet
            | Node::PrimDesc(_) => (NONE, NONE),
            Node::Add(a, b) | Node::Sub(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) | Node::Mul(a, b) => (a, b),
            Node::Shift(s, a, _) => {
                ok = s <= 2;
                (a, NONE)
            }
            Node::SetCC(c, a, b) => {
                // The flags read leaf only as both operands of a `SetCC` (a branch on the
                // flags before the step); never one-sided. `MulOvf` (code 12) reads flags only.
                let fa = is_in_flags(ar, a);
                let fb = is_in_flags(ar, b);
                if fa || fb {
                    ok = c <= 12 && fa && fb;
                    (NONE, NONE)
                } else {
                    ok = c <= 11;
                    (a, b)
                }
            }
            Node::Opaque(_, a, _) => match crate::certcheck_mach::leaf(node) {
                // A read leaf; `in_mem`'s address is checked as a tree too. The flags leaf
                // anywhere but as a `SetCC`'s two operands is refused.
                // Widths 1, 2, 4, 8 only: `Memory.readSized` reads any other width as 8 bytes,
                // while `disjoint` would use the declared one.
                Some(crate::certcheck_mach::Leaf::Mem(_, w)) => {
                    ok = mem_width_ok(w);
                    (a, NONE)
                }
                Some(crate::certcheck_mach::Leaf::Flags) => {
                    ok = false;
                    (NONE, NONE)
                }
                Some(_) => (NONE, NONE),
                None => {
                    ok = false;
                    (NONE, NONE)
                }
            },
            _ => {
                ok = false;
                (NONE, NONE)
            }
        };
        if a != NONE {
            stack.push(a);
        }
        if b != NONE {
            stack.push(b);
        }
    }
    ok
}

fn is_in_flags(ar: &Arena, x: u32) -> bool {
    x != NONE && ar.has(x) && matches!(crate::certcheck_mach::leaf(ar.get(x)), Some(crate::certcheck_mach::Leaf::Flags))
}

fn contains(xs: &[u32], x: u32) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < xs.len() && !found {
        found = xs[i] == x;
        i += 1;
    }
    found
}

fn all_trees(ar: &Arena, ns: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < ns.len() && ok {
        ok = mach_tree_ok(ar, ns[i]);
        i += 1;
    }
    ok
}

/// `mach_tree_ok` for a step's write values and addresses, failure predicate, branch
/// condition, barrier arguments and GC root addresses.
fn step_tree_ok(ar: &Arena, st: &SymStep) -> bool {
    let mut ok = mach_tree_ok(ar, st.fails);
    let mut w = 0;
    while w < st.writes.len() && ok {
        // A flags write may keep the flags (`InFlags`, `subst_flags`); its other shapes are
        // `flags_shape_ok`'s.
        let keep = st.writes[w].loc == Loc::Flags && is_in_flags(ar, st.writes[w].val);
        let cmp = term_cmp_write_ok(ar, st, &st.writes[w]);
        ok = (keep || cmp || mach_tree_ok(ar, st.writes[w].val)) && loc_tree_ok(ar, &st.writes[w].loc);
        w += 1;
    }
    if ok {
        ok = match &st.kind {
            StepKind::Branch { cond, .. } => mach_tree_ok(ar, *cond),
            StepKind::Barrier { args, roots, .. } => {
                all_trees(ar, args) && roots_ok(ar, roots) && roots_unwritten(roots, &st.writes)
            }
            StepKind::Gc { roots, kept, .. } => roots_ok(ar, roots) && roots_ok(ar, kept),
            _ => true,
        };
    }
    ok
}

/// A term comparison (`certcheck_mach::OPQ_TERM_CMP_SEG`): only as the value of a register
/// write of a `Float` step or of the `B_BIFCMP` barrier (BIFCMP-FLOAT-NOT-BARRIER) with no
/// failure condition, its operands machine trees.
fn term_cmp_write_ok(ar: &Arena, st: &SymStep, w: &Write) -> bool {
    if w.val == NONE || !ar.has(w.val) || !term_cmp_step(&st.kind) || st.fails != NONE {
        return false;
    }
    let reg = matches!(w.loc, Loc::Reg(_));
    match ar.get(w.val) {
        Node::Opaque(k, a, b) => {
            let seg = if k == crate::certcheck_mach::OPQ_TERM_CMP_SEG || k == crate::certcheck_mach::OPQ_TERM_CMP_SEG + 1 { true } else { false };
            reg && seg && a != NONE && b != NONE && mach_tree_ok(ar, a) && mach_tree_ok(ar, b)
        }
        _ => false,
    }
}

/// The steps a term comparison may be written by: a `Float` step, or the `B_BIFCMP` barrier.
fn term_cmp_step(k: &StepKind) -> bool {
    match k {
        StepKind::Float => true,
        StepKind::Barrier { op, .. } => *op == crate::mach_verify::segprod::B_BIFCMP,
        _ => false,
    }
}

/// Every root / kept location is a tree location and names a register (no `Reg(NONE)`: the
/// producer makes one for a callee-saved register index out of range, `segprod::gc_roots`).
fn roots_ok(ar: &Arena, locs: &[Loc]) -> bool {
    let mut g = true;
    let mut i = 0;
    while i < locs.len() && g {
        g = loc_tree_ok(ar, &locs[i]) && reg_named(&locs[i]);
        i += 1;
    }
    g
}

/// ROOTS-UNWRITTEN: no write of a barrier step is at one of its roots, so the name a collection
/// gives a root register's word (`certcheck_mach::record_moved`) is still in the register after
/// the barrier. (The producer's roots are callee-saved registers and frame slots, which a call
/// does not write.)
fn roots_unwritten(roots: &[Loc], ws: &[Write]) -> bool {
    let mut g = true;
    let mut i = 0;
    while i < ws.len() && g {
        g = !crate::certcheck_mach::loc_in(roots, &ws[i].loc);
        i += 1;
    }
    g
}

fn reg_named(l: &Loc) -> bool {
    match l {
        Loc::Reg(r) => *r != NONE,
        _ => true,
    }
}

/// A memory write's address is a machine tree, and not `NONE` (`mach_tree_ok(NONE)` holds: an
/// absent node; a write to address `NONE` names no location, E2-SEGSOUND-PREMISES (6) `MemAddrs`,
/// lead 12-21 06:36).
fn loc_tree_ok(ar: &Arena, l: &Loc) -> bool {
    match l {
        Loc::Mem { addr, .. } => *addr != NONE && mach_tree_ok(ar, *addr),
        _ => true,
    }
}

/// `mach_tree_ok` for every node of a segment end.
fn end_tree_ok(ar: &Arena, e: &SegEnd) -> bool {
    match e {
        SegEnd::Edge { args, .. } => all_trees(ar, args),
        SegEnd::Return { vals } => all_trees(ar, vals),
        SegEnd::TailCall { args, .. } => all_trees(ar, args),
        SegEnd::Raise { class, reason } => mach_tree_ok(ar, *class) && mach_tree_ok(ar, *reason),
        SegEnd::Unreachable => true,
    }
}

/// A step's kind as (0 `End` / 1 `Branch` / 2 other, then step, else step).
fn step_shape(k: &StepKind) -> (u8, u32, u32) {
    match k {
        StepKind::End => (0, NONE, NONE),
        StepKind::Branch { then_step, else_step, .. } => (1, *then_step, *else_step),
        _ => (2, NONE, NONE),
    }
}

/// Every `Loc::Flags` write is `Sub(a, b)`, `Add(a, b)`, `Mul(a, b)`, `InFlags` or a clobber (`NONE`).
pub fn flags_shape_ok(ar: &Arena, ws: &[Write]) -> bool {
    let mut ok = true;
    let mut w = 0;
    while w < ws.len() && ok {
        ok = flags_write_ok(ar, &ws[w]);
        w += 1;
    }
    ok
}

/// One write of `flags_shape_ok` (loop-free so Aeneas can join its branches).
fn flags_write_ok(ar: &Arena, wr: &Write) -> bool {
    if wr.loc != Loc::Flags || wr.val == NONE {
        return true;
    }
    if (wr.val as usize) >= ar.nodes.len() {
        return false;
    }
    let n = ar.get(wr.val);
    match n {
        Node::Sub(_, _) => true,
        Node::Add(_, _) => true,
        Node::Mul(_, _) => true,
        _ => n == crate::certcheck_mach::in_flags(),
    }
}

/// An `in_mem` read width the machine has: 1, 2, 4 or 8 bytes (loop-free, so the extraction
/// types it as a `Bool`).
fn mem_width_ok(w: u8) -> bool {
    w == 1 || w == 2 || w == 4 || w == 8
}

/// Is `t` a step index after `i` within `n` steps?
fn fwd(t: u32, i: usize, n: usize) -> bool {
    t != NONE && (t as usize) > i && (t as usize) < n
}
