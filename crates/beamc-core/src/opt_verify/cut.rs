//! Route B cut-point validator (LV cutsim interface v0.2 §2): certificate types and the
//! structural check of a certificate against the pass input `f` and output `g`.
//!
//! A certificate pairs *cut* blocks of `g` with blocks of `f` (`cuts`), lists every path of
//! `g` from a cut to the next cut or to an exit together with the walk of `f` it simulates
//! (`paths`), and states at every cut the relation between `g`'s values and `f`'s (`inv`).
//! Certificates are **untrusted** (they come from `derive` through an adapter, or from
//! `identity_cert`): every claim is checked, and a wrong certificate only makes the validator
//! reject (keep `f`).
//!
//! This file is the structural part (R1):
//! * the entry pair `(0, 0)` is a cut; every reachable `g` block with two or more incoming
//!   edges is a cut, so the non-cut blocks between two cuts form trees and the paths from a cut
//!   are found without search;
//! * every path is a chain of `g` edges from a cut through non-cut blocks, ending at an edge
//!   into a cut or at an exit terminator; its `f` walk is a chain of `f` edges (blocks may
//!   repeat: unroll), starting at the start cut's `f` block and ending as `end` says;
//! * the paths cover every edge of every block they visit exactly where it ends a path, and
//!   no path is listed twice;
//! * invariant entries are sorted, in range and acyclic;
//! * no cycle of cuts consists only of paths with an empty `f` walk (stutter paths), so the
//!   simulation's rank can decrease on `g` alone between two moves of `f`.
//!
//! Obligations of the symbolic part (R2), stated here because the certificate's meaning rests
//! on them:
//! * a `g` value read at a cut and not listed in its `eqs` stands for the `f` value of the same
//!   id only if that `f` value is available at the cut's `f` block (its definition dominates
//!   the block, or it is one of the block's parameters, or it is defined by a constant
//!   instruction); otherwise the path is rejected (the certificate must list it);
//! * every `f` value an `eqs` entry references is available at the cut's `f` block in the same
//!   sense;
//! * a path ending in `PathEnd::Exit` ends with exit terminators of the same kind on both sides
//!   (return / raise / tail call / unreachable) whose operand symbols are equal.
//!
//! `validate_cut` (the certified path's entry, R4) runs, in order: the size bounds of `f` and
//! `g` (`opt_verify::size_ok`, and `ssa::verify::segment_list_len(g) < 2^32`, the bound the
//! segment graph's `u32` indices need), `verify_code` on the blocks of `f` and of `g` reachable
//! from their entries over every edge kind (`ssa::verify::verify_code_reachable`: a dead block
//! is never entered; the final program is still verified in full before lowering) (`REJECT_SIZE`, `REJECT_VERIFY`); `check_structure`; the facts: every `inv.facts` entry `(v, fact)` must equal
//! `facts.vals[f.id][v]` of the `facts::check` result of the stage input (`REJECT_FACT`; a
//! function outside `facts.accepted` has only `Any` rows), and when the stage input has a
//! `TypeTest Float` (`input_has_float_test`, computed once per stage) a certificate with any
//! fact entry is rejected (`REJECT_FLOAT_GATE`: a `Float` fact does not tell a boxed float from
//! a raw `f64`, so the checker's soundness premise holds vacuously); then the symbolic part.
//!
//! The symbolic part (R2, `opt_verify::sim`: barriers in order, floating instructions by
//! symbol, decisions of `f` implied by the `g` path, the invariants at both ends of a path)
//! runs only on a structurally valid certificate with valid facts.
//!
//! An *arm* of a block is one of its out-edges, numbered as `block_edges` lists them: first the
//! failure edges of its instructions in row order, then the terminator's successors; one past
//! the last edge is the block's exit (its terminator returns, raises, tail-calls or is
//! unreachable).

// Aeneas-subset style (`AGENTS.md`): explicit index loops, `resize` and `push` instead of
// `vec!`, iterator adapters or closures.
#![allow(
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::if_same_then_else,
    clippy::slow_vector_initialization,
    clippy::vec_init_then_push
)]

use crate::ssa::verify::{instr_edge, term_succs};
use crate::ssa::{BlockId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValType};
use crate::witness::ValFact;
use alloc::vec::Vec;

use super::{size_ok, INDEX_LIMIT, REJECT_SIZE, REJECT_VERIFY, VALID};
use crate::opt::facts::Facts;
use crate::ssa::verify::{segment_list_len, verify_code_reachable, VERIFY_OK};

/// The cut list is unsorted, out of range, or lacks the entry pair.
pub const REJECT_CUTS: u8 = 9;
/// A reachable `g` block with several incoming edges is not a cut.
pub const REJECT_CUT_MISSING: u8 = 10;
/// A path is not a chain of edges of its function, or ends wrongly.
pub const REJECT_PATH: u8 = 11;
/// The paths do not cover the edges of the blocks they visit exactly once.
pub const REJECT_COVER: u8 = 12;
/// An invariant entry is unsorted, out of range or cyclic.
pub const REJECT_INV: u8 = 13;
/// Some cycle of cuts consists only of paths with an empty `f` walk (`g` could loop while `f`
/// never moves: no rank for the simulation).
pub const REJECT_STUTTER_CYCLE: u8 = 14;
/// A fact entry is not exactly `f`'s row of the verified facts table (G4).
pub const REJECT_FACT: u8 = 15;
/// The stage input has a `TypeTest Float` and the certificate states facts (Float gate).
pub const REJECT_FLOAT_GATE: u8 = 16;
/// The symbolic part (R2) is not implemented yet: nothing beyond the structure is checked, so
/// nothing is accepted.
pub const REJECT_PENDING: u8 = 17;
/// A `PathEnd::Infeasible` path's failure is not contradicted by the start cut's facts (or the
/// check is not implemented yet: R4).
pub const REJECT_INFEASIBLE: u8 = 25;
/// The stage produced no certificate (`opt::rewrite::take_cut`).
pub const REJECT_NO_CERT: u8 = 26;
/// E⁺ emission (`emit`): the engine accepted, but its run left no usable `cut_rank` or trace.
pub const REJECT_RANK: u8 = 27;

pub const NONE: u32 = u32::MAX;

/// A value of `f`, as `g` holds it at a cut (cutsim §2 `ValExpr`). `u32` fields are `f` value
/// ids unless noted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValExpr {
    /// The value itself.
    Val(u32),
    /// The unboxed `I64` of a fixnum term (ReprMap kind 1; `Prim.eval` `unboxI64`).
    UnboxI64(u32),
    /// The term of an unboxed `I64` value (`Prim.eval` `boxI64`).
    BoxI64(u32),
    /// The unboxed `F64` of a float term (ReprMap kind 2; `Prim.eval` `floatUnbox`).
    UnboxF64(u32),
    /// The float term of an unboxed `F64` value (`Prim.eval` `floatBox`).
    BoxF64(u32),
    /// The value `f`'s constant instruction defining this value denotes.
    Const(u32),
    /// Element `k` of a tuple (ReprMap kind 3, sroa_phis).
    TupleField(u32, u32),
    /// Node `n` of `CutCert.pure` (licm: a pure expression over `f` values and constants).
    Pure(u32),
    /// `bs_start_match` of the value (bsm hoist: a match context started from it).
    MatchCtx(u32),
}

/// A leaf of a `PureNode`: an `f` value, an earlier node of `CutCert.pure`, or an immediate
/// operand (`ssa_sym`'s `Int(n)` node, as `instr_sym` gives `TupleGet`'s index). An `f` value
/// defined by a constant instruction denotes that constant wherever it is referenced (as in
/// `validate_same_cfg`), so a hoisted constant is referenced by its `f` value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Leaf {
    FVal(u32),
    Node(u32),
    Int(i64),
    Absent,
}

/// `op` is an `ssa_sym::ssa::OP_*` value operation of up to two operands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureNode {
    pub op: u16,
    pub a: Leaf,
    pub b: Leaf,
}

/// The relation at one cut pair: `g` value `eqs[i].0` holds `eqs[i].1`; a `g` value not
/// listed whose id `f` also has stands for that `f` value (ids kept by the pass). `facts` are
/// facts of `f` values the symbolic check may assume (G4): entry `(v, fact)` is accepted only
/// if `fact` is exactly `f`'s row `facts.vals[f][v]` of the `facts::check` result passed to
/// `validate_cut` (no numbering of its own).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutInv {
    /// Ascending by `g` value id, no duplicates.
    pub eqs: Vec<(u32, ValExpr)>,
    /// Ascending by `f` value id, no duplicates.
    pub facts: Vec<(u32, ValFact)>,
    /// Reverse pairs `(f v, g u)`: `f`'s `v` is `BoxI64` of `g`'s `u` (unbox: a loop phi the
    /// pass carries unboxed whose `f` value is an integer of `I64` range but not known to be a
    /// fixnum, so `UnboxI64(v)` is not defined on it). Ascending by `f` value id, no
    /// duplicates; `u` is an `I64` value of `g` with no `eqs` entry; never at the entry cut.
    /// At the cut, `u` is a free symbol and `v` denotes `BoxI64` of it; at the end of every
    /// path into the cut, `f`'s `v` must be `BoxI64` of `g`'s `u` (P1 r2 §4c, 12-12).
    pub feqs: Vec<(u32, u32)>,
}

/// Where a path's `f` walk ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathEnd {
    /// At the start of `f` block `b`, which the `g` end cut is paired with.
    Block(u32),
    /// At a self `TailCallDirect` of `f`, re-entering `f` block 0 (tco); the `g` end cut is
    /// paired with block 0.
    SelfTail,
    /// At an exit terminator of `f`, as the `g` path ends at an exit of `g`.
    Exit,
    /// The `g` path cannot be taken (LV 15:07, unbox): its last arm is the failure arm of a `g`
    /// `UnboxI64` / `Prim FloatUnbox` row (the block and arm are the path's last entries, the
    /// row is the one whose failure edge that arm is), into a *dead* block: not the entry, no
    /// parameters, no rows, an `Unreachable` terminator, and every reachable edge into it ends
    /// an `Infeasible` path (LV 15:31: unbox shares one such block per function); a dead block
    /// is never a cut nor required to be one. The `f` walk is empty. The
    /// symbolic part must show the failure predicate contradicts the start cut's `inv.facts`
    /// on the row's source: a fixnum `SmallInt` fact for `UnboxI64`, `Float` for `FloatUnbox`,
    /// with the source available at the start cut (R4; until then `REJECT_INFEASIBLE`).
    Infeasible,
}

/// One path of `g` and the walk of `f` it simulates. `g_arms[i]` is the arm taken out of
/// `g_blocks[i]`, `f_arms[i]` the one out of `f_blocks[i]`. An empty `f` walk means `f` does
/// not move (the `g` path is a stutter: unroll's side-exit rollback).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathCert {
    pub g_blocks: Vec<u32>,
    pub g_arms: Vec<u32>,
    pub f_blocks: Vec<u32>,
    pub f_arms: Vec<u32>,
    pub end: PathEnd,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutCert {
    /// `(g block, f block)`, ascending by `g` block, no duplicate `g` block.
    pub cuts: Vec<(u32, u32)>,
    pub paths: Vec<PathCert>,
    /// Parallel to `cuts`.
    pub inv: Vec<CutInv>,
    pub pure: Vec<PureNode>,
}

/// Out-edges of a block, in arm order (failure edges of its rows, then the terminator's).
pub fn block_edges(b: &SsaBlock) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < b.instrs.len() {
        match instr_edge(&b.instrs[k]) {
            Some(t) => out.push(t.0),
            None => {}
        }
        k += 1;
    }
    let mut ts: Vec<(BlockId, usize)> = Vec::new();
    term_succs(&b.term, &mut ts);
    k = 0;
    while k < ts.len() {
        out.push(ts[k].0 .0);
        k += 1;
    }
    out
}

/// Does the terminator leave the function (no successor block)?
pub fn is_exit(t: &SsaTerm) -> bool {
    match t {
        SsaTerm::Jump { .. } | SsaTerm::Branch { .. } | SsaTerm::Switch { .. } => false,
        _ => true,
    }
}

fn is_self_tail(f: &SsaFunction, t: &SsaTerm) -> bool {
    match t {
        SsaTerm::TailCallDirect { callee, .. } => callee.0 == f.id.0,
        _ => false,
    }
}

/// Number of arms of block `b`: its edges, plus one exit arm when its terminator is an exit.
fn arm_count(b: &SsaBlock, edges: usize) -> usize {
    if is_exit(&b.term) {
        edges + 1
    } else {
        edges
    }
}

/// Index of the cut whose `g` block is `gb`, or `NONE` (`cuts` ascending by `g` block).
pub fn find_cut(cuts: &[(u32, u32)], gb: u32) -> u32 {
    let mut lo = 0;
    let mut hi = cuts.len();
    let mut found = NONE;
    while lo < hi && found == NONE {
        let mid = lo + (hi - lo) / 2;
        if cuts[mid].0 == gb {
            found = mid as u32;
        } else if cuts[mid].0 < gb {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    found
}

/// Edge lists of every block of a function and the offsets of their arms in one flat array
/// (`base[b] + arm`).
struct Edges {
    edges: Vec<Vec<u32>>,
    base: Vec<usize>,
    total: usize,
}

fn edges_of(f: &SsaFunction) -> Edges {
    let mut edges: Vec<Vec<u32>> = Vec::with_capacity(f.blocks.len());
    let mut base: Vec<usize> = Vec::with_capacity(f.blocks.len());
    let mut total = 0;
    let mut b = 0;
    while b < f.blocks.len() {
        let e = block_edges(&f.blocks[b]);
        base.push(total);
        total += arm_count(&f.blocks[b], e.len());
        edges.push(e);
        b += 1;
    }
    Edges { edges, base, total }
}

/// Blocks of `g` reachable from block 0, and the number of edges into each from reachable
/// blocks.
fn reach_and_indegree(g: &SsaFunction, e: &Edges) -> (Vec<bool>, Vec<u32>) {
    let n = g.blocks.len();
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(n, false);
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(n, 0);
    let mut work: Vec<u32> = Vec::new();
    if n > 0 {
        seen[0] = true;
        work.push(0);
    }
    let mut w = 0;
    while w < work.len() {
        let b = work[w] as usize;
        let es = &e.edges[b];
        let mut k = 0;
        while k < es.len() {
            let t = es[k] as usize;
            if t < n {
                indeg[t] += 1;
                if !seen[t] {
                    seen[t] = true;
                    work.push(t as u32);
                }
            }
            k += 1;
        }
        w += 1;
    }
    (seen, indeg)
}

fn cuts_ok(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u8 {
    let mut code = VALID;
    if c.inv.len() != c.cuts.len() {
        code = REJECT_CUTS;
    }
    let mut i = 0;
    while i < c.cuts.len() && code == VALID {
        let (gb, fb) = c.cuts[i];
        if gb as usize >= g.blocks.len() || fb as usize >= f.blocks.len() {
            code = REJECT_CUTS;
        } else if i > 0 && c.cuts[i - 1].0 >= gb {
            code = REJECT_CUTS;
        }
        i += 1;
    }
    if code == VALID {
        let e = find_cut(&c.cuts, 0);
        if e == NONE || c.cuts[e as usize].1 != 0 {
            code = REJECT_CUTS;
        }
    }
    code
}

/// Check one walk of `fun` (the `g` path or the `f` walk): consecutive blocks joined by the
/// named arms. Returns the target of the last arm (`NONE` for an exit arm, `NONE - 1` for an
/// invalid walk).
fn walk(fun: &SsaFunction, e: &Edges, blocks: &[u32], arms: &[u32]) -> u32 {
    let bad = NONE - 1;
    if blocks.len() != arms.len() || blocks.is_empty() {
        return bad;
    }
    let mut ok = true;
    let mut last = bad;
    let mut i = 0;
    while i < blocks.len() && ok {
        let b = blocks[i] as usize;
        if b >= fun.blocks.len() {
            ok = false;
        } else {
            let es = &e.edges[b];
            let a = arms[i] as usize;
            let tgt = if a < es.len() {
                es[a]
            } else if a == es.len() && is_exit(&fun.blocks[b].term) {
                NONE
            } else {
                bad
            };
            if tgt == bad {
                ok = false;
            } else if i + 1 < blocks.len() {
                if tgt != blocks[i + 1] {
                    ok = false;
                }
            } else {
                last = tgt;
            }
        }
        i += 1;
    }
    if ok {
        last
    } else {
        bad
    }
}

fn path_ok(f: &SsaFunction, g: &SsaFunction, ef: &Edges, eg: &Edges, c: &CutCert, p: &PathCert) -> u8 {
    let bad = NONE - 1;
    let gt = walk(g, eg, &p.g_blocks, &p.g_arms);
    if gt == bad {
        return REJECT_PATH;
    }
    let start = find_cut(&c.cuts, p.g_blocks[0]);
    if start == NONE {
        return REJECT_PATH;
    }
    // Interior blocks are not cuts.
    if interior_cut(c, &p.g_blocks) {
        return REJECT_PATH;
    }
    if p.end == PathEnd::Infeasible {
        return infeasible_ok(g, eg, p, gt);
    }
    let f_start = c.cuts[start as usize].1;
    // Where `f` must be when the path ends: the `f` block of the `g` end cut, or an exit.
    let f_goal = if gt == NONE {
        NONE
    } else {
        let ec = find_cut(&c.cuts, gt);
        if ec == NONE {
            return REJECT_PATH;
        }
        c.cuts[ec as usize].1
    };
    if p.f_blocks.is_empty() {
        // `f` stays at `f_start`: only a path into a cut paired with the same block.
        return match p.end {
            PathEnd::Block(fb) => {
                if p.f_arms.is_empty() && gt != NONE && fb == f_start && f_goal == fb {
                    VALID
                } else {
                    REJECT_PATH
                }
            }
            _ => REJECT_PATH,
        };
    }
    if p.f_blocks[0] != f_start {
        return REJECT_PATH;
    }
    let ft = walk(f, ef, &p.f_blocks, &p.f_arms);
    if ft == bad {
        return REJECT_PATH;
    }
    let last_f = p.f_blocks[p.f_blocks.len() - 1] as usize;
    let ok = match p.end {
        PathEnd::Block(fb) => gt != NONE && ft == fb && f_goal == fb,
        PathEnd::SelfTail => gt != NONE && ft == NONE && is_self_tail(f, &f.blocks[last_f].term) && f_goal == 0,
        PathEnd::Exit => gt == NONE && ft == NONE,
        PathEnd::Infeasible => false,
    };
    if ok {
        VALID
    } else {
        REJECT_PATH
    }
}

/// Is some block after the first a cut?
fn interior_cut(c: &CutCert, blocks: &[u32]) -> bool {
    let mut found = false;
    let mut i = 1;
    while i < blocks.len() && !found {
        if find_cut(&c.cuts, blocks[i]) != NONE {
            found = true;
        }
        i += 1;
    }
    found
}

/// Structure of a `PathEnd::Infeasible` path (`PathEnd` docs); `gt` is its last arm's target.
fn infeasible_ok(g: &SsaFunction, eg: &Edges, p: &PathCert, gt: u32) -> u8 {
    if !p.f_blocks.is_empty() || !p.f_arms.is_empty() || gt == NONE {
        return REJECT_PATH;
    }
    let n = p.g_blocks.len();
    let b = p.g_blocks[n - 1] as usize;
    let row = failure_row(&g.blocks[b], p.g_arms[n - 1]);
    if row == NONE || !unbox_row(&g.blocks[b].instrs[row as usize]) {
        return REJECT_PATH;
    }
    // Every other reachable incoming edge must be certified `Infeasible` too (`dead_ok`).
    if gt != 0 && dead_block(&g.blocks[gt as usize]) && (gt as usize) < eg.edges.len() {
        VALID
    } else {
        REJECT_PATH
    }
}

/// No parameters, no rows, an `Unreachable` terminator.
fn dead_block(t: &SsaBlock) -> bool {
    t.params.is_empty()
        && t.instrs.is_empty()
        && match t.term {
            SsaTerm::Unreachable => true,
            _ => false,
        }
}

/// Targets of `Infeasible` paths (the blocks they declare dead), and the arm slots
/// (`base[b] + arm`) those paths end with. Paths whose walk is invalid are skipped (`path_ok`
/// rejects them).
fn infeasible_targets(g: &SsaFunction, eg: &Edges, c: &CutCert) -> (Vec<bool>, Vec<bool>) {
    let mut dead: Vec<bool> = Vec::new();
    dead.resize(g.blocks.len(), false);
    let mut slots: Vec<bool> = Vec::new();
    slots.resize(eg.total, false);
    let mut p = 0;
    while p < c.paths.len() {
        mark_dead(g, eg, &c.paths[p], &mut dead, &mut slots);
        p += 1;
    }
    (dead, slots)
}

/// Marks the target and the final arm slot of `q` when it is a valid `Infeasible` path.
fn mark_dead(g: &SsaFunction, eg: &Edges, q: &PathCert, dead: &mut [bool], slots: &mut [bool]) {
    if q.end != PathEnd::Infeasible {
        return;
    }
    let t = walk(g, eg, &q.g_blocks, &q.g_arms);
    if t >= NONE - 1 || (t as usize) >= dead.len() {
        return;
    }
    let n = q.g_blocks.len();
    let lb = q.g_blocks[n - 1] as usize;
    dead[t as usize] = true;
    slots[eg.base[lb] + q.g_arms[n - 1] as usize] = true;
}

/// Every reachable edge into a declared-dead block ends an `Infeasible` path.
fn dead_ok(g: &SsaFunction, eg: &Edges, reach: &[bool], dead: &[bool], slots: &[bool]) -> bool {
    let mut ok = true;
    let mut x = 0;
    while x < g.blocks.len() && ok {
        if reach[x] {
            ok = dead_edges_ok(eg, dead, slots, x);
        }
        x += 1;
    }
    ok
}

fn dead_edges_ok(eg: &Edges, dead: &[bool], slots: &[bool], x: usize) -> bool {
    let es = &eg.edges[x];
    let mut ok = true;
    let mut a = 0;
    while a < es.len() && ok {
        let t = es[a] as usize;
        if t < dead.len() && dead[t] && !slots[eg.base[x] + a] {
            ok = false;
        }
        a += 1;
    }
    ok
}

/// The row whose failure edge is arm `arm` of `b`, or `NONE` (a terminator arm).
pub fn failure_row(b: &SsaBlock, arm: u32) -> u32 {
    let mut seen: u32 = 0;
    let mut row = NONE;
    let mut k = 0;
    while k < b.instrs.len() && row == NONE {
        match instr_edge(&b.instrs[k]) {
            Some(_) => {
                if seen == arm {
                    row = k as u32;
                }
                seen += 1;
            }
            None => {}
        }
        k += 1;
    }
    row
}

fn unbox_row(ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::UnboxI64 { .. } => true,
        SsaInstr::Prim { op: PrimOp::FloatUnbox, fail: Some(_), .. } => true,
        _ => false,
    }
}

/// Every arm of every `g` block a path visits ends exactly one path when its target is a cut
/// or an exit, and is followed by some path otherwise; every reachable cut starts a path.
fn cover_ok(g: &SsaFunction, eg: &Edges, c: &CutCert, reach: &[bool]) -> u8 {
    // 0: unused, 1: used inside a path, 2: ends one path.
    let mut used: Vec<u8> = Vec::new();
    used.resize(eg.total, 0);
    let mut visited: Vec<bool> = Vec::new();
    visited.resize(g.blocks.len(), false);
    let mut code = VALID;
    let mut p = 0;
    while p < c.paths.len() && code == VALID {
        let path = &c.paths[p];
        let n = path.g_blocks.len();
        let mut i = 0;
        while i < n && code == VALID {
            let b = path.g_blocks[i] as usize;
            visited[b] = true;
            let slot = eg.base[b] + path.g_arms[i] as usize;
            if i + 1 == n {
                if used[slot] != 0 {
                    code = REJECT_COVER;
                }
                used[slot] = 2;
            } else {
                if used[slot] == 2 {
                    code = REJECT_COVER;
                }
                used[slot] = 1;
            }
            i += 1;
        }
        p += 1;
    }
    let mut b = 0;
    while b < g.blocks.len() && code == VALID {
        if reach[b] && find_cut(&c.cuts, b as u32) != NONE && !visited[b] {
            code = REJECT_COVER;
        }
        if visited[b] {
            let n = arm_count(&g.blocks[b], eg.edges[b].len());
            let mut a = 0;
            while a < n && code == VALID {
                if used[eg.base[b] + a] == 0 {
                    code = REJECT_COVER;
                }
                a += 1;
            }
        }
        b += 1;
    }
    code
}

fn fval_ok(f: &SsaFunction, v: u32) -> bool {
    (v as usize) < f.val_types.len()
}

fn leaf_ok(f: &SsaFunction, l: &Leaf, before: usize) -> bool {
    match l {
        Leaf::FVal(v) => fval_ok(f, *v),
        Leaf::Node(n) => (*n as usize) < before,
        Leaf::Int(_) | Leaf::Absent => true,
    }
}

fn expr_ok(f: &SsaFunction, c: &CutCert, e: &ValExpr) -> bool {
    match e {
        ValExpr::Val(v)
        | ValExpr::UnboxI64(v)
        | ValExpr::BoxI64(v)
        | ValExpr::UnboxF64(v)
        | ValExpr::BoxF64(v)
        | ValExpr::Const(v)
        | ValExpr::TupleField(v, _)
        | ValExpr::MatchCtx(v) => fval_ok(f, *v),
        ValExpr::Pure(n) => (*n as usize) < c.pure.len(),
    }
}

/// `inv[i].feqs`: strictly ascending `f` values of type `Term`, `g` values of type `I64` with
/// no `eqs` entry, none at the entry cut (whose relation is positional).
pub fn feqs_ok(f: &SsaFunction, g: &SsaFunction, c: &CutCert, i: usize) -> bool {
    let fq = &c.inv[i].feqs;
    let mut ok = fq.is_empty() || c.cuts[i].0 != 0;
    let mut k = 0;
    while k < fq.len() && ok {
        let (v, u) = fq[k];
        if !fval_ok(f, v)
            || (u as usize) >= g.val_types.len()
            || f.val_types[v as usize] != ValType::Term
            || g.val_types[u as usize] != ValType::I64
            || (k > 0 && fq[k - 1].0 >= v)
            || has_eq(&c.inv[i].eqs, u)
        {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn has_eq(eqs: &[(u32, ValExpr)], u: u32) -> bool {
    let mut k = 0;
    let mut found = false;
    while k < eqs.len() && !found {
        found = eqs[k].0 == u;
        k += 1;
    }
    found
}

fn inv_ok(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u8 {
    let mut code = VALID;
    let mut n = 0;
    while n < c.pure.len() && code == VALID {
        if !leaf_ok(f, &c.pure[n].a, n) || !leaf_ok(f, &c.pure[n].b, n) {
            code = REJECT_INV;
        }
        n += 1;
    }
    let mut i = 0;
    while i < c.inv.len() && code == VALID {
        let inv = &c.inv[i];
        let mut k = 0;
        while k < inv.eqs.len() && code == VALID {
            let gv = inv.eqs[k].0;
            let e = &inv.eqs[k].1;
            if gv as usize >= g.val_types.len() || (k > 0 && inv.eqs[k - 1].0 >= gv) || !expr_ok(f, c, e) {
                code = REJECT_INV;
            }
            k += 1;
        }
        k = 0;
        while k < inv.facts.len() && code == VALID {
            let v = inv.facts[k].0;
            if !fval_ok(f, v) || (k > 0 && inv.facts[k - 1].0 >= v) {
                code = REJECT_INV;
            }
            k += 1;
        }
        if !feqs_ok(f, g, c, i) {
            code = REJECT_INV;
        }
        i += 1;
    }
    code
}

/// The structural check (module docs): `VALID` or a `REJECT_*` code.
pub fn check_structure(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u8 {
    let mut code = cuts_ok(f, g, c);
    if code != VALID {
        return code;
    }
    let ef = edges_of(f);
    let eg = edges_of(g);
    let (reach, indeg) = reach_and_indegree(g, &eg);
    // Blocks declared dead by `Infeasible` paths are not joins (they are never entered).
    let (dead, slots) = infeasible_targets(g, &eg, c);
    let mut b = 0;
    while b < g.blocks.len() && code == VALID {
        if reach[b] && indeg[b] >= 2 && !dead[b] && find_cut(&c.cuts, b as u32) == NONE {
            code = REJECT_CUT_MISSING;
        }
        b += 1;
    }
    let mut p = 0;
    while p < c.paths.len() && code == VALID {
        code = path_ok(f, g, &ef, &eg, c, &c.paths[p]);
        p += 1;
    }
    if code == VALID && !dead_ok(g, &eg, &reach, &dead, &slots) {
        code = REJECT_PATH;
    }
    if code == VALID {
        code = cover_ok(g, &eg, c, &reach);
    }
    if code == VALID {
        code = inv_ok(f, g, c);
    }
    if code == VALID && stutter_cycle(g, &eg, c) {
        code = REJECT_STUTTER_CYCLE;
    }
    code
}

/// Is there a cycle of cuts made only of paths with an empty `f` walk? (Kahn's algorithm on
/// the graph of such paths, start cut -> end cut: a cycle leaves nodes never freed.)
fn stutter_cycle(g: &SsaFunction, eg: &Edges, c: &CutCert) -> bool {
    let n = c.cuts.len();
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(n, 0);
    let mut from: Vec<u32> = Vec::new();
    let mut to: Vec<u32> = Vec::new();
    let mut p = 0;
    while p < c.paths.len() {
        let path = &c.paths[p];
        if path.f_blocks.is_empty() {
            // A structurally valid stutter path ends at a cut (`PathEnd::Block`).
            let a = find_cut(&c.cuts, path.g_blocks[0]);
            let tgt = walk(g, eg, &path.g_blocks, &path.g_arms);
            let b = if tgt >= NONE - 1 { NONE } else { find_cut(&c.cuts, tgt) };
            if a != NONE && b != NONE {
                from.push(a);
                to.push(b);
                indeg[b as usize] += 1;
            }
        }
        p += 1;
    }
    let mut work: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < n {
        if indeg[i] == 0 {
            work.push(i as u32);
        }
        i += 1;
    }
    let mut freed = 0;
    let mut w = 0;
    while w < work.len() {
        let x = work[w];
        freed += 1;
        let mut e = 0;
        while e < from.len() {
            if from[e] == x {
                let y = to[e] as usize;
                indeg[y] -= 1;
                if indeg[y] == 0 {
                    work.push(y as u32);
                }
            }
            e += 1;
        }
        w += 1;
    }
    freed < n
}

/// `(start cut, end cut)` of a stutter path (empty `f` walk) for `cut_rank`; end `NONE` when
/// `path` is not one or ends at no cut.
fn stutter_edge(g: &SsaFunction, eg: &Edges, c: &CutCert, path: &PathCert) -> (u32, u32) {
    let stutter = path.f_blocks.is_empty() & !path.g_blocks.is_empty();
    let mut a = NONE;
    let mut b = NONE;
    if stutter {
        a = find_cut(&c.cuts, path.g_blocks[0]);
        // `SelfTail` ends at the entry cut; `Exit` / `Infeasible` end at no cut.
        b = rank_end(g, eg, c, path);
    }
    if a == NONE {
        b = NONE;
    }
    (a, b)
}

/// Per path, the cut it ends at (`Block`: the cut of `g`'s end edge target; `SelfTail`: the
/// entry cut; `NONE` otherwise).
pub fn path_end_cuts(g: &SsaFunction, c: &CutCert) -> Vec<u32> {
    let eg = edges_of(g);
    let mut out: Vec<u32> = Vec::with_capacity(c.paths.len());
    let mut p = 0;
    while p < c.paths.len() {
        out.push(rank_end(g, &eg, c, &c.paths[p]));
        p += 1;
    }
    out
}

/// The cut a stutter path ends at for `cut_rank` (`NONE`: none).
fn rank_end(g: &SsaFunction, eg: &Edges, c: &CutCert, path: &PathCert) -> u32 {
    let self_tail = path.end == PathEnd::SelfTail;
    let block = matches!(path.end, PathEnd::Block(_));
    let mut r = NONE;
    if self_tail {
        r = find_cut(&c.cuts, 0);
    }
    if block {
        let tgt = walk(g, eg, &path.g_blocks, &path.g_arms);
        if tgt < NONE - 1 {
            r = find_cut(&c.cuts, tgt);
        }
    }
    r
}

/// `cut_rank` (E⁺ certificate, LV 20:02): per cut, the length of the longest chain of paths with
/// an empty `f` walk starting there, so every such path `a -> b` has `rank[b] < rank[a]` (the
/// checker's termination measure, no search). Empty when those paths form a cycle (the
/// structure check already rejects that, `REJECT_STUTTER_CYCLE`).
pub fn cut_rank(g: &SsaFunction, c: &CutCert) -> Vec<u32> {
    let eg = edges_of(g);
    let n = c.cuts.len();
    let mut from: Vec<u32> = Vec::new();
    let mut to: Vec<u32> = Vec::new();
    let mut p = 0;
    while p < c.paths.len() {
        let (a, b) = stutter_edge(g, &eg, c, &c.paths[p]);
        if b != NONE {
            from.push(a);
            to.push(b);
        }
        p += 1;
    }
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(n, 0);
    let mut e = 0;
    while e < to.len() {
        indeg[to[e] as usize] += 1;
        e += 1;
    }
    // Kahn order (start cut before end cut), then ranks in reverse order.
    let mut order: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < n {
        if indeg[i] == 0 {
            order.push(i as u32);
        }
        i += 1;
    }
    let mut w = 0;
    while w < order.len() {
        let x = order[w];
        let mut e = 0;
        while e < from.len() {
            if from[e] == x {
                let y = to[e] as usize;
                indeg[y] -= 1;
                if indeg[y] == 0 {
                    order.push(y as u32);
                }
            }
            e += 1;
        }
        w += 1;
    }
    let mut rank: Vec<u32> = Vec::new();
    if order.len() < n {
        return rank;
    }
    rank.resize(n, 0);
    let mut k = n;
    while k > 0 {
        k -= 1;
        let x = order[k];
        let mut e = 0;
        while e < from.len() {
            if from[e] == x {
                let r = rank[to[e] as usize] + 1;
                if r > rank[x as usize] {
                    rank[x as usize] = r;
                }
            }
            e += 1;
        }
    }
    rank
}

/// The certificate of a CFG-preserving pass: every block is a cut paired with itself, one
/// path per arm of every block, no invariant entries (every value keeps its id).
pub fn identity_cert(f: &SsaFunction) -> CutCert {
    let e = edges_of(f);
    let mut cuts: Vec<(u32, u32)> = Vec::with_capacity(f.blocks.len());
    let mut inv: Vec<CutInv> = Vec::with_capacity(f.blocks.len());
    let mut paths: Vec<PathCert> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        cuts.push((b as u32, b as u32));
        inv.push(CutInv { eqs: Vec::new(), facts: Vec::new(), feqs: Vec::new() });
        let es = &e.edges[b];
        let n = arm_count(&f.blocks[b], es.len());
        let mut a = 0;
        while a < n {
            // An exit arm (a self tail call included) is an exit on both sides.
            let end = if a < es.len() { PathEnd::Block(es[a]) } else { PathEnd::Exit };
            let mut gb: Vec<u32> = Vec::new();
            gb.push(b as u32);
            let mut ga: Vec<u32> = Vec::new();
            ga.push(a as u32);
            paths.push(PathCert { g_blocks: gb.clone(), g_arms: ga.clone(), f_blocks: gb, f_arms: ga, end });
            a += 1;
        }
        b += 1;
    }
    CutCert { cuts, paths, inv, pure: Vec::new() }
}

/// The certified path's validator (module docs, R4). `facts` is the `facts::check` result of
/// the stage input (the program `f` belongs to); `f.id` indexes it.
/// Does `f` have a `TypeTest Float` (`validate_cut`'s `input_has_float_test`)?
pub fn has_float_test(f: &SsaFunction) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() && !found {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() && !found {
            if let SsaInstr::Prim { op: PrimOp::TypeTest(crate::ssa::TypeTest::Float), .. } = &f.blocks[b].instrs[k] {
                found = true;
            }
            k += 1;
        }
        b += 1;
    }
    found
}

/// The facts table `validate_cut` reads for a stage input `f` whose facts are `vals` (one row
/// per `f` value, `facts.vals[f.id]`); `None`: no facts, so a certificate listing any is
/// rejected (`REJECT_FACT`).
pub fn facts_for(f: &SsaFunction, vals: Option<Vec<ValFact>>) -> Facts {
    let mut rows: Vec<Vec<ValFact>> = Vec::new();
    if let Some(v) = vals {
        rows.resize(f.id.0 as usize + 1, Vec::new());
        rows[f.id.0 as usize] = v;
    }
    Facts { vals: rows, rets: Vec::new(), exec: Vec::new(), accepted: crate::opt::util::BitSet::new(0) }
}

pub fn validate_cut(f: &SsaFunction, g: &SsaFunction, cert: &CutCert, facts: &Facts, input_has_float_test: bool) -> u8 {
    if !size_ok(f) || !size_ok(g) || segment_list_len(g) > INDEX_LIMIT {
        return REJECT_SIZE;
    }
    // Both sides on reachable blocks only (a dead block is never entered). Stage i's `g` is stage
    // i+1's `f`, so the chain shares one invariant; the full `verify_code` gate before lowering
    // (`opt::opt_verify_final`) still guarantees the final program in full.
    if verify_code_reachable(f) != VERIFY_OK || verify_code_reachable(g) != VERIFY_OK {
        return REJECT_VERIFY;
    }
    let mut code = check_structure(f, g, cert);
    if code == VALID {
        code = facts_ok(f, cert, facts, input_has_float_test);
    }
    if code == VALID {
        code = super::sim::check_paths(f, g, cert);
    }
    code
}

fn facts_ok(f: &SsaFunction, c: &CutCert, facts: &Facts, float_gate: bool) -> u8 {
    let fi = f.id.0 as usize;
    let mut code = VALID;
    let mut i = 0;
    while i < c.inv.len() && code == VALID {
        let fs = &c.inv[i].facts;
        if float_gate && !fs.is_empty() {
            code = REJECT_FLOAT_GATE;
        }
        let mut k = 0;
        while k < fs.len() && code == VALID {
            let v = fs[k].0 as usize;
            if fi >= facts.vals.len() || v >= facts.vals[fi].len() || facts.vals[fi][v] != fs[k].1 {
                code = REJECT_FACT;
            }
            k += 1;
        }
        i += 1;
    }
    code
}
