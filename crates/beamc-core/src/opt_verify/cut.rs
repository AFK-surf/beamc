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
//! * invariant entries are sorted, in range and acyclic.
//!
//! The symbolic part (R2: barriers in order, floating instructions by symbol, the invariants at
//! both ends of a path) runs only on a structurally valid certificate.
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
use crate::ssa::{BlockId, SsaBlock, SsaFunction, SsaTerm};
use alloc::vec::Vec;

use super::VALID;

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

pub const NONE: u32 = u32::MAX;

/// A value of `f`, as `g` holds it at a cut (cutsim §2 `ValExpr`). `u32` fields are `f` value
/// ids unless noted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValExpr {
    /// The value itself.
    Val(u32),
    /// The unboxed `I64` of a fixnum term (ReprMap kind 1).
    Unbox(u32),
    /// The term of an unboxed `I64` value.
    Box(u32),
    /// The unboxed `F64` of a float term (ReprMap kind 2).
    UnboxF(u32),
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

/// `Fact.kind`: the value is a term holding a small integer (`facts::int_range` is known);
/// `arg` unused (0).
pub const FACT_FIXNUM: u32 = 1;
/// `Fact.kind`: the value is a tuple of arity `arg` (`ValFact::Tuple { arity }`).
pub const FACT_TUPLE_ARITY: u32 = 2;

/// A fact of an `f` value the symbolic check may assume (G4): it must be one `facts::check`
/// has verified for `f`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fact {
    pub val: u32,
    pub kind: u32,
    pub arg: u64,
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
/// facts of `f` values the symbolic check may assume (G4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutInv {
    /// Ascending by `g` value id, no duplicates.
    pub eqs: Vec<(u32, ValExpr)>,
    /// Ascending by `(val, kind)`.
    pub facts: Vec<Fact>,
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
    let mut i = 1;
    while i < p.g_blocks.len() {
        if find_cut(&c.cuts, p.g_blocks[i]) != NONE {
            return REJECT_PATH;
        }
        i += 1;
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
    };
    if ok {
        VALID
    } else {
        REJECT_PATH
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
        | ValExpr::Unbox(v)
        | ValExpr::Box(v)
        | ValExpr::UnboxF(v)
        | ValExpr::Const(v)
        | ValExpr::TupleField(v, _)
        | ValExpr::MatchCtx(v) => fval_ok(f, *v),
        ValExpr::Pure(n) => (*n as usize) < c.pure.len(),
    }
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
            let x = &inv.facts[k];
            let kind_ok = x.kind == FACT_FIXNUM || x.kind == FACT_TUPLE_ARITY;
            let sorted = k == 0
                || inv.facts[k - 1].val < x.val
                || (inv.facts[k - 1].val == x.val && inv.facts[k - 1].kind < x.kind);
            if !fval_ok(f, x.val) || !kind_ok || !sorted {
                code = REJECT_INV;
            }
            k += 1;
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
    let mut b = 0;
    while b < g.blocks.len() && code == VALID {
        if reach[b] && indeg[b] >= 2 && find_cut(&c.cuts, b as u32) == NONE {
            code = REJECT_CUT_MISSING;
        }
        b += 1;
    }
    let mut p = 0;
    while p < c.paths.len() && code == VALID {
        code = path_ok(f, g, &ef, &eg, c, &c.paths[p]);
        p += 1;
    }
    if code == VALID {
        code = cover_ok(g, &eg, c, &reach);
    }
    if code == VALID {
        code = inv_ok(f, g, c);
    }
    code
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
        inv.push(CutInv { eqs: Vec::new(), facts: Vec::new() });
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
