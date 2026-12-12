//! Cut-point certificates (`cut::CutCert`) for the CFG-changing passes, built from the hints
//! `derive` recovers from a pass's input `f` and output `g` (cutsim interface v0.2 §2).
//!
//! Like the hints, a certificate is **untrusted**: `cut::check_structure` and the symbolic
//! check verify every claim, and a wrong or missing certificate only makes the validator keep
//! `f`. Nothing here is proved; it exists so the validator does not search.
//!
//! Every pass is described by one *correspondence* per `g` block (`Corr`): which `f` block(s)
//! it runs, and how its arms map to `f` arms. From it, `build` takes the cuts the structural
//! check requires (the entry and every reachable `g` block with two or more incoming edges),
//! pairs each with its `f` block, and enumerates the paths of `g` from every cut through
//! non-cut blocks (which form trees, so the enumeration is linear in the number of arms) to
//! the next cut or an exit, each with the `f` walk the correspondence gives. Invariants are
//! empty (every value keeps its id) except where a pass gives a `g` value a meaning `f` does
//! not have at that point yet: tco's fresh entry parameters and licm's hoisted values.
//!
//! `g` is untrusted: every index taken from it is range-checked, and an unexpected shape
//! returns `None` (no certificate) rather than a partial one.

// Aeneas-subset style (`AGENTS.md`): explicit index loops, `resize` / `push`, no closures.
#![allow(
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::slow_vector_initialization,
    clippy::collapsible_match
)]

use super::cut::{
    block_edges, failure_row, find_cut, is_exit, CutCert, CutInv, Leaf, PathCert, PathEnd, PureNode, ValExpr, NONE,
};
use super::hints::Hints;
use crate::opt::cfg;
use crate::opt::facts::{int_range, Facts};
use crate::witness::ValFact;
use crate::ssa::verify::{instr_defs, instr_uses};
use crate::ssa::{PrimOp, SsaFunction, SsaInstr, ValId};
use crate::ssa_sym::ssa::{instr_sym, Kind};
use crate::ssa_sym::sym::{Arena, Node};
use alloc::vec::Vec;

/// What one `g` block runs of `f`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Corr {
    /// `f` block `fb`, arm for arm (instructions without edges may have moved in or out).
    Same(u32),
    /// The `f` blocks of a `merge_blocks` chain, `Jump` to `Jump`: the `g` block's failure
    /// edges are the chain's in order, its terminator the last block's.
    Chain(Vec<u32>),
    /// `f` block `fb` whose self tail call `g` turned into a `Jump` to the loop header (tco):
    /// the failure arms are `fb`'s, the `Jump` arm is `fb`'s exit arm, ending `SelfTail`.
    SelfTail(u32),
    /// A forwarding block `f` does not have (licm preheader, tco entry): `f` does not move;
    /// as a cut it is paired with `f` block `fb` (where `f` is when `g` enters it).
    Forward(u32),
    /// `f` block `fb` with its arms renumbered: `g` arm `a` is `f` arm `map[a]` (`NONE`: no
    /// counterpart; `INFEASIBLE`: the failure arm of an unbox row `g` added, ending a
    /// `PathEnd::Infeasible` path). The CFG-preserving stages whose rewrites drop failure edges (an
    /// instruction proven not to fail), swap a `Branch`'s arms (canon_cmps) or prune one
    /// (fold).
    Arms(u32, Vec<u32>),
    /// bsm `hoist_starts`: `f` block `fb`, a predecessor of the loop header `h`, to which `g`
    /// appended `BsStartMatch` as failure arm `k` (`fb`'s failure arm count). `g` arms below `k`
    /// are `fb`'s; arm `k` (the hoisted start fails) is `f`'s walk through `fb`'s `Jump` and
    /// `h`'s start failing (arm 0 of `h`: only edgeless markers precede the start); arm `k + 1`
    /// is `fb`'s `Jump`.
    Hoist(u32, u32, u32),
    /// unroll's group body `B4` (integer loop without side exits): its one arm, the `Jump` back
    /// to the guard `H4`, is `K` trips of `f`'s loop: `(h, arm into b)`, `(b, Jump)` repeated.
    /// `(h, b, arm of h into b, K)`.
    Unrolled(u32, u32, u32, u32),
    /// No counterpart (an unreachable or emptied block; never on a path).
    Absent,
}

/// Arm-map entry of an infeasible `g` failure arm (`Corr::Arms`).
pub const INFEASIBLE: u32 = u32::MAX - 1;

/// The source of an unbox row (`UnboxI64`, `Prim FloatUnbox` with a failure edge), or `NONE`.
fn unbox_src(ins: &SsaInstr) -> u32 {
    match ins {
        SsaInstr::UnboxI64 { src, .. } => src.0,
        SsaInstr::Prim { op: PrimOp::FloatUnbox, args, fail: Some(_), .. } => {
            if args.len() == 1 {
                args[0].0
            } else {
                NONE
            }
        }
        _ => NONE,
    }
}

/// `f` block a cut at `g` block `c` is paired with.
fn pair_of(corr: &[Corr], c: usize) -> u32 {
    match &corr[c] {
        Corr::Same(fb) | Corr::SelfTail(fb) | Corr::Forward(fb) | Corr::Arms(fb, _) | Corr::Hoist(fb, _, _) | Corr::Unrolled(fb, _, _, _) => *fb,
        Corr::Chain(ch) => {
            if ch.is_empty() {
                NONE
            } else {
                ch[0]
            }
        }
        Corr::Absent => NONE,
    }
}

/// Number of failure edges of a block (its edges minus the terminator's successors).
fn fail_count(f: &SsaFunction, b: usize) -> u32 {
    let mut n = 0;
    let mut k = 0;
    while k < f.blocks[b].instrs.len() {
        if crate::ssa::verify::instr_edge(&f.blocks[b].instrs[k]).is_some() {
            n += 1;
        }
        k += 1;
    }
    n
}

/// The `f` steps `(block, arm)` of `g` block `gb`'s arm `a`, appended to `fb` / `fa`.
/// Returns false when the correspondence cannot place the arm.
fn f_steps(f: &SsaFunction, corr: &[Corr], gb: usize, a: u32, fb: &mut Vec<u32>, fa: &mut Vec<u32>) -> bool {
    match &corr[gb] {
        Corr::Same(b) => {
            if (*b as usize) >= f.blocks.len() {
                return false;
            }
            fb.push(*b);
            fa.push(a);
            true
        }
        Corr::SelfTail(b) => {
            if (*b as usize) >= f.blocks.len() {
                return false;
            }
            let nf = fail_count(f, *b as usize);
            if a > nf {
                return false;
            }
            // Arm `nf` is `g`'s `Jump` and `f`'s exit arm (a tail call has no successor).
            fb.push(*b);
            fa.push(a);
            true
        }
        Corr::Arms(b, map) => {
            if (*b as usize) >= f.blocks.len() || (a as usize) >= map.len() || map[a as usize] >= INFEASIBLE {
                return false;
            }
            fb.push(*b);
            fa.push(map[a as usize]);
            true
        }
        Corr::Hoist(b, h, k) => {
            if (*b as usize) >= f.blocks.len() || (*h as usize) >= f.blocks.len() || a > *k + 1 {
                return false;
            }
            fb.push(*b);
            if a < *k {
                fa.push(a);
            } else if a == *k {
                fa.push(*k);
                fb.push(*h);
                fa.push(0);
            } else {
                fa.push(*k);
            }
            true
        }
        Corr::Unrolled(hb, bb, ha, k) => {
            if a != 0 || (*hb as usize) >= f.blocks.len() || (*bb as usize) >= f.blocks.len() {
                return false;
            }
            let ja = fail_count(f, *bb as usize);
            let mut i = 0;
            while i < *k {
                fb.push(*hb);
                fa.push(*ha);
                fb.push(*bb);
                fa.push(ja);
                i += 1;
            }
            true
        }
        Corr::Forward(_) => true,
        Corr::Chain(ch) => {
            let mut i = 0;
            let mut off = 0;
            let mut placed = false;
            let mut ok = true;
            while i < ch.len() && !placed && ok {
                let b = ch[i] as usize;
                if b >= f.blocks.len() {
                    ok = false;
                } else {
                    let nf = fail_count(f, b);
                    let last = i + 1 == ch.len();
                    if a < off + nf || last {
                        fb.push(b as u32);
                        fa.push(a - off);
                        placed = true;
                    } else {
                        // Through `b`'s `Jump` (its only successor) to the next chain block.
                        fb.push(b as u32);
                        fa.push(nf);
                        off += nf;
                    }
                }
                i += 1;
            }
            ok && placed
        }
        Corr::Absent => false,
    }
}

struct Partial {
    /// Index of the cut the path starts at.
    start: usize,
    cur: u32,
    gb: Vec<u32>,
    ga: Vec<u32>,
    fb: Vec<u32>,
    fa: Vec<u32>,
}

/// Cuts, paths and empty invariants from a correspondence (module docs).
pub fn build(f: &SsaFunction, g: &SsaFunction, corr: &[Corr]) -> Option<CutCert> {
    build_with(f, g, corr, None)
}

/// `build`, with the facts an infeasible arm (`INFEASIBLE`) is certified by: its row's source
/// fact goes into the start cut's `inv.facts`. Without `fv` an infeasible arm fails the build.
///
/// The cuts are the entry and every reachable join. Paths through non-cut blocks share their
/// prefixes, so a long chain of branching blocks makes the total path length quadratic; when it
/// exceeds the checker's work budget (`certfmt::MAX_WORK_FACTOR × certcheck::work_size`), every
/// reachable branching block (two or more arms) with a paired `f` block is a cut as well. Then
/// every non-cut block lies on exactly one path, and the total is linear in rows + arms.
fn build_with(f: &SsaFunction, g: &SsaFunction, corr: &[Corr], fv: Option<&FactView>) -> Option<CutCert> {
    let sparse = build_cuts(f, g, corr, fv, false)?;
    let budget = crate::certfmt::MAX_WORK_FACTOR.saturating_mul(crate::certcheck::work_size(f, g));
    let w = cert_work(f, g, &sparse);
    if w <= budget {
        return Some(sparse);
    }
    match build_cuts(f, g, corr, fv, true) {
        Some(d) => {
            if cert_work(f, g, &d) < w {
                Some(d)
            } else {
                Some(sparse)
            }
        }
        None => Some(sparse),
    }
}

/// The checker's work measure of `c` (`certcheck`: rows + terminators of every path's blocks on
/// both sides). Indices are range-checked; an out-of-range block counts as one.
fn cert_work(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u64 {
    let mut n: u64 = 0;
    let mut p = 0;
    while p < c.paths.len() {
        n = n.saturating_add(blocks_rows(g, &c.paths[p].g_blocks));
        n = n.saturating_add(blocks_rows(f, &c.paths[p].f_blocks));
        p += 1;
    }
    n
}

fn blocks_rows(f: &SsaFunction, blocks: &[u32]) -> u64 {
    let mut n: u64 = 0;
    let mut i = 0;
    while i < blocks.len() {
        let b = blocks[i] as usize;
        let r = if b < f.blocks.len() { f.blocks[b].instrs.len() as u64 } else { 0 };
        n = n.saturating_add(r + 1);
        i += 1;
    }
    n
}

/// `build_with`'s cut placement and path enumeration; `dense` adds the branching blocks.
fn build_cuts(f: &SsaFunction, g: &SsaFunction, corr: &[Corr], fv: Option<&FactView>, dense: bool) -> Option<CutCert> {
    let n = g.blocks.len();
    if n == 0 || corr.len() != n || f.blocks.is_empty() {
        return None;
    }
    let mut edges: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut b = 0;
    while b < n {
        let e = block_edges(&g.blocks[b]);
        let mut k = 0;
        while k < e.len() {
            if e[k] as usize >= n {
                return None;
            }
            k += 1;
        }
        edges.push(e);
        b += 1;
    }
    // Reachability and in-degree (edges, not distinct predecessors).
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(n, false);
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(n, 0);
    let mut work: Vec<u32> = Vec::new();
    seen[0] = true;
    work.push(0);
    let mut w = 0;
    while w < work.len() {
        let x = work[w] as usize;
        let mut k = 0;
        while k < edges[x].len() {
            // An infeasible arm ends its path at the arm: its target is not entered.
            let dead = match &corr[x] {
                Corr::Arms(_, map) => k < map.len() && map[k] == INFEASIBLE,
                _ => false,
            };
            if !dead {
                let t = edges[x][k] as usize;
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
    let mut cuts: Vec<(u32, u32)> = Vec::new();
    let mut inv: Vec<CutInv> = Vec::new();
    b = 0;
    while b < n {
        let arms = edges[b].len() + if is_exit(&g.blocks[b].term) { 1 } else { 0 };
        if seen[b] && (b == 0 || indeg[b] >= 2) {
            let fb = if b == 0 { 0 } else { pair_of(corr, b) };
            if fb == NONE || fb as usize >= f.blocks.len() {
                return None;
            }
            cuts.push((b as u32, fb));
            inv.push(CutInv { eqs: Vec::new(), facts: Vec::new(), feqs: Vec::new() });
        } else if dense && seen[b] && arms >= 2 {
            // Optional cut: without a paired `f` block the block stays inside its paths.
            let fb = pair_of(corr, b);
            if fb != NONE && (fb as usize) < f.blocks.len() {
                cuts.push((b as u32, fb));
                inv.push(CutInv { eqs: Vec::new(), facts: Vec::new(), feqs: Vec::new() });
            }
        }
        b += 1;
    }
    let mut paths: Vec<PathCert> = Vec::new();
    let mut parts: Vec<Partial> = Vec::new();
    let mut c = 0;
    while c < cuts.len() {
        parts.push(Partial { start: c, cur: cuts[c].0, gb: Vec::new(), ga: Vec::new(), fb: Vec::new(), fa: Vec::new() });
        c += 1;
    }
    let mut ok = true;
    let mut p = 0;
    while p < parts.len() && ok {
        let cur = parts[p].cur as usize;
        if parts[p].gb.len() > n {
            ok = false;
        } else {
            let ne = edges[cur].len();
            let arms = if is_exit(&g.blocks[cur].term) { ne + 1 } else { ne };
            let self_tail = match &corr[cur] {
                Corr::SelfTail(_) => true,
                _ => false,
            };
            let mut a = 0;
            while a < arms && ok {
                let mut gb = parts[p].gb.clone();
                let mut ga = parts[p].ga.clone();
                let mut fb = parts[p].fb.clone();
                let mut fa = parts[p].fa.clone();
                gb.push(cur as u32);
                ga.push(a as u32);
                let infeasible = match &corr[cur] {
                    Corr::Arms(_, map) => a < map.len() && map[a] == INFEASIBLE,
                    _ => false,
                };
                if infeasible {
                    // The `f` walk is empty; the start cut states the row source's fact.
                    let row = failure_row(&g.blocks[cur], a as u32);
                    let src = if row == NONE { NONE } else { unbox_src(&g.blocks[cur].instrs[row as usize]) };
                    match fv {
                        Some(fv) => {
                            if src == NONE || src as usize >= fv.vals.len() {
                                ok = false;
                            } else {
                                let st = parts[p].start;
                                let x = (src, fv.vals[src as usize]);
                                add_fact(&mut inv[st].facts, &x);
                                paths.push(PathCert { g_blocks: gb, g_arms: ga, f_blocks: Vec::new(), f_arms: Vec::new(), end: PathEnd::Infeasible });
                            }
                        }
                        None => ok = false,
                    }
                } else if !f_steps(f, corr, cur, a as u32, &mut fb, &mut fa) {
                    ok = false;
                } else if a == ne {
                    paths.push(PathCert { g_blocks: gb, g_arms: ga, f_blocks: fb, f_arms: fa, end: PathEnd::Exit });
                } else {
                    let t = edges[cur][a];
                    let tc = find_cut(&cuts, t);
                    // tco: the `Jump` arm (the last edge of a `SelfTail` block) re-enters `f`.
                    if self_tail && a + 1 == ne {
                        paths.push(PathCert { g_blocks: gb, g_arms: ga, f_blocks: fb, f_arms: fa, end: PathEnd::SelfTail });
                    } else if tc != NONE {
                        let end = PathEnd::Block(cuts[tc as usize].1);
                        paths.push(PathCert { g_blocks: gb, g_arms: ga, f_blocks: fb, f_arms: fa, end });
                    } else {
                        parts.push(Partial { start: parts[p].start, cur: t, gb, ga, fb, fa });
                    }
                }
                a += 1;
            }
        }
        p += 1;
    }
    if !ok {
        return None;
    }
    Some(CutCert { cuts, paths, inv, pure: Vec::new() })
}

fn absent_all(n: usize) -> Vec<Corr> {
    let mut v: Vec<Corr> = Vec::with_capacity(n);
    while v.len() < n {
        v.push(Corr::Absent);
    }
    v
}

/// `remove_unreachable`: `g` block `j` is `f` block `BlockMap.source[j]`.
pub fn cert_remove_unreachable(f: &SsaFunction, g: &SsaFunction, h: &Hints) -> Option<CutCert> {
    let n = g.blocks.len();
    if h.blocks.source.len() != n {
        return None;
    }
    let mut corr = absent_all(n);
    let mut j = 0;
    while j < n {
        let s = h.blocks.source[j];
        if s == NONE || s as usize >= f.blocks.len() {
            return None;
        }
        corr[j] = Corr::Same(s);
        j += 1;
    }
    build(f, g, &corr)
}

/// `merge_blocks`: a block with merges runs its chain; emptied blocks are absent.
pub fn cert_merge_blocks(f: &SsaFunction, g: &SsaFunction, h: &Hints) -> Option<CutCert> {
    let n = g.blocks.len();
    if f.blocks.len() != n || h.merges.is_empty() {
        return None;
    }
    let mut corr = absent_all(n);
    let mut from: Vec<bool> = Vec::new();
    from.resize(n, false);
    let mut k = 0;
    while k < h.merges.len() {
        let m = &h.merges[k];
        if m.from as usize >= n || m.into as usize >= n {
            return None;
        }
        from[m.from as usize] = true;
        k += 1;
    }
    let mut b = 0;
    while b < n {
        if !from[b] {
            let mut ch: Vec<u32> = Vec::new();
            ch.push(b as u32);
            k = 0;
            while k < h.merges.len() {
                if h.merges[k].into as usize == b {
                    ch.push(h.merges[k].from);
                }
                k += 1;
            }
            corr[b] = if ch.len() == 1 { Corr::Same(b as u32) } else { Corr::Chain(ch) };
        }
        b += 1;
    }
    build(f, g, &corr)
}

/// Sort `(g value, expr)` pairs by `g` value (insertion sort; short lists).
fn sort_eqs(xs: &mut [(u32, ValExpr)]) {
    let mut i = 1;
    while i < xs.len() {
        let mut j = i;
        while j > 0 && xs[j - 1].0 > xs[j].0 {
            let t = xs[j - 1].clone();
            xs[j - 1] = xs[j].clone();
            xs[j] = t;
            j -= 1;
        }
        i += 1;
    }
}

/// `tco`: new entry forwarding to the header (`f` block 0), self tail calls as `Jump`s; the
/// entry cut relates `g`'s fresh entry params to `f`'s.
pub fn cert_tco(f: &SsaFunction, g: &SsaFunction, h: &Hints) -> Option<CutCert> {
    let n = g.blocks.len();
    let nf = f.blocks.len();
    if h.tco.len() != 1 || h.blocks.source.len() != n || n != nf + 1 {
        return None;
    }
    let header = h.tco[0].header as usize;
    if header >= n {
        return None;
    }
    let mut corr = absent_all(n);
    corr[0] = Corr::Forward(0);
    let mut j = 1;
    while j < n {
        let s = h.blocks.source[j];
        if s == NONE || s as usize >= nf {
            return None;
        }
        let st = match &f.blocks[s as usize].term {
            crate::ssa::SsaTerm::TailCallDirect { callee, .. } => callee.0 == f.id.0,
            _ => false,
        };
        let jumps = match &g.blocks[j].term {
            crate::ssa::SsaTerm::Jump { target, .. } => target.0 as usize == header,
            _ => false,
        };
        corr[j] = if st && jumps { Corr::SelfTail(s) } else { Corr::Same(s) };
        j += 1;
    }
    let mut cert = build(f, g, &corr)?;
    let gp = &g.blocks[0].params;
    let fp = &f.blocks[0].params;
    if gp.len() != fp.len() {
        return None;
    }
    let mut eqs: Vec<(u32, ValExpr)> = Vec::new();
    let mut k = 0;
    while k < gp.len() {
        if gp[k] != fp[k] {
            eqs.push((gp[k].0, ValExpr::Val(fp[k].0)));
        }
        k += 1;
    }
    sort_eqs(&mut eqs);
    let e = find_cut(&cert.cuts, 0);
    if e == NONE {
        return None;
    }
    cert.inv[e as usize].eqs = eqs;
    Some(cert)
}

/// bsm `hoist_starts` (LV 17:25, K2 `RouteB/CutMatchCtx.lean`): every block keeps its id. Per
/// `EdgeHoist`: `g` header `h` lost `f`'s `m = BsStartMatch(c)` (arm 0 of `h`), so `h` is
/// `Arms(h, a -> a + 1)`; each predecessor in `copies` is `Hoist` (its trailing start's failure
/// arm is `f`'s walk into `h`'s failing start). Invariants: at the cut on `h`, `g`'s `c` (the
/// header parameter, now the context) is `MatchCtx(c)` of `f`'s `c` (`f` starts it next, a
/// barrier `g` matches by stutter); at every other cut where `g`'s `c` is live (inside the
/// region `h` dominates) it is `MatchCtx(m)` of `f`'s `m` (a claim: `m` is a start result there, Front K 18:44).
pub fn cert_bsm_hoist(f: &SsaFunction, g: &SsaFunction, h: &Hints) -> Option<CutCert> {
    let n = g.blocks.len();
    if f.blocks.len() != n || h.edge_hoists.is_empty() {
        return None;
    }
    let mut corr = absent_all(n);
    let mut b = 0;
    while b < n {
        corr[b] = Corr::Same(b as u32);
        b += 1;
    }
    // (header, c, m) per hoist.
    let mut hs: Vec<(usize, u32, u32)> = Vec::new();
    let mut i = 0;
    while i < h.edge_hoists.len() {
        let e = &h.edge_hoists[i];
        let hb = e.header as usize;
        let si = e.from_index as usize;
        if hb >= n || si >= f.blocks[hb].instrs.len() || failure_row(&f.blocks[hb], 0) != si as u32 {
            return None;
        }
        let (m, c) = match &f.blocks[hb].instrs[si] {
            SsaInstr::Prim { op: PrimOp::BsStartMatch, dsts, args, fail: Some(_), .. } => {
                if dsts.len() != 1 || args.len() != 1 {
                    return None;
                }
                (dsts[0].0, args[0].0)
            }
            _ => return None,
        };
        let pi = e.param_index as usize;
        if pi >= g.blocks[hb].params.len() || g.blocks[hb].params[pi].0 != c || corr[hb] != Corr::Same(hb as u32) {
            return None;
        }
        let ne = block_edges(&g.blocks[hb]).len();
        let arms = if is_exit(&g.blocks[hb].term) { ne + 1 } else { ne };
        if block_edges(&f.blocks[hb]).len() != ne + 1 {
            return None;
        }
        let mut map: Vec<u32> = Vec::with_capacity(arms);
        while map.len() < arms {
            map.push(map.len() as u32 + 1);
        }
        corr[hb] = Corr::Arms(hb as u32, map);
        let mut q = 0;
        while q < e.copies.len() {
            let pb = e.copies[q].0 as usize;
            if pb >= n || pb == hb || corr[pb] != Corr::Same(pb as u32) {
                return None;
            }
            let k = fail_count(f, pb);
            if fail_count(g, pb) != k + 1 || failure_row(&g.blocks[pb], k) != e.copies[q].1 {
                return None;
            }
            corr[pb] = Corr::Hoist(pb as u32, hb as u32, k);
            q += 1;
        }
        hs.push((hb, c, m));
        i += 1;
    }
    let mut cert = build(f, g, &corr)?;
    i = 0;
    while i < hs.len() {
        let (hb, c, m) = hs[i];
        let hc = find_cut(&cert.cuts, hb as u32);
        if hc == NONE {
            return None;
        }
        cert.inv[hc as usize].eqs.push((c, ValExpr::MatchCtx(c)));
        let live = live_cuts(g, hb, true, c, &cert);
        let mut k = 0;
        while k < live.len() {
            if live[k] != hc {
                cert.inv[live[k] as usize].eqs.push((c, ValExpr::MatchCtx(m)));
            }
            k += 1;
        }
        i += 1;
    }
    // Front K 18:25: a loop-carried context (a value that is a match context on every run of
    // `f`, e.g. the body's param passed back into the header) reaches the header cut as
    // `MatchCtx` of itself (`bs_start_match` of a context resumes it as is): state it at every
    // cut where it is live, so the header's `MatchCtx(c)` follows from it.
    let is_ctx = crate::opt::bsm::ctx_values(f);
    let gdef = cfg::def_sites(g);
    let mut v = 0;
    while v < is_ctx.len() && v < gdef.len() {
        let hoisted = {
            let mut x = false;
            let mut q = 0;
            while q < hs.len() {
                if hs[q].1 as usize == v {
                    x = true;
                }
                q += 1;
            }
            x
        };
        if is_ctx[v] && !hoisted {
            let site = match &gdef[v] {
                cfg::DefSite::Param { block, .. } => Some((*block as usize, true)),
                cfg::DefSite::Instr { block, .. } => Some((*block as usize, false)),
                _ => None,
            };
            if let Some((db, param)) = site {
                let live = live_cuts(g, db, param, v as u32, &cert);
                let mut k = 0;
                while k < live.len() {
                    cert.inv[live[k] as usize].eqs.push((v as u32, ValExpr::MatchCtx(v as u32)));
                    k += 1;
                }
            }
        }
        v += 1;
    }
    let mut k = 0;
    while k < cert.inv.len() {
        sort_eqs(&mut cert.inv[k].eqs);
        k += 1;
    }
    Some(cert)
}

/// `unroll_counted` (LV 17:34, option B): certified only when every group is an integer loop
/// without side exits; otherwise `None` (the stage keeps its input). Old blocks keep their ids
/// (`Same`); the guard `H4` forwards to `f`'s header `H` (`Forward(H)`: its remainder arm is a
/// stutter into `H`); the group body `B4` is `K` trips of `H`, `B` (`Unrolled`). At the cut on
/// `H4`, its params are `H`'s by position.
pub fn cert_unroll(f: &SsaFunction, g: &SsaFunction, h: &Hints) -> Option<CutCert> {
    let n = g.blocks.len();
    let nf = f.blocks.len();
    if h.unroll.is_empty() || h.blocks.source.len() != n || n < nf || !h.resumes.resumes.is_empty() {
        return None;
    }
    let mut corr = absent_all(n);
    let mut b = 0;
    while b < nf {
        corr[b] = Corr::Same(b as u32);
        b += 1;
    }
    let mut i = 0;
    while i < h.unroll.len() {
        let u = &h.unroll[i];
        let j = u.group_header as usize;
        let hb = u.source_header as usize;
        if u.bs_ctx_param != NONE || j < nf || j + 1 >= n || hb >= nf || corr[j] != Corr::Absent {
            return None;
        }
        let bb = h.blocks.source[j + 1] as usize;
        if bb >= nf || fail_count(g, j + 1) != 0 || fail_count(f, bb) != 0 || u.factor == 0 {
            return None;
        }
        // `H`'s terminator arm into `B`.
        let fe = block_edges(&f.blocks[hb]);
        let mut ha = NONE;
        let mut k = fail_count(f, hb) as usize;
        while k < fe.len() {
            if fe[k] as usize == bb && ha == NONE {
                ha = k as u32;
            }
            k += 1;
        }
        if ha == NONE {
            return None;
        }
        corr[j] = Corr::Forward(hb as u32);
        corr[j + 1] = Corr::Unrolled(hb as u32, bb as u32, ha, u.factor);
        i += 1;
    }
    b = nf;
    while b < n {
        if corr[b] == Corr::Absent {
            return None;
        }
        b += 1;
    }
    let mut cert = build(f, g, &corr)?;
    i = 0;
    while i < h.unroll.len() {
        let j = h.unroll[i].group_header;
        let hb = h.unroll[i].source_header as usize;
        let c = find_cut(&cert.cuts, j);
        if c == NONE {
            return None;
        }
        let gp = &g.blocks[j as usize].params;
        let fp = &f.blocks[hb].params;
        if gp.len() != fp.len() {
            return None;
        }
        let mut eqs: Vec<(u32, ValExpr)> = Vec::new();
        let mut k = 0;
        while k < gp.len() {
            eqs.push((gp[k].0, ValExpr::Val(fp[k].0)));
            k += 1;
        }
        sort_eqs(&mut eqs);
        cert.inv[c as usize].eqs = eqs;
        i += 1;
    }
    Some(cert)
}

fn find_eq_idx(eqs: &[(u32, ValExpr)], v: u32) -> u32 {
    let mut i = 0;
    let mut r = NONE;
    while i < eqs.len() {
        if eqs[i].0 == v && r == NONE {
            r = i as u32;
        }
        i += 1;
    }
    r
}

/// The cuts of `cert` at whose `g` block `v` (defined in `g` block `def`: a parameter of it
/// when `param`, else a row) is live in: a backward walk from every block using `v` over
/// predecessors, not past `def` (a row's own block is never live-in).
fn live_cuts(g: &SsaFunction, def: usize, param: bool, v: u32, cert: &CutCert) -> Vec<u32> {
    let n = g.blocks.len();
    let mut preds: Vec<Vec<u32>> = Vec::with_capacity(n);
    while preds.len() < n {
        preds.push(Vec::new());
    }
    let mut work: Vec<u32> = Vec::new();
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(n, false);
    let mut b = 0;
    while b < n {
        let e = block_edges(&g.blocks[b]);
        let mut k = 0;
        while k < e.len() {
            if (e[k] as usize) < n {
                preds[e[k] as usize].push(b as u32);
            }
            k += 1;
        }
        let mut us: Vec<ValId> = Vec::new();
        let mut r = 0;
        while r < g.blocks[b].instrs.len() {
            instr_uses(&g.blocks[b].instrs[r], &mut us);
            r += 1;
        }
        crate::ssa::verify::term_uses(&g.blocks[b].term, &mut us);
        let mut u = 0;
        let mut hit = false;
        while u < us.len() {
            if us[u].0 == v {
                hit = true;
            }
            u += 1;
        }
        if hit && !seen[b] && (param || b != def) {
            seen[b] = true;
            work.push(b as u32);
        }
        b += 1;
    }
    let mut w = 0;
    while w < work.len() {
        let x = work[w] as usize;
        if x != def {
            let mut k = 0;
            while k < preds[x].len() {
                let p = preds[x][k] as usize;
                if !seen[p] && (param || p != def) {
                    seen[p] = true;
                    work.push(p as u32);
                }
                k += 1;
            }
        }
        w += 1;
    }
    let mut out: Vec<u32> = Vec::new();
    let mut c = 0;
    while c < cert.cuts.len() {
        if seen[cert.cuts[c].0 as usize] {
            out.push(c as u32);
        }
        c += 1;
    }
    out
}

/// `sink_boxes`: the CFG is unchanged and every value keeps its id; a sunk instruction moves
/// to a block whose only predecessor is its old one, so no cut sees a `g` value `f` lacks.
pub fn cert_sink(f: &SsaFunction, g: &SsaFunction, h: &Hints) -> Option<CutCert> {
    let n = g.blocks.len();
    if f.blocks.len() != n || h.points.moved.is_empty() {
        return None;
    }
    let mut corr = absent_all(n);
    let mut b = 0;
    while b < n {
        corr[b] = Corr::Same(b as u32);
        b += 1;
    }
    build(f, g, &corr)
}

/// The arm map of `g` block `gb` against `f` block `fb` (same id): failure arms are matched
/// in order to the next `f` failure arm with the same target (a stage may drop failure edges,
/// never add or reorder them); terminator arms to the `f` terminator arm with the same target,
/// the same index first (canon_cmps swaps a `Branch`'s arms, fold prunes one); the exit arm to
/// the exit arm. `None` when an arm has no counterpart.
fn arm_map(f: &SsaFunction, g: &SsaFunction, b: usize, unbox_ok: bool) -> Option<Vec<u32>> {
    let fe = block_edges(&f.blocks[b]);
    let ge = block_edges(&g.blocks[b]);
    let fnf = fail_count(f, b) as usize;
    let gnf = fail_count(g, b) as usize;
    if fnf > fe.len() || gnf > ge.len() {
        return None;
    }
    let mut map: Vec<u32> = Vec::with_capacity(ge.len() + 1);
    let mut j = 0;
    let mut a = 0;
    while a < gnf {
        // A failure edge `g` added to a block `f` does not have, from an unbox row.
        let mut added = false;
        if unbox_ok && ge[a] as usize >= f.blocks.len() {
            let row = failure_row(&g.blocks[b], a as u32);
            added = row != NONE && unbox_src(&g.blocks[b].instrs[row as usize]) != NONE;
        }
        if added {
            map.push(INFEASIBLE);
        } else {
            while j < fnf && fe[j] != ge[a] {
                j += 1;
            }
            if j >= fnf {
                return None;
            }
            map.push(j as u32);
            j += 1;
        }
        a += 1;
    }
    while a < ge.len() {
        let same = fnf + (a - gnf);
        if same < fe.len() && fe[same] == ge[a] {
            map.push(same as u32);
        } else {
            let mut k = fnf;
            let mut hit = NONE;
            while k < fe.len() {
                if fe[k] == ge[a] {
                    if hit != NONE {
                        return None;
                    }
                    hit = k as u32;
                }
                k += 1;
            }
            if hit == NONE {
                return None;
            }
            map.push(hit);
        }
        a += 1;
    }
    if is_exit(&g.blocks[b].term) {
        if !is_exit(&f.blocks[b].term) {
            return None;
        }
        map.push(fe.len() as u32);
    }
    Some(map)
}

/// Block `b` keeps its edges but `g` reordered failing rows (schedule swaps adjacent
/// overflow-checked rows with the same failure target): each `g` failure arm maps to the `f`
/// arm of the same row, i.e. the failing row that defines the same values. `None` when that
/// map is the identity or some row has no unique match (the block is then `Same`).
fn row_swap_map(f: &SsaFunction, g: &SsaFunction, b: usize) -> Option<Vec<u32>> {
    let fe = block_edges(&f.blocks[b]);
    let ge = block_edges(&g.blocks[b]);
    let nf = fail_count(f, b) as usize;
    if nf != fail_count(g, b) as usize || nf > fe.len() || fe.len() != ge.len() {
        return None;
    }
    let mut used: Vec<bool> = Vec::new();
    used.resize(nf, false);
    let mut map: Vec<u32> = Vec::with_capacity(ge.len() + 1);
    let mut moved = false;
    let mut a = 0;
    while a < nf {
        let gr = failure_row(&g.blocks[b], a as u32);
        if gr == NONE {
            return None;
        }
        let mut gd: Vec<ValId> = Vec::new();
        instr_defs(&g.blocks[b].instrs[gr as usize], &mut gd);
        if gd.is_empty() {
            return None;
        }
        let mut hit = NONE;
        let mut j = 0;
        while j < nf {
            if !used[j] && fe[j] == ge[a] {
                let fr = failure_row(&f.blocks[b], j as u32);
                if fr != NONE {
                    let mut fd: Vec<ValId> = Vec::new();
                    instr_defs(&f.blocks[b].instrs[fr as usize], &mut fd);
                    if fd == gd {
                        if hit != NONE {
                            return None;
                        }
                        hit = j as u32;
                    }
                }
            }
            j += 1;
        }
        if hit == NONE {
            return None;
        }
        used[hit as usize] = true;
        if hit != a as u32 {
            moved = true;
        }
        map.push(hit);
        a += 1;
    }
    if !moved {
        return None;
    }
    while a < ge.len() {
        map.push(a as u32);
        a += 1;
    }
    if is_exit(&g.blocks[b].term) {
        map.push(fe.len() as u32);
    }
    Some(map)
}

/// A stage that keeps every block (same ids; `g` may add blocks only infeasible arms reach):
/// every block is `Same` when its edges are unchanged, `Arms` otherwise. With `fv` (the facts
/// of the stage input, unbox), a failure edge from an unbox row into an added block is an
/// infeasible arm certified by its source's fact.
pub fn cert_same_blocks(f: &SsaFunction, g: &SsaFunction, fv: Option<&FactView>) -> Option<CutCert> {
    let n = g.blocks.len();
    if n < f.blocks.len() {
        return None;
    }
    let mut corr = absent_all(n);
    let mut b = 0;
    while b < f.blocks.len() {
        if block_edges(&f.blocks[b]) == block_edges(&g.blocks[b]) && is_exit(&f.blocks[b].term) == is_exit(&g.blocks[b].term) {
            corr[b] = match row_swap_map(f, g, b) {
                Some(m) => Corr::Arms(b as u32, m),
                None => Corr::Same(b as u32),
            };
        } else {
            corr[b] = Corr::Arms(b as u32, arm_map(f, g, b, fv.is_some())?);
        }
        b += 1;
    }
    let mut c = build_with(f, g, &corr, fv)?;
    // Renamed block params (unbox / sroa_phis): each new g param holds an expression of the f
    // param it replaced; state it at every cut where it is live (its own block's cut and, for
    // a block dominating a loop, the cuts inside it), with its source's fact.
    let mut b = 0;
    while b < f.blocks.len() {
        let pe = param_eqs(f, g, b);
        let mut e = 0;
        while e < pe.len() {
            let live = live_cuts(g, b, true, pe[e].0, &c);
            let src = match &pe[e].1 {
                ValExpr::UnboxI64(v) | ValExpr::UnboxF64(v) | ValExpr::TupleField(v, _) => *v,
                _ => NONE,
            };
            // unbox's own induction (CU greatest fixpoint, `opt/unbox.rs`) without a fixnum fact
            // for the `f` param: `UnboxI64(v)` is not defined on a non-fixnum, but the pass's
            // re-box `v = BoxI64(u)` is exact for any `I64`, so state the reverse pair instead.
            let rev = match &pe[e].1 {
                ValExpr::UnboxI64(v) => !fixnum_in(fv, *v),
                _ => false,
            };
            let mut q = 0;
            while q < live.len() {
                let k = live[q] as usize;
                if rev {
                    if c.cuts[k].0 != 0 {
                        add_feq(&mut c.inv[k].feqs, src, pe[e].0);
                    }
                } else if find_eq_idx(&c.inv[k].eqs, pe[e].0) == NONE {
                    c.inv[k].eqs.push(pe[e].clone());
                }
                if let Some(fv) = fv {
                    if !rev && src != NONE && (src as usize) < fv.vals.len() && fv.vals[src as usize] != ValFact::Any {
                        let x = (src, fv.vals[src as usize]);
                        add_fact(&mut c.inv[k].facts, &x);
                    }
                }
                q += 1;
            }
            e += 1;
        }
        b += 1;
    }
    let mut k = 0;
    while k < c.inv.len() {
        sort_eqs(&mut c.inv[k].eqs);
        k += 1;
    }
    Some(c)
}

/// Where the block parameters of `g` block `b` were renamed (ids `f` does not have): what each
/// new one holds of `f`. unbox: `g` re-boxes a parameter it carries unboxed at the block start
/// (`BoxI64 { dst: f param, src: g param }` → `UnboxI64(f param)`, `FloatBox` → `UnboxF64`);
/// sroa_phis: a tuple parameter `p` became one parameter per element (a run of new ids where
/// `f` has `p` → `TupleField(p, i)`). A parameter with no such shape gets no entry (the
/// validator then rejects whatever reads it).
fn param_eqs(f: &SsaFunction, g: &SsaFunction, b: usize) -> Vec<(u32, ValExpr)> {
    let mut out: Vec<(u32, ValExpr)> = Vec::new();
    let fp = &f.blocks[b].params;
    let gp = &g.blocks[b].params;
    let nv = f.val_types.len() as u32;
    let mut i = 0;
    let mut j = 0;
    while i < fp.len() && j < gp.len() {
        if fp[i] == gp[j] || gp[j].0 < nv {
            i += 1;
            j += 1;
        } else {
            let re = rebox_of(&g.blocks[b], gp[j].0, fp[i].0);
            if re != NONE {
                if re == 0 {
                    out.push((gp[j].0, ValExpr::UnboxI64(fp[i].0)));
                } else {
                    out.push((gp[j].0, ValExpr::UnboxF64(fp[i].0)));
                }
                i += 1;
                j += 1;
            } else {
                // A run of new ids replacing `fp[i]`.
                let mut r = 0;
                while j < gp.len() && gp[j].0 >= nv && (gp.len() - j) > (fp.len() - i - 1) {
                    out.push((gp[j].0, ValExpr::TupleField(fp[i].0, r)));
                    r += 1;
                    j += 1;
                }
                i += 1;
            }
        }
    }
    sort_eqs(&mut out);
    out
}

/// 0 when block `b` re-boxes `src` into `dst` with `BoxI64`, 1 with `FloatBox`, else `NONE`.
fn rebox_of(b: &crate::ssa::SsaBlock, src: u32, dst: u32) -> u32 {
    let mut k = 0;
    let mut r = NONE;
    while k < b.instrs.len() && r == NONE {
        match &b.instrs[k] {
            SsaInstr::BoxI64 { dst: d, src: s } => {
                if d.0 == dst && s.0 == src {
                    r = 0;
                }
            }
            SsaInstr::Prim { op: PrimOp::FloatBox, dsts, args, .. } => {
                if dsts.len() == 1 && args.len() == 1 && dsts[0].0 == dst && args[0].0 == src {
                    r = 1;
                }
            }
            _ => {}
        }
        k += 1;
    }
    r
}

/// The `Pure` node (or plain expression) of one hoisted value, from its `f` instruction.
/// `node_of[v]` is the node index of an already translated hoisted value (`NONE` otherwise),
/// `hoisted[v]` whether `v` is hoisted at all. Returns `None` when an operand is a hoisted
/// value not translated yet (try again later) or the instruction has no pure meaning; the
/// `bool` is false in the latter case.
fn pure_of(
    f: &SsaFunction,
    ins: &SsaInstr,
    consts: &[bool],
    hoisted: &[bool],
    node_of: &[u32],
    pure: &mut Vec<PureNode>,
) -> (Option<ValExpr>, bool) {
    let mut defs: Vec<ValId> = Vec::new();
    instr_defs(ins, &mut defs);
    if defs.len() != 1 {
        return (None, false);
    }
    let v = defs[0].0;
    let mut uses: Vec<ValId> = Vec::new();
    instr_uses(ins, &mut uses);
    let mut ar = Arena::new();
    let mut args: Vec<u32> = Vec::with_capacity(uses.len());
    let mut k = 0;
    while k < uses.len() {
        let u = uses[k].0 as usize;
        if u >= hoisted.len() {
            return (None, false);
        }
        if hoisted[u] && node_of[u] == NONE && !consts[u] {
            return (None, true);
        }
        args.push(ar.intern(Node::Val(uses[k].0)));
        k += 1;
    }
    let s = instr_sym(&mut ar, f, ins, &args);
    if s.kind != Kind::Pure || s.defs.len() != 1 {
        return (None, false);
    }
    match ar.get(s.defs[0].1) {
        Node::Op(op, a, b) => {
            let la = leaf_of(&ar, a, consts, hoisted, node_of);
            let lb = leaf_of(&ar, b, consts, hoisted, node_of);
            match (la, lb) {
                (Some(la), Some(lb)) => {
                    pure.push(PureNode { op, a: la, b: lb });
                    (Some(ValExpr::Pure((pure.len() - 1) as u32)), true)
                }
                _ => (None, false),
            }
        }
        // A constant: the value its defining instruction denotes.
        _ => {
            if (v as usize) < consts.len() && consts[v as usize] {
                (Some(ValExpr::Const(v)), true)
            } else {
                (None, false)
            }
        }
    }
}

/// Which values of `f` a constant instruction defines.
fn consts_of(f: &SsaFunction) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    out.resize(f.val_types.len(), false);
    let mut ds: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            let c = match &f.blocks[b].instrs[k] {
                SsaInstr::ConstSmall { .. }
                | SsaInstr::ConstAtom { .. }
                | SsaInstr::ConstNil { .. }
                | SsaInstr::ConstFloatBits { .. }
                | SsaInstr::ConstLiteral { .. } => true,
                _ => false,
            };
            if c {
                ds.clear();
                instr_defs(&f.blocks[b].instrs[k], &mut ds);
                let mut d = 0;
                while d < ds.len() {
                    if (ds[d].0 as usize) < out.len() {
                        out[ds[d].0 as usize] = true;
                    }
                    d += 1;
                }
            }
            k += 1;
        }
        b += 1;
    }
    out
}

/// A leaf for arena node `n`: an `f` value (a translated hoisted value as its node; a
/// constant by its value, which denotes the constant everywhere), an immediate, or absent.
fn leaf_of(ar: &Arena, n: u32, consts: &[bool], hoisted: &[bool], node_of: &[u32]) -> Option<Leaf> {
    if n == crate::ssa_sym::sym::NONE {
        return Some(Leaf::Absent);
    }
    match ar.get(n) {
        Node::Val(v) => {
            let i = v as usize;
            if i < hoisted.len() && hoisted[i] && !consts[i] {
                if node_of[i] != NONE {
                    Some(Leaf::Node(node_of[i]))
                } else {
                    None
                }
            } else {
                Some(Leaf::FVal(v))
            }
        }
        Node::Int(x) => Some(Leaf::Int(x)),
        _ => None,
    }
}

/// `licm`: blocks keep their ids, new preheaders forward to their header. Each hoisted value
/// is live in `g` at every cut its preheader strictly dominates, where `f` has not computed it
/// yet: there it is stated as the pure expression over `f` values its instruction computes.
pub fn cert_licm(f: &SsaFunction, g: &SsaFunction, h: &Hints, fv: &FactView) -> Option<CutCert> {
    let n = g.blocks.len();
    let nf = f.blocks.len();
    if n < nf || h.points.moved.is_empty() {
        return None;
    }
    let mut corr = absent_all(n);
    let mut b = 0;
    while b < n {
        if b < nf {
            corr[b] = Corr::Same(b as u32);
        } else {
            // A new preheader: `Jump header(..)`, no instruction with an edge.
            match &g.blocks[b].term {
                crate::ssa::SsaTerm::Jump { target, .. } => {
                    if target.0 as usize >= nf {
                        return None;
                    }
                    corr[b] = Corr::Forward(target.0);
                }
                _ => return None,
            }
        }
        b += 1;
    }
    let mut cert = build(f, g, &corr)?;
    // Hoisted values and their expressions, translated operands first.
    let nv = f.val_types.len();
    let mut hoisted: Vec<bool> = Vec::new();
    hoisted.resize(nv, false);
    let mut node_of: Vec<u32> = Vec::new();
    node_of.resize(nv, NONE);
    let mut moved_v: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < h.points.moved.len() {
        let m = &h.points.moved[k];
        if m.from_block as usize >= nf || m.from_index as usize >= f.blocks[m.from_block as usize].instrs.len() {
            return None;
        }
        let mut ds: Vec<ValId> = Vec::new();
        instr_defs(&f.blocks[m.from_block as usize].instrs[m.from_index as usize], &mut ds);
        if ds.len() != 1 || ds[0].0 as usize >= nv {
            return None;
        }
        hoisted[ds[0].0 as usize] = true;
        moved_v.push(ds[0].0);
        k += 1;
    }
    let mut expr: Vec<Option<ValExpr>> = Vec::with_capacity(moved_v.len());
    while expr.len() < moved_v.len() {
        expr.push(None);
    }
    let consts = consts_of(f);
    let mut pure: Vec<PureNode> = Vec::new();
    let mut done = 0;
    let mut progress = true;
    while done < moved_v.len() && progress {
        progress = false;
        k = 0;
        while k < moved_v.len() {
            if expr[k].is_none() {
                let m = &h.points.moved[k];
                let ins = &f.blocks[m.from_block as usize].instrs[m.from_index as usize];
                let (e, fine) = pure_of(f, ins, &consts, &hoisted, &node_of, &mut pure);
                if !fine {
                    return None;
                }
                if let Some(e) = e {
                    if let ValExpr::Pure(i) = &e {
                        node_of[moved_v[k] as usize] = *i;
                    }
                    expr[k] = Some(e);
                    done += 1;
                    progress = true;
                }
            }
            k += 1;
        }
    }
    if done < moved_v.len() {
        return None;
    }
    // The facts the hoisted instructions were speculated on (`licm::speculatable`).
    let mut need: Vec<Vec<(u32, ValFact)>> = Vec::with_capacity(moved_v.len());
    k = 0;
    while k < moved_v.len() {
        let m = &h.points.moved[k];
        let mut xs: Vec<(u32, ValFact)> = Vec::new();
        match &f.blocks[m.from_block as usize].instrs[m.from_index as usize] {
            SsaInstr::BoxI64 { src, .. } => {
                let s = src.0 as usize;
                if s >= fv.vals.len() || int_range(fv.vals[s]).is_none() {
                    return None;
                }
                xs.push((src.0, fv.vals[s]));
            }
            SsaInstr::TupleGet { tuple, .. } => {
                let t = tuple.0 as usize;
                if t >= fv.vals.len() || !matches!(fv.vals[t], ValFact::Tuple { .. }) {
                    return None;
                }
                xs.push((tuple.0, fv.vals[t]));
            }
            _ => {}
        }
        need.push(xs);
        k += 1;
    }
    let gc = cfg::build(g);
    let mut c = 0;
    while c < cert.cuts.len() {
        let cb = cert.cuts[c].0 as usize;
        let mut eqs: Vec<(u32, ValExpr)> = Vec::new();
        let mut facts: Vec<(u32, ValFact)> = Vec::new();
        k = 0;
        while k < moved_v.len() {
            let to = h.points.moved[k].to_block as usize;
            if to < n && to != cb && gc.dominates(to, cb) {
                if let Some(e) = &expr[k] {
                    eqs.push((moved_v[k], e.clone()));
                }
                let mut q = 0;
                while q < need[k].len() {
                    add_fact(&mut facts, &need[k][q]);
                    q += 1;
                }
            }
            k += 1;
        }
        // A preheader with params (several entries passing different values): each param is
        // the header param it is passed to.
        if cb >= nf {
            if let crate::ssa::SsaTerm::Jump { target, args } = &g.blocks[cb].term {
                let hp = &f.blocks[target.0 as usize].params;
                let pp = &g.blocks[cb].params;
                let mut q = 0;
                while q < pp.len() {
                    let mut a = 0;
                    let mut hit = NONE;
                    while a < args.len() && a < hp.len() {
                        if args[a] == pp[q] && hit == NONE {
                            hit = a as u32;
                        }
                        a += 1;
                    }
                    if hit != NONE && pp[q] != hp[hit as usize] {
                        eqs.push((pp[q].0, ValExpr::Val(hp[hit as usize].0)));
                    }
                    q += 1;
                }
            }
        }
        sort_eqs(&mut eqs);
        cert.inv[c].eqs = eqs;
        cert.inv[c].facts = facts;
        c += 1;
    }
    cert.pure = pure;
    Some(cert)
}

/// Insert `x` into `xs` kept ascending by `f` value, without duplicates (a value has one fact row).
/// `facts::check` gives `f` value `v` a fixnum-range `SmallInt` fact.
fn fixnum_in(fv: Option<&FactView>, v: u32) -> bool {
    use crate::opt::facts::{FIX_MAX, FIX_MIN};
    match fv {
        Some(fv) if (v as usize) < fv.vals.len() => match fv.vals[v as usize] {
            ValFact::SmallInt { lo, hi } => FIX_MIN <= lo && lo <= hi && hi <= FIX_MAX,
            _ => false,
        },
        _ => false,
    }
}

/// Insert reverse pair `(v, u)` keeping `feqs` ascending by `v` (no duplicates).
fn add_feq(xs: &mut Vec<(u32, u32)>, v: u32, u: u32) {
    let mut i = 0;
    while i < xs.len() && xs[i].0 < v {
        i += 1;
    }
    if i < xs.len() && xs[i].0 == v {
        return;
    }
    xs.push((v, u));
    let mut j = xs.len() - 1;
    while j > i {
        xs[j] = xs[j - 1];
        j -= 1;
    }
    xs[i] = (v, u);
}

fn add_fact(xs: &mut Vec<(u32, ValFact)>, x: &(u32, ValFact)) {
    let mut i = 0;
    while i < xs.len() && xs[i].0 < x.0 {
        i += 1;
    }
    if i < xs.len() && xs[i].0 == x.0 {
        return;
    }
    let mut out: Vec<(u32, ValFact)> = Vec::with_capacity(xs.len() + 1);
    let mut k = 0;
    while k < xs.len() {
        if k == i {
            out.push(*x);
        }
        out.push(xs[k]);
        k += 1;
    }
    if i == xs.len() {
        out.push(*x);
    }
    *xs = out;
}

/// The value facts (`facts.vals[fi]`, one `witness::ValFact` row per `f` value) `licm` ran
/// with. Built by the caller; the validator re-checks every fact it is given.
pub struct FactView {
    pub vals: Vec<ValFact>,
}

impl FactView {
    pub fn of(fx: &Facts, fi: usize, f: &SsaFunction) -> FactView {
        let n = f.val_types.len();
        let mut vals: Vec<ValFact> = Vec::with_capacity(n);
        let mut v = 0;
        while v < n {
            vals.push(fx.val(fi, ValId(v as u32)));
            v += 1;
        }
        FactView { vals }
    }
}
