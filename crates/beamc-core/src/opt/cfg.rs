//! Control-flow graph, reverse post-order, dominator tree (Cooper–Harvey–Kennedy) with
//! O(1) dominance queries, natural loops and the soft real-time cycle check.

use super::ir;
use super::util::{BitSet, Stack};
use crate::ssa::{BlockId, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use alloc::vec::Vec;

pub const NONE: u32 = u32::MAX;

#[derive(Debug, Clone)]
pub struct Cfg {
    /// All successors (normal + side exits), deduplicated per block.
    pub succs: Vec<Vec<u32>>,
    pub preds: Vec<Vec<u32>>,
    /// Reachable blocks in reverse post-order (entry first).
    pub rpo: Vec<u32>,
    /// Position in `rpo`, or `NONE` when unreachable.
    pub rpo_index: Vec<u32>,
    /// Immediate dominator (`idom[entry] == entry`, `NONE` when unreachable).
    pub idom: Vec<u32>,
    /// Dominator-tree pre-order number and last pre-order number in the subtree.
    pub dom_pre: Vec<u32>,
    pub dom_last: Vec<u32>,
}

fn push_unique(v: &mut Vec<u32>, x: u32) {
    let mut k = 0;
    let mut found = false;
    while k < v.len() {
        if v[k] == x {
            found = true;
        }
        k += 1;
    }
    if !found {
        v.push(x);
    }
}

/// Order-preserving deduplication of node lists in O(1) per push (Track 7C: the former
/// linear `push_unique` made a `Switch` with `k` arms cost `O(k^2)`, e.g. the Unicode
/// tables of `unicode_util`). `mark[x] == stamp` iff `x` is already in the current list.
pub struct Dedup {
    mark: Vec<u32>,
    stamp: u32,
}

impl Dedup {
    pub fn new(universe: usize) -> Dedup {
        let mut mark = Vec::new();
        mark.resize(universe, NONE);
        Dedup { mark, stamp: 0 }
    }

    /// Start a new list (forget every node pushed so far).
    pub fn next_list(&mut self) {
        self.stamp += 1;
        if self.stamp == NONE {
            let mut k = 0;
            while k < self.mark.len() {
                self.mark[k] = NONE;
                k += 1;
            }
            self.stamp = 0;
        }
    }

    /// Append `x` to `v` unless the current list already has it. `x < universe`.
    pub fn push(&mut self, v: &mut Vec<u32>, x: u32) {
        if self.mark[x as usize] != self.stamp {
            self.mark[x as usize] = self.stamp;
            v.push(x);
        }
    }
}

/// Successors of block `b` (deduplicated). Out-of-range targets are skipped
/// (well-formedness reports them separately).
pub fn block_succs(f: &SsaFunction, b: usize) -> Vec<u32> {
    let blk = &f.blocks[b];
    let mut ts: Vec<BlockId> = Vec::new();
    ir::term_succs(&blk.term, &mut ts);
    if ts.len() + blk.instrs.len() > 64 {
        let mut d = Dedup::new(f.blocks.len());
        return block_succs_dedup(f, b, &mut d);
    }
    let mut out = Vec::new();
    let nb = f.blocks.len() as u32;
    let mut i = 0;
    while i < blk.instrs.len() {
        if let Some(t) = ir::instr_side_exit(&blk.instrs[i]) {
            if t.0 < nb {
                push_unique(&mut out, t.0);
            }
        }
        i += 1;
    }
    let mut k = 0;
    while k < ts.len() {
        if ts[k].0 < nb {
            push_unique(&mut out, ts[k].0);
        }
        k += 1;
    }
    out
}

/// `block_succs` with a caller-provided `Dedup` over the blocks of `f`.
pub fn block_succs_dedup(f: &SsaFunction, b: usize, d: &mut Dedup) -> Vec<u32> {
    let mut out = Vec::new();
    d.next_list();
    push_block_succs(f, b, d, &mut out);
    out
}

/// Append the successors of block `b` to `out` (side exits in instruction order, then the
/// terminator arms in `ir::term_arms` order), skipping out-of-range targets and targets
/// already in the current `d` list. Allocation-free (Track 10B: `ir::term_succs` built two
/// temporary vectors per block, a third of `cfg::build`).
fn push_block_succs(f: &SsaFunction, b: usize, d: &mut Dedup, out: &mut Vec<u32>) {
    let nb = f.blocks.len() as u32;
    let blk = &f.blocks[b];
    let mut i = 0;
    while i < blk.instrs.len() {
        if let Some(t) = ir::instr_side_exit(&blk.instrs[i]) {
            if t.0 < nb {
                d.push(out, t.0);
            }
        }
        i += 1;
    }
    push_term_succs(&blk.term, nb, d, out);
}

/// The block targets of terminator `t` in `ir::term_arms` order (jump target; then, else;
/// switch cases, default), skipping targets `>= nb` and duplicates of the current `d` list.
fn push_term_succs(t: &SsaTerm, nb: u32, d: &mut Dedup, out: &mut Vec<u32>) {
    match t {
        SsaTerm::Jump { target, .. } => {
            if target.0 < nb {
                d.push(out, target.0);
            }
        }
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            if then_bb.0 < nb {
                d.push(out, then_bb.0);
            }
            if else_bb.0 < nb {
                d.push(out, else_bb.0);
            }
        }
        SsaTerm::Switch { cases, default, .. } => {
            let mut k = 0;
            while k < cases.len() {
                let c = cases[k].target.0;
                if c < nb {
                    d.push(out, c);
                }
                k += 1;
            }
            if default.0 < nb {
                d.push(out, default.0);
            }
        }
        _ => {}
    }
}

/// Successor lists of every block of `f` (`block_succs_dedup` per block).
fn all_succs(f: &SsaFunction) -> Vec<Vec<u32>> {
    let n = f.blocks.len();
    let mut succs = Vec::with_capacity(n);
    let mut d = Dedup::new(n);
    let mut b = 0;
    while b < n {
        succs.push(block_succs_dedup(f, b, &mut d));
        b += 1;
    }
    succs
}

pub fn build(f: &SsaFunction) -> Cfg {
    build_graph(all_succs(f))
}

/// Iterative DFS from node 0: the reachable nodes in post-order.
fn post_order(succs: &[Vec<u32>]) -> Vec<u32> {
    let n = succs.len();
    let mut post: Vec<u32> = Vec::with_capacity(n);
    let mut visited = BitSet::new(n);
    if n > 0 {
        let mut st: Stack<(u32, u32)> = Stack::new();
        visited.insert(0);
        st.push((0, 0));
        while !st.is_empty() {
            let top = st.top_mut();
            let (blk, k) = *top;
            if (k as usize) < succs[blk as usize].len() {
                top.1 = k + 1;
                let s = succs[blk as usize][k as usize];
                if visited.insert(s as usize) {
                    st.push((s, 0));
                }
            } else {
                post.push(blk);
                st.take();
            }
        }
    }
    post
}

/// Reverse `v` in place.
fn reverse_in_place(v: &mut [u32]) {
    let m = v.len();
    let mut i = 0;
    while i < m / 2 {
        v.swap(i, m - 1 - i);
        i += 1;
    }
}

/// The reachable blocks of `f` in reverse post-order: exactly `build(f).rpo`, without the
/// predecessor lists and the dominator tree.
pub fn rpo(f: &SsaFunction) -> Vec<u32> {
    let mut r = post_order(&all_succs(f));
    reverse_in_place(&mut r);
    r
}

/// Does a DFS from the entry of `f` (the one `build` performs) meet an edge to a block
/// still on the DFS stack? Every natural-loop back edge `t -> h` (`h dom t`) is such a
/// retreating edge, so `false` means `natural_loops(f, &build(f))` has no header.
pub fn has_retreating_edge(f: &SsaFunction) -> bool {
    let succs = all_succs(f);
    let n = succs.len();
    let mut found = false;
    if n > 0 {
        // 0 = unvisited, 1 = on the stack, 2 = finished.
        let mut state: Vec<u8> = Vec::new();
        state.resize(n, 0);
        let mut st: Stack<(u32, u32)> = Stack::new();
        state[0] = 1;
        st.push((0, 0));
        while !st.is_empty() {
            let top = st.top_mut();
            let (blk, k) = *top;
            if (k as usize) < succs[blk as usize].len() {
                top.1 = k + 1;
                let s = succs[blk as usize][k as usize] as usize;
                if state[s] == 0 {
                    state[s] = 1;
                    st.push((s as u32, 0));
                } else if state[s] == 1 {
                    found = true;
                }
            } else {
                state[blk as usize] = 2;
                st.take();
            }
        }
    }
    found
}

/// The blocks of `f` reachable from the entry: `b` is in the set iff `build(f).reachable(b)`.
pub fn reachable_set(f: &SsaFunction) -> BitSet {
    let succs = all_succs(f);
    let n = succs.len();
    let mut seen = BitSet::new(n);
    if n > 0 {
        let mut st: Stack<u32> = Stack::new();
        seen.insert(0);
        st.push(0);
        while !st.is_empty() {
            let x = st.take() as usize;
            let mut k = 0;
            while k < succs[x].len() {
                let s = succs[x][k];
                if seen.insert(s as usize) {
                    st.push(s);
                }
                k += 1;
            }
        }
    }
    seen
}

/// Dominators etc. of an arbitrary graph rooted at node 0.
pub fn build_graph(succs: Vec<Vec<u32>>) -> Cfg {
    let n = succs.len();
    // Predecessor lists, each allocated once at its exact size.
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(n, 0);
    let mut b = 0;
    while b < n {
        let mut k = 0;
        while k < succs[b].len() {
            indeg[succs[b][k] as usize] += 1;
            k += 1;
        }
        b += 1;
    }
    let mut preds: Vec<Vec<u32>> = Vec::with_capacity(n);
    b = 0;
    while b < n {
        preds.push(Vec::with_capacity(indeg[b] as usize));
        b += 1;
    }
    b = 0;
    while b < n {
        let mut k = 0;
        while k < succs[b].len() {
            let s = succs[b][k] as usize;
            preds[s].push(b as u32);
            k += 1;
        }
        b += 1;
    }
    let mut rpo = post_order(&succs);
    reverse_in_place(&mut rpo);
    let mut rpo_index = Vec::new();
    rpo_index.resize(n, NONE);
    let mut i = 0;
    while i < rpo.len() {
        rpo_index[rpo[i] as usize] = i as u32;
        i += 1;
    }
    // Cooper–Harvey–Kennedy.
    let mut idom = Vec::new();
    idom.resize(n, NONE);
    if n > 0 {
        idom[0] = 0;
        let mut changed = true;
        while changed {
            changed = false;
            let mut r = 1;
            while r < rpo.len() {
                let blk = rpo[r] as usize;
                let mut new_idom = NONE;
                let mut p = 0;
                while p < preds[blk].len() {
                    let pr = preds[blk][p];
                    if idom[pr as usize] != NONE {
                        if new_idom == NONE {
                            new_idom = pr;
                        } else {
                            new_idom = intersect(&idom, &rpo_index, pr, new_idom);
                        }
                    }
                    p += 1;
                }
                if new_idom != idom[blk] {
                    idom[blk] = new_idom;
                    changed = true;
                }
                r += 1;
            }
        }
    }
    // Dominator tree as flat child lists (`kids[kid_start[d]..kid_start[d + 1]]`, children
    // in reverse post-order), then pre-order numbering.
    let mut kid_start: Vec<u32> = Vec::new();
    kid_start.resize(n + 1, 0);
    i = 1;
    while i < rpo.len() {
        let d = idom[rpo[i] as usize];
        if d != NONE {
            kid_start[d as usize + 1] += 1;
        }
        i += 1;
    }
    b = 0;
    while b < n {
        kid_start[b + 1] += kid_start[b];
        b += 1;
    }
    // Reuse `indeg` as the fill cursor of each child list.
    b = 0;
    while b < n {
        indeg[b] = kid_start[b];
        b += 1;
    }
    let mut kids: Vec<u32> = Vec::new();
    kids.resize(kid_start[n] as usize, 0);
    i = 1;
    while i < rpo.len() {
        let blk = rpo[i];
        let d = idom[blk as usize];
        if d != NONE {
            kids[indeg[d as usize] as usize] = blk;
            indeg[d as usize] += 1;
        }
        i += 1;
    }
    let mut dom_pre = Vec::new();
    dom_pre.resize(n, NONE);
    let mut dom_last = Vec::new();
    dom_last.resize(n, NONE);
    if n > 0 {
        let mut counter: u32 = 0;
        let mut st: Stack<(u32, u32)> = Stack::new();
        dom_pre[0] = counter;
        counter += 1;
        st.push((0, 0));
        while !st.is_empty() {
            let top = st.top_mut();
            let (blk, k) = *top;
            let lo = kid_start[blk as usize];
            let hi = kid_start[blk as usize + 1];
            if lo + k < hi {
                top.1 = k + 1;
                let c = kids[(lo + k) as usize];
                dom_pre[c as usize] = counter;
                counter += 1;
                st.push((c, 0));
            } else {
                dom_last[blk as usize] = counter - 1;
                st.take();
            }
        }
    }
    Cfg {
        succs,
        preds,
        rpo,
        rpo_index,
        idom,
        dom_pre,
        dom_last,
    }
}

fn intersect(idom: &[u32], rpo_index: &[u32], a: u32, b: u32) -> u32 {
    let mut x = a;
    let mut y = b;
    while x != y {
        while rpo_index[x as usize] > rpo_index[y as usize] {
            x = idom[x as usize];
        }
        while rpo_index[y as usize] > rpo_index[x as usize] {
            y = idom[y as usize];
        }
    }
    x
}

impl Cfg {
    pub fn reachable(&self, b: usize) -> bool {
        b < self.rpo_index.len() && self.rpo_index[b] != NONE
    }

    /// Does block `a` dominate block `b`? (Both must be reachable.)
    pub fn dominates(&self, a: usize, b: usize) -> bool {
        if !self.reachable(a) || !self.reachable(b) {
            false
        } else {
            self.dom_pre[a] <= self.dom_pre[b] && self.dom_pre[b] <= self.dom_last[a]
        }
    }
}

/// Segment-level CFG: every block is split after each side-exiting instruction, so a
/// value defined by `UnboxI64`/`Add{overflow:Some}`/`CallDirect{exc:Some}`/... is only
/// available on the fall-through edge, never in the side-exit target.
///
/// Track 11B-2: flat arrays only (segment of every instruction, CSR successor lists, and
/// the dominator tree's pre-order intervals): the per-block / per-segment vectors of the
/// former representation were most of the well-formedness check's time. Dominance and
/// reachability are properties of the graph, so every query answers as before.
pub struct SegCfg {
    /// First segment of each block.
    pub seg_start: Vec<u32>,
    /// `iseg[ibase[b] + i]`: segment of instruction `i` of block `b`.
    ibase: Vec<u32>,
    iseg: Vec<u32>,
    /// Number of segments.
    total: u32,
    /// Dominator-tree pre-order number and last pre-order number in the subtree of every
    /// segment (`NONE` when unreachable from the entry).
    dom_pre: Vec<u32>,
    dom_last: Vec<u32>,
}

/// Push the segment of each block target of terminator `t` (`seg_start[target]`, in
/// `ir::term_arms` order, targets `>= nb` skipped, duplicates of the current `d` list
/// skipped).
fn push_term_segs(t: &SsaTerm, nb: u32, seg_start: &[u32], d: &mut Dedup, out: &mut Vec<u32>) {
    match t {
        SsaTerm::Jump { target, .. } => {
            if target.0 < nb {
                d.push(out, seg_start[target.0 as usize]);
            }
        }
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            if then_bb.0 < nb {
                d.push(out, seg_start[then_bb.0 as usize]);
            }
            if else_bb.0 < nb {
                d.push(out, seg_start[else_bb.0 as usize]);
            }
        }
        SsaTerm::Switch { cases, default, .. } => {
            let mut k = 0;
            while k < cases.len() {
                let c = cases[k].target.0;
                if c < nb {
                    d.push(out, seg_start[c as usize]);
                }
                k += 1;
            }
            if default.0 < nb {
                d.push(out, seg_start[default.0 as usize]);
            }
        }
        _ => {}
    }
}

pub fn build_seg(f: &SsaFunction) -> SegCfg {
    let n = f.blocks.len();
    let mut seg_start: Vec<u32> = Vec::with_capacity(n);
    let mut ibase: Vec<u32> = Vec::with_capacity(n + 1);
    let mut ninstr = 0usize;
    let mut b = 0;
    while b < n {
        ninstr += f.blocks[b].instrs.len();
        b += 1;
    }
    let mut iseg: Vec<u32> = Vec::with_capacity(ninstr);
    let mut total: u32 = 0;
    b = 0;
    while b < n {
        seg_start.push(total);
        ibase.push(iseg.len() as u32);
        let blk = &f.blocks[b];
        let mut cur = total;
        let mut i = 0;
        while i < blk.instrs.len() {
            iseg.push(cur);
            if ir::instr_side_exit(&blk.instrs[i]).is_some() {
                cur += 1;
            }
            i += 1;
        }
        total = cur + 1;
        b += 1;
    }
    ibase.push(iseg.len() as u32);
    // Successors in CSR form: `slist[sstart[s]..sstart[s + 1]]` (segments in order).
    let ns = total as usize;
    let mut sstart: Vec<u32> = Vec::with_capacity(ns + 1);
    let mut slist: Vec<u32> = Vec::new();
    let nb = n as u32;
    let mut d = Dedup::new(ns + 1);
    b = 0;
    while b < n {
        let blk = &f.blocks[b];
        sstart.push(slist.len() as u32);
        d.next_list();
        let mut i = 0;
        while i < blk.instrs.len() {
            if let Some(t) = ir::instr_side_exit(&blk.instrs[i]) {
                if t.0 < nb {
                    d.push(&mut slist, seg_start[t.0 as usize]);
                }
                let nxt = iseg[ibase[b] as usize + i] + 1;
                d.push(&mut slist, nxt);
                sstart.push(slist.len() as u32);
                d.next_list();
            }
            i += 1;
        }
        push_term_segs(&blk.term, nb, &seg_start, &mut d, &mut slist);
        b += 1;
    }
    sstart.push(slist.len() as u32);
    let (dom_pre, dom_last) = dom_intervals(ns, &sstart, &slist);
    SegCfg {
        seg_start,
        ibase,
        iseg,
        total,
        dom_pre,
        dom_last,
    }
}

/// Dominator tree (Cooper–Harvey–Kennedy) of the graph `succs(s) =
/// slist[sstart[s]..sstart[s + 1]]` rooted at node 0, as pre-order intervals: `(dom_pre,
/// dom_last)`, `NONE` for nodes unreachable from the root.
fn dom_intervals(n: usize, sstart: &[u32], slist: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut dom_pre: Vec<u32> = Vec::new();
    dom_pre.resize(n, NONE);
    let mut dom_last: Vec<u32> = Vec::new();
    dom_last.resize(n, NONE);
    if n == 0 {
        return (dom_pre, dom_last);
    }
    // Reverse post-order of the nodes reachable from 0.
    let mut post: Vec<u32> = Vec::with_capacity(n);
    let mut visited = BitSet::new(n);
    let mut st: Stack<(u32, u32)> = Stack::new();
    visited.insert(0);
    st.push((0, sstart[0]));
    while !st.is_empty() {
        let top = st.top_mut();
        let (x, k) = *top;
        if k < sstart[x as usize + 1] {
            top.1 = k + 1;
            let s = slist[k as usize];
            if visited.insert(s as usize) {
                st.push((s, sstart[s as usize]));
            }
        } else {
            post.push(x);
            st.take();
        }
    }
    let m = post.len();
    let mut rpo_index: Vec<u32> = Vec::new();
    rpo_index.resize(n, NONE);
    let mut i = 0;
    while i < m {
        rpo_index[post[m - 1 - i] as usize] = i as u32;
        i += 1;
    }
    // Predecessors (reachable sources only) in CSR form.
    let mut pstart: Vec<u32> = Vec::new();
    pstart.resize(n + 1, 0);
    let mut x = 0;
    while x < n {
        if rpo_index[x] != NONE {
            let mut k = sstart[x] as usize;
            while k < sstart[x + 1] as usize {
                pstart[slist[k] as usize + 1] += 1;
                k += 1;
            }
        }
        x += 1;
    }
    x = 0;
    while x < n {
        pstart[x + 1] += pstart[x];
        x += 1;
    }
    let mut fill: Vec<u32> = Vec::new();
    fill.resize(n, 0);
    let mut plist: Vec<u32> = Vec::new();
    plist.resize(pstart[n] as usize, 0);
    x = 0;
    while x < n {
        if rpo_index[x] != NONE {
            let mut k = sstart[x] as usize;
            while k < sstart[x + 1] as usize {
                let t = slist[k] as usize;
                plist[(pstart[t] + fill[t]) as usize] = x as u32;
                fill[t] += 1;
                k += 1;
            }
        }
        x += 1;
    }
    let mut idom: Vec<u32> = Vec::new();
    idom.resize(n, NONE);
    idom[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        let mut r = 1;
        while r < m {
            let blk = post[m - 1 - r] as usize;
            let mut new_idom = NONE;
            let mut k = pstart[blk] as usize;
            while k < pstart[blk + 1] as usize {
                let pr = plist[k];
                if idom[pr as usize] != NONE {
                    if new_idom == NONE {
                        new_idom = pr;
                    } else {
                        new_idom = intersect(&idom, &rpo_index, pr, new_idom);
                    }
                }
                k += 1;
            }
            if new_idom != idom[blk] {
                idom[blk] = new_idom;
                changed = true;
            }
            r += 1;
        }
    }
    // Dominator tree children (CSR, reusing `pstart` / `fill`), then pre-order numbering.
    let mut kid_start: Vec<u32> = Vec::new();
    kid_start.resize(n + 1, 0);
    i = 1;
    while i < m {
        let d = idom[post[m - 1 - i] as usize];
        if d != NONE {
            kid_start[d as usize + 1] += 1;
        }
        i += 1;
    }
    x = 0;
    while x < n {
        kid_start[x + 1] += kid_start[x];
        fill[x] = kid_start[x];
        x += 1;
    }
    let mut kids: Vec<u32> = Vec::new();
    kids.resize(kid_start[n] as usize, 0);
    i = 1;
    while i < m {
        let c = post[m - 1 - i];
        let d = idom[c as usize];
        if d != NONE {
            kids[fill[d as usize] as usize] = c;
            fill[d as usize] += 1;
        }
        i += 1;
    }
    let mut counter: u32 = 0;
    let mut st2: Stack<(u32, u32)> = Stack::new();
    dom_pre[0] = counter;
    counter += 1;
    st2.push((0, 0));
    while !st2.is_empty() {
        let top = st2.top_mut();
        let (blk, k) = *top;
        let lo = kid_start[blk as usize];
        let hi = kid_start[blk as usize + 1];
        if lo + k < hi {
            top.1 = k + 1;
            let c = kids[(lo + k) as usize];
            dom_pre[c as usize] = counter;
            counter += 1;
            st2.push((c, 0));
        } else {
            dom_last[blk as usize] = counter - 1;
            st2.take();
        }
    }
    (dom_pre, dom_last)
}

impl SegCfg {
    /// Segment of program point `(block, idx)` where `idx == instrs.len()` is the terminator.
    pub fn point_seg(&self, block: u32, idx: u32) -> u32 {
        let b = block as usize;
        let lo = self.ibase[b];
        let len = self.ibase[b + 1] - lo;
        if idx < len {
            self.iseg[(lo + idx) as usize]
        } else if len == 0 {
            self.seg_start[b]
        } else {
            // The terminator follows the last instruction; a side-exiting last
            // instruction opens one more segment.
            self.last_seg(block)
        }
    }

    fn last_seg(&self, block: u32) -> u32 {
        let b = block as usize;
        if b + 1 < self.seg_start.len() {
            self.seg_start[b + 1] - 1
        } else {
            self.total - 1
        }
    }

    /// Is block `b` reachable from the entry? (The same as `build(f).reachable(b)`: the
    /// segments of a block form a chain entered at its first segment, and the segment
    /// edges between blocks are exactly the block edges.)
    pub fn block_reachable(&self, b: usize) -> bool {
        b < self.seg_start.len() && self.dom_pre[self.seg_start[b] as usize] != NONE
    }

    fn dominates(&self, a: usize, b: usize) -> bool {
        if self.dom_pre[a] == NONE || self.dom_pre[b] == NONE {
            false
        } else {
            self.dom_pre[a] <= self.dom_pre[b] && self.dom_pre[b] <= self.dom_last[a]
        }
    }

    /// Is the value defined at `def` available at program point `(ub, ui)`?
    pub fn available(&self, f: &SsaFunction, def: DefSite, ub: u32, ui: u32) -> bool {
        let useg = self.point_seg(ub, ui);
        match def {
            DefSite::Param { block, .. } => {
                self.dominates(self.seg_start[block as usize] as usize, useg as usize)
            }
            DefSite::Instr { block, idx } => {
                let side =
                    ir::instr_side_exit(&f.blocks[block as usize].instrs[idx as usize]).is_some();
                let at = self.iseg[(self.ibase[block as usize] + idx) as usize];
                let dseg = if side { at + 1 } else { at };
                if dseg == useg {
                    // Same segment: definition must precede the use (a side-exiting def
                    // opens the segment, so any use in it comes after).
                    block == ub && (side || idx < ui)
                } else {
                    self.dominates(dseg as usize, useg as usize)
                }
            }
            DefSite::Undef | DefSite::Multi => false,
        }
    }
}

/// Where a value is defined.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefSite {
    Undef,
    Param {
        block: u32,
        idx: u32,
    },
    Instr {
        block: u32,
        idx: u32,
    },
    /// Defined more than once (malformed).
    Multi,
}

pub fn def_sites(f: &SsaFunction) -> Vec<DefSite> {
    let mut d = Vec::new();
    d.resize(f.val_types.len(), DefSite::Undef);
    let mut b = 0;
    let mut defs: Vec<ValId> = Vec::new();
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut p = 0;
        while p < blk.params.len() {
            set_def(
                &mut d,
                blk.params[p],
                DefSite::Param {
                    block: b as u32,
                    idx: p as u32,
                },
            );
            p += 1;
        }
        let mut i = 0;
        while i < blk.instrs.len() {
            defs.resize(0, ValId(0));
            ir::instr_defs(&blk.instrs[i], &mut defs);
            let mut k = 0;
            while k < defs.len() {
                set_def(
                    &mut d,
                    defs[k],
                    DefSite::Instr {
                        block: b as u32,
                        idx: i as u32,
                    },
                );
                k += 1;
            }
            i += 1;
        }
        b += 1;
    }
    d
}

fn set_def(d: &mut Vec<DefSite>, v: ValId, s: DefSite) {
    let i = v.0 as usize;
    if i >= d.len() {
        d.resize(i + 1, DefSite::Undef);
        d[i] = DefSite::Multi;
    } else if d[i] == DefSite::Undef {
        d[i] = s;
    } else {
        d[i] = DefSite::Multi;
    }
}

/// Number of uses of each value (instructions + terminators, block args included).
pub fn use_counts(f: &SsaFunction) -> Vec<u32> {
    let mut c = Vec::new();
    c.resize(f.val_types.len(), 0u32);
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            uses.clear();
            ir::instr_uses(&blk.instrs[i], &mut uses);
            bump(&mut c, &uses);
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        bump(&mut c, &uses);
        b += 1;
    }
    c
}

fn bump(c: &mut [u32], uses: &[ValId]) {
    let mut k = 0;
    while k < uses.len() {
        let i = uses[k].0 as usize;
        if i < c.len() {
            c[i] = c[i].saturating_add(1);
        }
        k += 1;
    }
}

/// Loop membership per block: `loop_depth[b]` = number of natural loops containing `b`,
/// `headers` = loop headers (targets of back edges `t -> h` with `h dom t`).
pub struct Loops {
    pub headers: Vec<u32>,
    /// `bodies[k]` = blocks of the natural loop of `headers[k]` (header included).
    pub bodies: Vec<BitSet>,
    pub depth: Vec<u32>,
}

pub fn natural_loops(f: &SsaFunction, cfg: &Cfg) -> Loops {
    let n = f.blocks.len();
    let mut headers: Vec<u32> = Vec::new();
    let mut bodies: Vec<BitSet> = Vec::new();
    let mut st: Stack<u32> = Stack::new();
    let mut r = 0;
    while r < cfg.rpo.len() {
        let h = cfg.rpo[r] as usize;
        // A header has a back edge `t -> h` with `h dom t`; only headers get a body set
        // (Track 10B: one `n`-bit set per block made loop detection quadratic).
        let mut is_header = false;
        let mut p = 0;
        while p < cfg.preds[h].len() {
            let t = cfg.preds[h][p] as usize;
            if cfg.reachable(t) && cfg.dominates(h, t) {
                is_header = true;
            }
            p += 1;
        }
        if is_header {
            let mut body = BitSet::new(n);
            p = 0;
            while p < cfg.preds[h].len() {
                let t = cfg.preds[h][p] as usize;
                if cfg.reachable(t) && cfg.dominates(h, t) && t != h && body.insert(t) {
                    st.push(t as u32);
                }
                p += 1;
            }
            body.insert(h);
            while !st.is_empty() {
                let x = st.take() as usize;
                let mut q = 0;
                while q < cfg.preds[x].len() {
                    let y = cfg.preds[x][q] as usize;
                    if cfg.reachable(y) && body.insert(y) {
                        st.push(y as u32);
                    }
                    q += 1;
                }
            }
            headers.push(h as u32);
            bodies.push(body);
        }
        r += 1;
    }
    let mut depth = Vec::new();
    depth.resize(n, 0u32);
    let mut k = 0;
    while k < bodies.len() {
        let mut b = 0;
        while b < n {
            if bodies[k].contains(b) {
                depth[b] += 1;
            }
            b += 1;
        }
        k += 1;
    }
    Loops {
        headers,
        bodies,
        depth,
    }
}

/// Soft real-time invariant: does the CFG contain a cycle (among reachable blocks) that
/// passes through no `RedsCheck`? Blocks containing a `RedsCheck` cut every cycle through
/// them; the remaining subgraph must be acyclic.
pub fn has_reds_free_cycle(f: &SsaFunction) -> bool {
    let cfg = build(f);
    let n = f.blocks.len();
    let mut cut = BitSet::new(n);
    let mut b = 0;
    while b < n {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            if let SsaInstr::RedsCheck { .. } = f.blocks[b].instrs[i] {
                cut.insert(b);
            }
            i += 1;
        }
        b += 1;
    }
    // Kahn's algorithm on the reachable, uncut subgraph.
    let mut indeg = Vec::new();
    indeg.resize(n, 0u32);
    let mut alive = 0usize;
    b = 0;
    while b < n {
        if cfg.reachable(b) && !cut.contains(b) {
            alive += 1;
            let mut k = 0;
            while k < cfg.succs[b].len() {
                let s = cfg.succs[b][k] as usize;
                if !cut.contains(s) {
                    indeg[s] += 1;
                }
                k += 1;
            }
        }
        b += 1;
    }
    let mut st: Stack<u32> = Stack::new();
    b = 0;
    while b < n {
        if cfg.reachable(b) && !cut.contains(b) && indeg[b] == 0 {
            st.push(b as u32);
        }
        b += 1;
    }
    let mut removed = 0usize;
    while !st.is_empty() {
        let x = st.take() as usize;
        removed += 1;
        let mut k = 0;
        while k < cfg.succs[x].len() {
            let s = cfg.succs[x][k] as usize;
            if !cut.contains(s) {
                indeg[s] -= 1;
                if indeg[s] == 0 {
                    st.push(s as u32);
                }
            }
            k += 1;
        }
    }
    removed != alive
}

/// Is `t` a 64-bit general-purpose integer-like representation?
pub fn is_gpr_type(t: ValType) -> bool {
    !matches!(t, ValType::F64)
}
