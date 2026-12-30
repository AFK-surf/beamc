//! Closed-world call graph: address-taken set and recursion (SCC) detection.

use super::util::{BitSet, Stack};
use crate::ssa::{self, PrimOp, SsaFunction, SsaInstr, SsaProgram};
use alloc::vec::Vec;

/// Extract in-range `MakeFun` targets and direct call edges (`CallDirect` / `TailCallDirect`)
/// of one function in a single pass, filtering to `< nf` in place.
pub fn scan_function_refs(f: &SsaFunction, nf: usize) -> (Vec<u32>, Vec<u32>) {
    let mut made = Vec::new();
    let mut callees = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            let (direct, fun_ref) = ssa::instr_func_refs(&blk.instrs[i]);
            if let Some(m) = fun_ref {
                if (m as usize) < nf {
                    made.push(m);
                }
            }
            if let Some(c) = direct {
                if (c as usize) < nf {
                    callees.push(c);
                }
            }
            i += 1;
        }
        if let Some(c) = ssa::term_direct_callee(&blk.term) {
            if (c as usize) < nf {
                callees.push(c);
            }
        }
        b += 1;
    }
    (made, callees)
}

/// Functions reachable other than through `CallDirect`/`TailCallDirect`: exported
/// functions (also apply targets), `-on_load` functions and every `MakeFun` closure
/// target. Their parameters can receive arbitrary terms.
pub fn address_taken(p: &SsaProgram) -> BitSet {
    let nf = p.functions.len();
    let mut s = BitSet::new(nf);
    let mut k = 0;
    while k < p.exports.len() {
        let f = p.exports[k].3 .0 as usize;
        if f < nf {
            s.insert(f);
        }
        k += 1;
    }
    k = 0;
    while k < p.on_load.len() {
        let f = p.on_load[k].0 as usize;
        if f < nf {
            s.insert(f);
        }
        k += 1;
    }
    let mut fi = 0;
    while fi < nf {
        let f = &p.functions[fi];
        let mut b = 0;
        while b < f.blocks.len() {
            let instrs = &f.blocks[b].instrs;
            let mut i = 0;
            while i < instrs.len() {
                let (_, fun_ref) = ssa::instr_func_refs(&instrs[i]);
                if let Some(m) = fun_ref {
                    if (m as usize) < nf {
                        s.insert(m as usize);
                    }
                }
                i += 1;
            }
            b += 1;
        }
        fi += 1;
    }
    s
}

/// A `-nifs` stub: a loaded NIF may replace the body at `PrimOp::NifStart`, so core never
/// trusts its results, never inlines, clones or specializes it.
pub fn is_nif_stub(f: &SsaFunction) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            if let SsaInstr::Prim { op: PrimOp::NifStart, .. } = &f.blocks[b].instrs[i] {
                found = true;
            }
            i += 1;
        }
        b += 1;
    }
    found
}

/// Direct callees of each function (deduplicated not required).
pub fn callees(p: &SsaProgram) -> Vec<Vec<u32>> {
    let nf = p.functions.len();
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(nf);
    let mut fi = 0;
    while fi < nf {
        out.push(function_callees(&p.functions[fi], nf));
        fi += 1;
    }
    out
}

fn function_callees(f: &SsaFunction, nf: usize) -> Vec<u32> {
    let mut cs = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            let (direct, _) = ssa::instr_func_refs(&blk.instrs[i]);
            if let Some(c) = direct {
                if (c as usize) < nf {
                    cs.push(c);
                }
            }
            i += 1;
        }
        if let Some(c) = ssa::term_direct_callee(&blk.term) {
            if (c as usize) < nf {
                cs.push(c);
            }
        }
        b += 1;
    }
    cs
}

/// Read-only view of a dense `0..node_count()` directed call graph for Aeneas-clean
/// whole-graph SCC queries without copying adjacency lists.
pub(crate) trait CallGraph {
    fn node_count(&self) -> usize;
    fn edge_count(&self, node: usize) -> usize;
    fn edge_target(&self, node: usize, edge: usize) -> usize;
}

impl CallGraph for Vec<Vec<u32>> {
    fn node_count(&self) -> usize {
        self.len()
    }
    fn edge_count(&self, node: usize) -> usize {
        self[node].len()
    }
    fn edge_target(&self, node: usize, edge: usize) -> usize {
        self[node][edge] as usize
    }
}

/// Nodes that lie on a cycle (self-loop or non-trivial SCC with `|SCC| >= 2`), computed
/// with an iterative Tarjan SCC over `g`. Out-of-bounds edge targets (`>= g.node_count()`)
/// are ignored.
pub(crate) fn recursive_nodes<G: CallGraph>(g: &G) -> BitSet {
    let n = g.node_count();
    let none = u32::MAX;
    let mut index: Vec<u32> = Vec::new();
    index.resize(n, none);
    let mut low: Vec<u32> = Vec::new();
    low.resize(n, 0);
    let mut on_stack = BitSet::new(n);
    let mut scc_stack: Stack<u32> = Stack::new();
    let mut work: Stack<(u32, u32)> = Stack::new();
    let mut rec = BitSet::new(n);
    let mut counter: u32 = 0;
    let mut root = 0;
    while root < n {
        if index[root] == none {
            work.push((root as u32, 0));
            index[root] = counter;
            low[root] = counter;
            counter += 1;
            scc_stack.push(root as u32);
            on_stack.insert(root);
            while !work.is_empty() {
                let top = work.top_mut();
                let (v, k) = *top;
                let vu = v as usize;
                if (k as usize) < g.edge_count(vu) {
                    top.1 = k + 1;
                    let w = g.edge_target(vu, k as usize);
                    if w < n {
                        if w == vu {
                            rec.insert(vu);
                        }
                        if index[w] == none {
                            index[w] = counter;
                            low[w] = counter;
                            counter += 1;
                            scc_stack.push(w as u32);
                            on_stack.insert(w);
                            work.push((w as u32, 0));
                        } else if on_stack.contains(w) && index[w] < low[vu] {
                            low[vu] = index[w];
                        }
                    }
                } else {
                    work.take();
                    if !work.is_empty() {
                        let parent = work.top_mut().0 as usize;
                        if low[vu] < low[parent] {
                            low[parent] = low[vu];
                        }
                    }
                    if low[vu] == index[vu] {
                        let first = scc_stack.take();
                        on_stack.clear_bit(first as usize);
                        if first as usize != vu {
                            rec.insert(first as usize);
                            let mut done = false;
                            while !done {
                                let x = scc_stack.take();
                                on_stack.clear_bit(x as usize);
                                rec.insert(x as usize);
                                if x as usize == vu {
                                    done = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        root += 1;
    }
    rec
}

/// Functions that lie on a call-graph cycle (non-trivial SCC or self loop), computed
/// with an iterative Tarjan.
pub fn recursive_set(p: &SsaProgram) -> BitSet {
    let g = callees(p);
    recursive_nodes(&g)
}

#[cfg(test)]
mod tests {
    use super::{recursive_nodes, BitSet};
    use alloc::vec;
    use alloc::vec::Vec;

    /// Reference oracle via transitive closure: node `u` is recursive iff `u` can reach `u`
    /// along at least one in-bounds edge.
    fn closure_recursive(adj: &[Vec<u32>]) -> Vec<bool> {
        let n = adj.len();
        let mut reach = vec![vec![false; n]; n];
        for (u, edges) in adj.iter().enumerate() {
            for &w in edges {
                let wu = w as usize;
                if wu < n {
                    reach[u][wu] = true;
                }
            }
        }
        for k in 0..n {
            for i in 0..n {
                if reach[i][k] {
                    for j in 0..n {
                        if reach[k][j] {
                            reach[i][j] = true;
                        }
                    }
                }
            }
        }
        (0..n).map(|i| reach[i][i]).collect()
    }

    fn bitset_to_vec(bs: &BitSet, n: usize) -> Vec<bool> {
        (0..n).map(|i| bs.contains(i)).collect()
    }

    #[test]
    fn recursive_nodes_handles_self_loops_sccs_multi_edges_oob_and_chains() {
        // Empty graph.
        let empty: Vec<Vec<u32>> = vec![];
        assert_eq!(bitset_to_vec(&recursive_nodes(&empty), 0), Vec::<bool>::new());

        // Chain 0 -> 1 -> 2 -> 3 with out-of-bounds edges and duplicate edges: no cycles.
        let chain = vec![
            vec![1, 1, 99, u32::MAX],
            vec![2, 4],
            vec![3, 3, 100],
            vec![4, 5],
        ];
        assert_eq!(
            bitset_to_vec(&recursive_nodes(&chain), chain.len()),
            vec![false, false, false, false]
        );

        // Mixed graph:
        // 0 -> 1 (entry chain into SCC {1,2,3})
        // 1 -> 2, 1 -> 2 (duplicate edge), 1 -> 99 (oob)
        // 2 -> 3, 2 -> 4 (exit edge to chain)
        // 3 -> 1 (closes 3-cycle)
        // 4 -> 5 (acyclic exit chain)
        // 5 -> 6 (acyclic exit chain into self-loop 6)
        // 6 -> 6, 6 -> 6, 6 -> u32::MAX (self-loop with duplicates + oob)
        // 7 -> 8, 8 -> 7 (separate 2-cycle)
        // 9 -> [] (isolated)
        let mixed = vec![
            vec![1],
            vec![2, 2, 99],
            vec![3, 4],
            vec![1],
            vec![5],
            vec![6],
            vec![6, 6, u32::MAX],
            vec![8],
            vec![7],
            vec![],
        ];
        let expected = closure_recursive(&mixed);
        assert_eq!(
            expected,
            vec![false, true, true, true, false, false, true, true, true, false]
        );
        assert_eq!(bitset_to_vec(&recursive_nodes(&mixed), mixed.len()), expected);
    }

    #[test]
    fn recursive_nodes_matches_transitive_closure_on_all_4_node_graphs() {
        let n = 4usize;
        let mut adj = vec![Vec::new(); n];
        for mask in 0u32..(1u32 << (n * n)) {
            for (u, edges) in adj.iter_mut().enumerate() {
                edges.clear();
                for v in 0..n {
                    if (mask >> (u * n + v)) & 1 != 0 {
                        edges.push(v as u32);
                    }
                }
            }
            let got = bitset_to_vec(&recursive_nodes(&adj), n);
            let want = closure_recursive(&adj);
            assert_eq!(got, want, "mismatch on 4-node graph mask={mask:#06x}");
        }
    }

    #[test]
    fn recursive_nodes_matches_transitive_closure_with_multi_edges_and_oob() {
        // Deterministic pseudo-random graphs on n = 6 with duplicate edges and OOB targets.
        let n = 6usize;
        let mut state: u64 = 0x5eed_cafe_1234_5678;
        for case in 0..256 {
            let mut adj = vec![Vec::new(); n];
            for edges in &mut adj {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let deg = ((state >> 32) as usize) % 6;
                for _ in 0..deg {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    let raw = ((state >> 32) as u32) % 9;
                    let target = if raw == 8 { u32::MAX } else { raw };
                    edges.push(target);
                }
            }
            let got = bitset_to_vec(&recursive_nodes(&adj), n);
            let want = closure_recursive(&adj);
            assert_eq!(got, want, "mismatch on case {case}: adj={adj:?}");
        }
    }

    #[test]
    fn recursive_nodes_deep_chain_and_cycle() {
        let n = 512usize;
        let mut chain: Vec<Vec<u32>> = (0..n)
            .map(|i| if i + 1 < n { vec![(i + 1) as u32] } else { vec![] })
            .collect();
        assert_eq!(bitset_to_vec(&recursive_nodes(&chain), n), vec![false; n]);
        // Close the chain into a 512-node cycle.
        chain[n - 1].push(0);
        assert_eq!(bitset_to_vec(&recursive_nodes(&chain), n), vec![true; n]);
    }
}
