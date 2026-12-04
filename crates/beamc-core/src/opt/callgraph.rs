//! Closed-world call graph: address-taken set and recursion (SCC) detection.

use super::util::{BitSet, Stack};
use crate::ssa::{PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm};
use alloc::vec::Vec;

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
            let mut i = 0;
            while i < f.blocks[b].instrs.len() {
                mark_closure_target(&f.blocks[b].instrs[i], nf, &mut s);
                i += 1;
            }
            b += 1;
        }
        fi += 1;
    }
    s
}

fn mark_closure_target(instr: &SsaInstr, nf: usize, targets: &mut BitSet) {
    if let SsaInstr::MakeFun { callee, .. } = instr {
        if (callee.0 as usize) < nf {
            targets.insert(callee.0 as usize);
        }
    }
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
        append_block_callees(&f.blocks[b], nf, &mut cs);
        b += 1;
    }
    cs
}

fn append_block_callees(blk: &crate::ssa::SsaBlock, nf: usize, out: &mut Vec<u32>) {
    let mut i = 0;
    while i < blk.instrs.len() {
        push_instr_callee(&blk.instrs[i], nf, out);
        i += 1;
    }
    push_tail_callee(&blk.term, nf, out);
}

fn push_instr_callee(instr: &SsaInstr, nf: usize, out: &mut Vec<u32>) {
    if let SsaInstr::CallDirect { callee, .. } = instr {
        if (callee.0 as usize) < nf {
            out.push(callee.0);
        }
    }
}

fn push_tail_callee(term: &SsaTerm, nf: usize, out: &mut Vec<u32>) {
    if let SsaTerm::TailCallDirect { callee, .. } = term {
        if (callee.0 as usize) < nf {
            out.push(callee.0);
        }
    }
}

/// Functions that lie on a call-graph cycle (non-trivial SCC or self loop), computed
/// with an iterative Tarjan.
pub fn recursive_set(p: &SsaProgram) -> BitSet {
    let g = callees(p);
    let n = g.len();
    let none = u32::MAX;
    let mut index: Vec<u32> = Vec::new();
    index.resize(n, none);
    let mut low: Vec<u32> = Vec::new();
    low.resize(n, 0);
    let mut on_stack = BitSet::new(n);
    let mut scc_stack: Stack<u32> = Stack::new();
    let mut rec = BitSet::new(n);
    let mut counter: u32 = 0;
    let mut root = 0;
    while root < n {
        if index[root] == none {
            let mut work: Stack<(u32, u32)> = Stack::new();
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
                if (k as usize) < g[vu].len() {
                    top.1 = k + 1;
                    let w = g[vu][k as usize] as usize;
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
                } else {
                    work.take();
                    if !work.is_empty() {
                        let parent = work.top_mut().0 as usize;
                        if low[vu] < low[parent] {
                            low[parent] = low[vu];
                        }
                    }
                    if low[vu] == index[vu] {
                        // Pop the SCC.
                        let mut members: Vec<u32> = Vec::new();
                        let mut done = false;
                        while !done {
                            let x = scc_stack.take();
                            on_stack.clear_bit(x as usize);
                            members.push(x);
                            if x as usize == vu {
                                done = true;
                            }
                        }
                        if members.len() > 1 {
                            let mut m = 0;
                            while m < members.len() {
                                rec.insert(members[m] as usize);
                                m += 1;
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
