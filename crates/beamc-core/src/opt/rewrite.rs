//! Shared rewriting machinery: fresh values (keeping facts dense), substitution,
//! dead-code elimination (including dead block parameters), unreachable-block
//! compaction and entry-block prepending.

use super::cfg::{self, DefSite};
use super::facts::Facts;
use super::ir;
use super::util::{BitSet, Stack};
use crate::ssa::{BlockId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use crate::witness::ValFact;
use alloc::vec::Vec;

/// Allocate a fresh value of type `ty` in function `fi`, recording its fact.
pub fn new_val(
    f: &mut SsaFunction,
    facts: &mut Facts,
    fi: usize,
    ty: ValType,
    fact: ValFact,
) -> ValId {
    let v = ValId(f.val_types.len() as u32);
    f.val_types.push(ty);
    facts.push_val(fi, fact);
    v
}

/// Identity substitution of the right size.
pub fn identity_subst(n: usize) -> Vec<ValId> {
    let mut s = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        s.push(ValId(i as u32));
        i += 1;
    }
    s
}

/// Resolve substitution chains (`a -> b -> c` becomes `a -> c`). Chains are acyclic
/// by construction (a value is only replaced by a value that dominates it).
pub fn resolve_subst(s: &mut [ValId]) {
    let n = s.len();
    let mut i = 0;
    while i < n {
        let mut cur = s[i];
        let mut steps = 0;
        while (cur.0 as usize) < n && s[cur.0 as usize] != cur && steps < n {
            cur = s[cur.0 as usize];
            steps += 1;
        }
        s[i] = cur;
        i += 1;
    }
}

pub fn apply_subst(f: &mut SsaFunction, s: &mut [ValId]) {
    resolve_subst(s);
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            ir::instr_subst_uses(&mut f.blocks[b].instrs[i], s);
            i += 1;
        }
        ir::term_subst_uses(&mut f.blocks[b].term, s);
        b += 1;
    }
}

/// Instructions DCE may delete when all their results are dead.
pub fn removable(f: &SsaFunction, i: &SsaInstr) -> bool {
    removable_with_types(&f.val_types, i)
}

fn removable_with_types(val_types: &[ValType], i: &SsaInstr) -> bool {
    if ir::is_pure(i) {
        return true;
    }
    match i {
        SsaInstr::Add {
            dst,
            overflow: None,
            ..
        }
        | SsaInstr::Sub {
            dst,
            overflow: None,
            ..
        }
        | SsaInstr::Mul {
            dst,
            overflow: None,
            ..
        } => (dst.0 as usize) < val_types.len() && matches!(val_types[dst.0 as usize], ValType::I64),
        // `BoxI64` is a pure allocator: its only effect is the heap write at its result; if
        // the result is dead, no one can observe the allocation. `spec` leaves exactly this
        // pattern in a hot loop whose back-edge carries only the I64 shadow (the `Term`
        // sibling is dead) — removing it unlocks adjacent-arith coalescing and shaves two
        // instructions and a heap-slot per iteration.
        SsaInstr::BoxI64 { .. } => true,
        _ => false,
    }
}

/// Incoming normal edges per block: `(pred, arm)` (`ir::ARM_*`).
pub fn in_edges(f: &SsaFunction) -> Vec<Vec<(u32, u32)>> {
    let mut e: Vec<Vec<(u32, u32)>> = Vec::with_capacity(f.blocks.len());
    let mut b = 0;
    while b < f.blocks.len() {
        e.push(Vec::new());
        b += 1;
    }
    let mut arms: Vec<(u32, BlockId)> = Vec::new();
    b = 0;
    while b < f.blocks.len() {
        arms.resize(0, (0, BlockId(0)));
        ir::term_arms(&f.blocks[b].term, &mut arms);
        let mut k = 0;
        while k < arms.len() {
            let t = arms[k].1 .0 as usize;
            if t < e.len() {
                e[t].push((b as u32, arms[k].0));
            }
            k += 1;
        }
        b += 1;
    }
    e
}

/// The block argument passed on edge `(pred, arm)` at position `k`.
pub fn edge_arg(f: &SsaFunction, pred: u32, arm: u32, k: usize) -> Option<ValId> {
    match ir::arm_args(&f.blocks[pred as usize].term, arm) {
        Some(a) => {
            if k < a.len() {
                Some(a[k])
            } else {
                None
            }
        }
        None => None,
    }
}
#[inline(always)]
fn mark(live: &mut BitSet, st: &mut Stack<u32>, v: ValId) {
    if live.insert(v.0 as usize) {
        st.push(v.0);
    }
}

#[inline]
fn mark_uses(values: &[ValId], live: &mut BitSet, stack: &mut Stack<u32>) {
    let mut k = 0;
    while k < values.len() {
        mark(live, stack, values[k]);
        k += 1;
    }
}

#[inline]
fn mark_instr_uses(
    instr: &SsaInstr,
    uses: &mut Vec<ValId>,
    live: &mut BitSet,
    stack: &mut Stack<u32>,
) {
    uses.resize(0, ValId(0));
    ir::instr_uses(instr, uses);
    mark_uses(uses, live, stack);
}

fn mark_effect_roots(
    val_types: &[ValType],
    instrs: &[SsaInstr],
    uses: &mut Vec<ValId>,
    live: &mut BitSet,
    stack: &mut Stack<u32>,
) {
    let mut i = 0;
    while i < instrs.len() {
        let instr = &instrs[i];
        if !removable_with_types(val_types, instr) {
            mark_instr_uses(instr, uses, live, stack);
        }
        i += 1;
    }
}

fn mark_term_roots(
    term: &SsaTerm,
    uses: &mut Vec<ValId>,
    live: &mut BitSet,
    stack: &mut Stack<u32>,
) {
    match term {
        SsaTerm::Jump { .. } => {}
        SsaTerm::Branch { cond, .. } => mark(live, stack, *cond),
        SsaTerm::Switch { val, .. } => mark(live, stack, *val),
        _ => {
            uses.resize(0, ValId(0));
            ir::term_uses(term, uses);
            mark_uses(uses, live, stack);
        }
    }
}

fn mark_incoming_args(
    f: &SsaFunction,
    incoming: &[(u32, u32)],
    param: usize,
    live: &mut BitSet,
    stack: &mut Stack<u32>,
) {
    let mut k = 0;
    while k < incoming.len() {
        let (pred, arm) = incoming[k];
        if let Some(arg) = edge_arg(f, pred, arm, param) {
            mark(live, stack, arg);
        }
        k += 1;
    }
}

/// Aggressive dead-code elimination (mark-live from effects, through block params).
pub fn dce(f: &mut SsaFunction) {
    let n = f.val_types.len();
    let defs = cfg::def_sites(f);
    let edges = in_edges(f);
    let mut live = BitSet::new(n);
    let mut st: Stack<u32> = Stack::new();
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        mark_effect_roots(&f.val_types, &blk.instrs, &mut uses, &mut live, &mut st);
        mark_term_roots(&blk.term, &mut uses, &mut live, &mut st);
        b += 1;
    }
    // Entry params are the ABI: always live.
    let mut p = 0;
    while p < f.blocks[0].params.len() {
        mark(&mut live, &mut st, f.blocks[0].params[p]);
        p += 1;
    }
    while !st.is_empty() {
        let v = st.take() as usize;
        if v < defs.len() {
            match defs[v] {
                DefSite::Instr { block, idx } => {
                    mark_instr_uses(
                        &f.blocks[block as usize].instrs[idx as usize],
                        &mut uses,
                        &mut live,
                        &mut st,
                    );
                }
                DefSite::Param { block, idx } => {
                    mark_incoming_args(f, &edges[block as usize], idx as usize, &mut live, &mut st);
                }
                _ => {}
            }
        }
    }
    let mut ds: Vec<ValId> = Vec::new();
    let mut dead: Vec<bool> = Vec::new();
    b = 0;
    while b < f.blocks.len() {
        dce_instrs(&f.val_types, &mut f.blocks[b].instrs, &live, &mut ds, &mut dead);
        b += 1;
    }
    // Delete dead parameters of non-entry blocks (and the matching edge arguments).
    let mut keep_mask: Vec<bool> = Vec::new();
    b = 1;
    while b < f.blocks.len() {
        let mut any_dead = false;
        let mut k = 0;
        while k < f.blocks[b].params.len() {
            if !live.contains(f.blocks[b].params[k].0 as usize) {
                any_dead = true;
            }
            k += 1;
        }
        if any_dead {
            #[allow(clippy::mem_replace_with_default)]
            let ps = core::mem::replace(&mut f.blocks[b].params, Vec::new());
            keep_mask.resize(0, false);
            let mut np = Vec::new();
            k = 0;
            while k < ps.len() {
                let l = live.contains(ps[k].0 as usize);
                keep_mask.push(l);
                if l {
                    np.push(ps[k]);
                }
                k += 1;
            }
            f.blocks[b].params = np;
            let es = &edges[b];
            let mut e = 0;
            while e < es.len() {
                filter_edge_args(&mut f.blocks[es[e].0 as usize].term, es[e].1, &keep_mask);
                e += 1;
            }
        }
        b += 1;
    }
}

fn dce_keeps(val_types: &[ValType], ins: &SsaInstr, live: &BitSet, ds: &mut Vec<ValId>) -> bool {
    if !removable_with_types(val_types, ins) {
        return true;
    }
    ds.resize(0, ValId(0));
    ir::instr_defs(ins, ds);
    let mut keep = false;
    let mut k = 0;
    while k < ds.len() {
        if live.contains(ds[k].0 as usize) {
            keep = true;
        }
        k += 1;
    }
    keep
}

/// Compact one block's instruction list using the completed DCE live set.
/// Keep the original allocation when every instruction survives.
fn dce_instrs(
    val_types: &[ValType],
    instrs: &mut Vec<SsaInstr>,
    live: &BitSet,
    ds: &mut Vec<ValId>,
    dead: &mut Vec<bool>,
) {
    let n_ins = instrs.len();
    dead.resize(0, false);
    let mut n_dead = 0usize;
    let mut i = 0;
    while i < n_ins {
        let keep = dce_keeps(val_types, &instrs[i], live, ds);
        dead.push(!keep);
        if !keep {
            n_dead += 1;
        }
        i += 1;
    }
    if n_dead > 0 {
        #[allow(clippy::mem_replace_with_default)]
        let mut old = core::mem::replace(instrs, Vec::new());
        let mut kept = Vec::with_capacity(n_ins - n_dead);
        i = 0;
        while i < n_ins {
            if !dead[i] {
                kept.push(core::mem::replace(&mut old[i], SsaInstr::RecvRemove));
            }
            i += 1;
        }
        *instrs = kept;
    }
}

fn filter(v: &[ValId], keep: &[bool]) -> Vec<ValId> {
    let mut out = Vec::new();
    let mut k = 0;
    while k < v.len() {
        if k < keep.len() && keep[k] {
            out.push(v[k]);
        }
        k += 1;
    }
    out
}

fn filter_edge_args(t: &mut SsaTerm, arm: u32, keep: &[bool]) {
    if let Some(args) = ir::arm_args_mut(t, arm) {
        let n = filter(args, keep);
        *args = n;
    }
}

/// A placeholder block (moved-out slot).
fn empty_block() -> SsaBlock {
    SsaBlock {
        id: BlockId(0),
        params: Vec::new(),
        instrs: Vec::new(),
        term: SsaTerm::Unreachable,
    }
}

/// Drop blocks unreachable from the entry and renumber the rest (value ids unchanged).
pub fn remove_unreachable(f: &mut SsaFunction) {
    // Reachability only (Track 10B: the full `cfg::build` dominator tree was unused here).
    let live = cfg::reachable_set(f);
    let n = f.blocks.len();
    let mut map: Vec<u32> = Vec::new();
    map.resize(n, 0);
    let mut next: u32 = 0;
    let mut b = 0;
    while b < n {
        if live.contains(b) {
            map[b] = next;
            next += 1;
        }
        b += 1;
    }
    if next as usize == n {
        return;
    }
    // Aeneas models `replace` and `Vec::new`.
    #[allow(clippy::mem_replace_with_default)]
    let mut old = core::mem::replace(&mut f.blocks, Vec::new());
    let mut nb = Vec::with_capacity(next as usize);
    b = 0;
    while b < n {
        if live.contains(b) {
            let mut blk = core::mem::replace(&mut old[b], empty_block());
            blk.id = BlockId(map[b]);
            let mut i = 0;
            while i < blk.instrs.len() {
                ir::instr_remap_blocks(&mut blk.instrs[i], &map);
                i += 1;
            }
            ir::term_remap_blocks(&mut blk.term, &map);
            nb.push(blk);
        }
        b += 1;
    }
    f.blocks = nb;
}

/// Insert a new entry block (index 0) with fresh params of the given types and
/// `instrs`, ending with `Jump` to the old entry (moved to the end) with `jump_args`.
/// Every old reference to block 0 is redirected to the moved block.
/// Returns the index of the moved old entry block.
pub fn prepend_entry(
    f: &mut SsaFunction,
    params: Vec<ValId>,
    instrs: Vec<SsaInstr>,
    jump_args: Vec<ValId>,
) -> u32 {
    let n = f.blocks.len();
    let moved = n as u32;
    let mut map: Vec<u32> = Vec::with_capacity(n);
    let mut b = 0;
    while b < n {
        map.push(if b == 0 { moved } else { b as u32 });
        b += 1;
    }
    b = 0;
    while b < n {
        let blk = &mut f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            ir::instr_remap_blocks(&mut blk.instrs[i], &map);
            i += 1;
        }
        ir::term_remap_blocks(&mut blk.term, &map);
        b += 1;
    }
    let new_entry = SsaBlock {
        id: BlockId(0),
        params,
        instrs,
        term: SsaTerm::Jump {
            target: BlockId(moved),
            args: jump_args,
        },
    };
    let mut old_entry = core::mem::replace(&mut f.blocks[0], new_entry);
    old_entry.id = BlockId(moved);
    f.blocks.push(old_entry);
    moved
}

/// Append a block whose terminator is `Unreachable` (target for side exits proven dead).
pub fn add_unreachable_block(f: &mut SsaFunction) -> BlockId {
    let id = BlockId(f.blocks.len() as u32);
    f.blocks.push(SsaBlock {
        id,
        params: Vec::new(),
        instrs: Vec::new(),
        term: SsaTerm::Unreachable,
    });
    id
}

/// Merge `B` into `A` when `A` ends in `Jump B` and that jump is `B`'s only incoming
/// edge (no other jumps, branches or side exits; `B` is not the entry). Block params
/// of `B` are substituted by the jump arguments. Returns #merged.
#[allow(clippy::mem_replace_with_default)]
pub fn merge_blocks(f: &mut SsaFunction) -> u32 {
    let n = f.blocks.len();
    // Incoming-edge counts, computed once: merging `b` into its only predecessor `a` moves
    // `b`'s side exits and terminator to `a` (every other block keeps its count) and leaves
    // `b` unreachable, so the counts stay exact (was a whole-function scan per `Jump`).
    let preds = pred_counts(f);
    let mut merged: u32 = 0;
    let mut subst = identity_subst(f.val_types.len());
    let mut a = 0;
    while a < n {
        let mut again = true;
        let mut guard = 0;
        while again && guard < n {
            again = false;
            guard += 1;
            let t = f.blocks[a].term.clone();
            if let SsaTerm::Jump { target, args } = t {
                let b = target.0 as usize;
                if b != 0 && b != a && preds[b] == 1 {
                    let ps = f.blocks[b].params.clone();
                    let mut k = 0;
                    while k < ps.len() {
                        subst[ps[k].0 as usize] = args[k];
                        k += 1;
                    }
                    let moved = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
                    let mut i = 0;
                    while i < moved.len() {
                        f.blocks[a].instrs.push(moved[i].clone());
                        i += 1;
                    }
                    let bt = core::mem::replace(&mut f.blocks[b].term, SsaTerm::Unreachable);
                    f.blocks[b].params = Vec::new();
                    f.blocks[a].term = bt;
                    merged += 1;
                    again = true;
                }
            }
        }
        a += 1;
    }
    if merged > 0 {
        apply_subst(f, &mut subst);
    }
    merged
}

/// Incoming edges (side exits + terminator arms) of every block, in one pass.
pub(crate) fn pred_counts(f: &SsaFunction) -> Vec<u32> {
    let nb = f.blocks.len();
    let mut c: Vec<u32> = Vec::new();
    c.resize(nb, 0);
    let mut arms: Vec<(u32, BlockId)> = Vec::new();
    let mut x = 0;
    while x < nb {
        let blk = &f.blocks[x];
        let mut i = 0;
        while i < blk.instrs.len() {
            if let Some(t) = ir::instr_side_exit(&blk.instrs[i]) {
                if (t.0 as usize) < nb {
                    c[t.0 as usize] += 1;
                }
            }
            i += 1;
        }
        arms.resize(0, (0, BlockId(0)));
        ir::term_arms(&blk.term, &mut arms);
        let mut k = 0;
        while k < arms.len() {
            if (arms[k].1 .0 as usize) < nb {
                c[arms[k].1 .0 as usize] += 1;
            }
            k += 1;
        }
        x += 1;
    }
    c
}

/// True when `d` defines a `BsStartMatch` context. Binary-match loop headers carry their
/// mutable match context as a self-referencing block parameter (`bs_loop` and `spec_loops`
/// require it to remain in `H.params` rather than becoming an outer capture).
fn is_bs_start_match(f: &SsaFunction, d: DefSite) -> bool {
    match d {
        DefSite::Instr { block, idx } => {
            let bi = block as usize;
            let ii = idx as usize;
            bi < f.blocks.len()
                && ii < f.blocks[bi].instrs.len()
                && matches!(
                    &f.blocks[bi].instrs[ii],
                    SsaInstr::Prim {
                        op: PrimOp::BsStartMatch,
                        ..
                    }
                )
        }
        _ => false,
    }
}

/// Multi-predecessor trivial-phi elimination: a reachable non-entry block parameter `pv`
/// whose every incoming edge passes either `pv` itself or the same value `x` (of the same
/// type, with `fact(x) <= fact(pv)` so no narrowed fact is lost, and whose defining block
/// strictly dominates `b`) always equals `x`. Replaces `pv` with `x` and runs DCE to drop
/// the dead parameter and its incoming edge arguments.
pub fn eliminate_trivial_phis(f: &mut SsaFunction, fx: &super::facts::Facts, fi: usize) -> u32 {
    let mut total: u32 = 0;
    let mut iter = 0;
    let mut progress = true;
    while progress && iter < 8 {
        progress = false;
        iter += 1;
        let g = cfg::build(f);
        let defs = cfg::def_sites(f);
        let edges = in_edges(f);
        let preds = pred_counts(f);
        let mut subst = identity_subst(f.val_types.len());
        let mut changed: u32 = 0;
        let mut b = 1;
        while b < f.blocks.len() {
            if g.reachable(b)
                && !f.blocks[b].params.is_empty()
                && edges[b].len() >= 2
                && preds[b] as usize == edges[b].len()
            {
                let es = &edges[b];
                let mut k = 0;
                while k < f.blocks[b].params.len() {
                    let pv = f.blocks[b].params[k];
                    let mut uniq: Option<ValId> = None;
                    let mut ok = true;
                    let mut e = 0;
                    while ok && e < es.len() {
                        match edge_arg(f, es[e].0, es[e].1, k) {
                            Some(a) => {
                                if a != pv {
                                    match uniq {
                                        None => uniq = Some(a),
                                        Some(u) => {
                                            if u != a {
                                                ok = false;
                                            }
                                        }
                                    }
                                }
                            }
                            None => ok = false,
                        }
                        e += 1;
                    }
                    if ok {
                        if let Some(x) = uniq {
                            let xi = x.0 as usize;
                            let pi = pv.0 as usize;
                            if xi < f.val_types.len()
                                && pi < f.val_types.len()
                                && f.val_types[xi] == f.val_types[pi]
                                && super::facts::leq(fx.val(fi, x), fx.val(fi, pv))
                            {
                                let def_b = match defs[xi] {
                                    DefSite::Param { block, .. }
                                    | DefSite::Instr { block, .. } => block as usize,
                                    _ => usize::MAX,
                                };
                                if def_b != usize::MAX
                                    && def_b != b
                                    && g.dominates(def_b, b)
                                    && !is_bs_start_match(f, defs[xi])
                                {
                                    subst[pi] = x;
                                    changed += 1;
                                }
                            }
                        }
                    }
                    k += 1;
                }
            }
            b += 1;
        }
        if changed > 0 {
            apply_subst(f, &mut subst);
            dce(f);
            total += changed;
            progress = true;
        }
    }
    total
}

/// Trivial-phi elimination: a non-entry block with exactly one incoming edge (a `Branch` /
/// `Switch` arm or a `Jump` that `merge_blocks` could not merge) receives the same values as
/// its edge arguments, which dominate it; its params are replaced by those arguments and the
/// edge carries none. Keeps a single SSA name per loop variable (e.g. a loop body entered
/// only from its header), so register allocation needs no copies. Returns #blocks rewritten.
///
/// Run only once fact-driven rewriting is over: a param may carry a fact narrowed by its
/// branch (e.g. `N >= 2` on the recursive arm of `fib`) that the argument does not have.
pub fn forward_single_pred_params(f: &mut SsaFunction, st: &mut super::OptStats) -> u32 {
    let edges = in_edges(f);
    // Rewriting params and edge args never changes the CFG: counts computed once.
    let preds = pred_counts(f);
    let mut subst = identity_subst(f.val_types.len());
    let mut n: u32 = 0;
    let mut b = 1;
    while b < f.blocks.len() {
        if !f.blocks[b].params.is_empty() && edges[b].len() == 1 && preds[b] == 1 {
            let (pred, arm) = edges[b][0];
            if pred as usize != b {
                #[allow(clippy::mem_replace_with_default)]
                let ps = core::mem::replace(&mut f.blocks[b].params, Vec::new());
                if let Some(args) = ir::arm_args_mut(&mut f.blocks[pred as usize].term, arm) {
                    let mut k = 0;
                    while k < ps.len() && k < args.len() {
                        subst[ps[k].0 as usize] = args[k];
                        k += 1;
                    }
                    *args = Vec::new();
                }
                n += 1;
            }
        }
        b += 1;
    }
    if n > 0 {
        apply_subst(f, &mut subst);
    }
    // Same final stage: unroll counted speculative loops (needs the forwarded shape), then
    // rematerialize constants at their uses (see `remat_consts`).
    let u = super::spec::unroll_counted(f);
    n + u + remat_validated(f, st)
}

fn is_remat_const(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::ConstSmall { .. } | SsaInstr::ConstAtom { .. } | SsaInstr::ConstNil { .. } => true,
        _ => false,
    }
}

/// Final-stage constant rematerialization: a constant read in another block (not deeper in
/// a loop than its definition) or after a call in its own block gets a fresh copy right
/// before that read. Otherwise its long live range crosses calls and the allocator spills it
/// (e.g. `fib`'s `0` / `1` were stored to the frame on every call, the base case included);
/// the backend folds most copies into immediates and a dead original is removed by DCE.
/// Returns #copies made.
pub fn remat_consts(f: &mut SsaFunction) -> u32 {
    let g = cfg::build(f);
    let loops = cfg::natural_loops(f, &g);
    let cd = const_defs(f);
    // Match-context webs once per function (only consulted for `is_call_like`; constant copies
    // never touch a context operand, so the webs stay valid while blocks are rewritten).
    let webs = crate::lower_rt::bs_webs(f);
    let mut made: u32 = 0;
    let mut b = 0;
    while b < f.blocks.len() {
        if g.reachable(b) {
            made += remat_block(f, &cd, &webs, &loops.depth, b);
        }
        b += 1;
    }
    made
}

/// Per value: its rematerializable constant definition and the defining block (taken before
/// any block is rewritten, so instruction indices never go stale).
struct ConstDefs {
    block: Vec<usize>,
    instr: Vec<Option<SsaInstr>>,
}

fn const_defs(f: &SsaFunction) -> ConstDefs {
    let n = f.val_types.len();
    let mut block: Vec<usize> = Vec::new();
    block.resize(n, usize::MAX);
    let mut instr: Vec<Option<SsaInstr>> = Vec::new();
    instr.resize(n, None);
    let defs = cfg::def_sites(f);
    let mut v = 0;
    while v < n && v < defs.len() {
        if let DefSite::Instr { block: db, idx } = defs[v] {
            let ins = &f.blocks[db as usize].instrs[idx as usize];
            if is_remat_const(ins) {
                block[v] = db as usize;
                instr[v] = Some(ins.clone());
            }
        }
        v += 1;
    }
    ConstDefs { block, instr }
}

/// Should the read of `v` in block `b` (`calls_before`: a call-like instruction precedes it
/// in `b`) use a fresh copy?
fn wants_copy(cd: &ConstDefs, depth: &[u32], b: usize, calls_before: bool, v: ValId) -> bool {
    let i = v.0 as usize;
    if i >= cd.block.len() || cd.block[i] == usize::MAX {
        return false;
    }
    let db = cd.block[i];
    if depth[b] > depth[db] {
        false
    } else if db != b {
        true
    } else {
        calls_before
    }
}

fn remat_block(
    f: &mut SsaFunction,
    cd: &ConstDefs,
    webs: &crate::lower_rt::BsWebs,
    depth: &[u32],
    b: usize,
) -> u32 {
    let old = f.blocks[b].instrs.clone();
    let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 4);
    let mut made: u32 = 0;
    let mut calls_before = false;
    let mut k = 0;
    while k < old.len() {
        let mut ins = old[k].clone();
        let mut uses: Vec<ValId> = Vec::new();
        ir::instr_uses(&ins, &mut uses);
        // The backend folds a small constant right operand of compares / add / sub into an
        // immediate: such a read needs no copy (the original is then never materialized).
        let folded = folded_rhs(f, cd, &ins);
        let mut subst: Vec<ValId> = Vec::new();
        if folded.0 != u32::MAX {
            uses = filter_out(&uses, folded);
        }
        made += copy_consts(f, cd, depth, b, calls_before, &uses, &mut out, &mut subst);
        if !subst.is_empty() {
            ir::instr_subst_uses(&mut ins, &subst);
        }
        if ir::is_call_like_w(f, webs, &ins) {
            calls_before = true;
        }
        out.push(ins);
        k += 1;
    }
    // Terminator reads: copies go before a trailing compare feeding the `Branch` (keeps the
    // compare/branch fusion), else at the end.
    let mut tuses: Vec<ValId> = Vec::new();
    ir::term_uses(&f.blocks[b].term, &mut tuses);
    let mut tail: Vec<SsaInstr> = Vec::new();
    let mut subst: Vec<ValId> = Vec::new();
    made += copy_consts(f, cd, depth, b, calls_before, &tuses, &mut tail, &mut subst);
    if !tail.is_empty() {
        let at = remat_tail_position(&f.blocks[b].term, &out);
        let mut merged: Vec<SsaInstr> = Vec::with_capacity(out.len() + tail.len());
        let mut q = 0;
        while q < out.len() {
            if q == at {
                append_instrs(&mut merged, &tail);
            }
            merged.push(out[q].clone());
            q += 1;
        }
        if at == out.len() {
            append_instrs(&mut merged, &tail);
        }
        out = merged;
        ir::term_subst_uses(&mut f.blocks[b].term, &subst);
    }
    f.blocks[b].instrs = out;
    made
}

fn remat_tail_position(term: &SsaTerm, instrs: &[SsaInstr]) -> usize {
    if let SsaTerm::Branch { cond, .. } = term {
        if !instrs.is_empty() {
            let mut defs = Vec::new();
            ir::instr_defs(&instrs[instrs.len() - 1], &mut defs);
            if defs.len() == 1 && defs[0] == *cond {
                return instrs.len() - 1;
            }
        }
    }
    instrs.len()
}

/// Small-constant right operand of `CmpEq` / `CmpLt` / `Add` / `Sub` (`ValId(u32::MAX)` = none).
fn folded_rhs(f: &SsaFunction, cd: &ConstDefs, ins: &SsaInstr) -> ValId {
    let rhs = match ins {
        SsaInstr::CmpEq { rhs, .. } | SsaInstr::CmpLt { rhs, .. } | SsaInstr::Add { rhs, .. } | SsaInstr::Sub { rhs, .. } => *rhs,
        _ => return ValId(u32::MAX),
    };
    let i = rhs.0 as usize;
    if i >= cd.instr.len() || f.val_types[i] == ValType::Term {
        return ValId(u32::MAX);
    }
    match &cd.instr[i] {
        Some(SsaInstr::ConstSmall { val, .. }) => {
            if *val > -(1i64 << 27) && *val < (1i64 << 27) {
                rhs
            } else {
                ValId(u32::MAX)
            }
        }
        _ => ValId(u32::MAX),
    }
}

fn filter_out(xs: &[ValId], v: ValId) -> Vec<ValId> {
    let mut out: Vec<ValId> = Vec::with_capacity(xs.len());
    let mut k = 0;
    while k < xs.len() {
        if xs[k] != v {
            out.push(xs[k]);
        }
        k += 1;
    }
    out
}

fn append_instrs(dst: &mut Vec<SsaInstr>, src: &[SsaInstr]) {
    let mut k = 0;
    while k < src.len() {
        dst.push(src[k].clone());
        k += 1;
    }
}

/// For every read in `uses` that wants a copy (see `wants_copy`), emit one fresh copy of the
/// constant into `out` and record `subst[v] = copy`. Returns #copies.
#[allow(clippy::too_many_arguments)]
fn copy_consts(
    f: &mut SsaFunction,
    cd: &ConstDefs,
    depth: &[u32],
    b: usize,
    calls_before: bool,
    uses: &[ValId],
    out: &mut Vec<SsaInstr>,
    subst: &mut Vec<ValId>,
) -> u32 {
    let mut made: u32 = 0;
    let mut u = 0;
    while u < uses.len() {
        let v = uses[u];
        let already = (v.0 as usize) < subst.len() && subst[v.0 as usize] != v;
        if !already && wants_copy(cd, depth, b, calls_before, v) {
            if let Some(def) = &cd.instr[v.0 as usize] {
                let nv = ValId(f.val_types.len() as u32);
                let ty = f.val_types[v.0 as usize];
                f.val_types.push(ty);
                let mut c = def.clone();
                match &mut c {
                    SsaInstr::ConstSmall { dst, .. } | SsaInstr::ConstAtom { dst, .. } | SsaInstr::ConstNil { dst } => *dst = nv,
                    _ => {}
                }
                out.push(c);
                if subst.len() <= v.0 as usize {
                    let mut z = subst.len();
                    subst.resize(v.0 as usize + 1, ValId(0));
                    while z < subst.len() {
                        subst[z] = ValId(z as u32);
                        z += 1;
                    }
                }
                subst[v.0 as usize] = nv;
                made += 1;
            }
        }
        u += 1;
    }
    made
}

/// Standard cleanup: unreachable blocks + block merging + DCE (twice, DCE can expose
/// dead params). Semantics-preserving structural phases only; the arithmetic scheduler is a
/// separate step (`cleanup_then_schedule`) so that it can be translation-validated on its own.
pub fn cleanup(f: &mut SsaFunction) {
    remove_unreachable(f);
    merge_blocks(f);
    remove_unreachable(f);
    dce(f);
    dce(f);
}

/// `cleanup` followed by the (validated) adjacent-arithmetic scheduler: what every optimizer
/// stage boundary runs.
pub fn cleanup_then_schedule(f: &mut SsaFunction, st: &mut super::OptStats) {
    cleanup(f);
    schedule_validated(f, st);
}

/// Route B: accept `g` (a changed output of `pass` on `f`) only when `opt_verify` validates it
/// against `f`; otherwise keep `f` and record the rejection. Returns whether `g` was taken.
fn take_validated(f: &mut SsaFunction, g: SsaFunction, pass: u8, st: &mut super::OptStats) -> bool {
    let code = crate::opt_verify::validate_same_cfg(f, &g);
    if code == crate::opt_verify::VALID {
        *f = g;
        st.opt_verify_validated += 1;
        true
    } else {
        super::note_verify_reject(st, f.id.0, pass, code);
        false
    }
}

/// Could the scheduler swap anything in `f`? (Two adjacent pure arithmetic instructions:
/// a superset of its candidates, so `f` is cloned only when a swap is possible.)
fn schedule_candidate(f: &SsaFunction) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() && !found {
        let s = &f.blocks[b].instrs;
        let mut k = 1;
        while k < s.len() && !found {
            if is_pure_arith_side_eq(f, &s[k - 1]).is_some() && is_pure_arith_side_eq(f, &s[k]).is_some() {
                found = true;
            }
            k += 1;
        }
        b += 1;
    }
    found
}

/// The scheduler as a validated step: plan on a clone, keep the input unless the changed
/// output validates (`opt_verify::validate_same_cfg`).
pub fn schedule_validated(f: &mut SsaFunction, st: &mut super::OptStats) -> u32 {
    if !st.opt_verify_on {
        return schedule_coalesce_adjacent_arith(f);
    }
    if !schedule_candidate(f) {
        return 0;
    }
    let mut g = f.clone();
    let n = schedule_coalesce_adjacent_arith(&mut g);
    if n == 0 {
        return 0;
    }
    if take_validated(f, g, crate::opt_verify::PASS_SCHEDULE, st) {
        n
    } else {
        0
    }
}

fn has_remat_const(f: &SsaFunction) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() && !found {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() && !found {
            if is_remat_const(&f.blocks[b].instrs[k]) {
                found = true;
            }
            k += 1;
        }
        b += 1;
    }
    found
}

/// Constant rematerialization as a validated step (see `schedule_validated`).
pub fn remat_validated(f: &mut SsaFunction, st: &mut super::OptStats) -> u32 {
    if !st.opt_verify_on {
        return remat_consts(f);
    }
    if !has_remat_const(f) {
        return 0;
    }
    let mut g = f.clone();
    let n = remat_consts(&mut g);
    if n == 0 {
        return 0;
    }
    if take_validated(f, g, crate::opt_verify::PASS_REMAT, st) {
        n
    } else {
        0
    }
}

/// Pure-arith adjacency: swap `(A, B)` when `B` is a pure arithmetic instruction (`Add`,
/// `Sub`, `Mul`) that reads a value `v` which `A` *also* reads and `A` never writes `v`,
/// and `A` is likewise pure arithmetic. Reason: if the schedule is `A ; B`, `v` is live
/// across `A` (register class, two uses). After the swap, `B` uses `v` first; if `v`'s last
/// read is `B`, `v`'s register is free for `A`'s destination. Iterated-register coalescing
/// then folds `A`'s destination into `v`'s physical register, saving the two-operand `mov +
/// op` prologue on x86-64 (and the back-edge parallel-move when both destinations are
/// loop-carried, as in the inner tail of `sum_loop`). Idempotent and local: only adjacent
/// pure instructions are considered, and both sides must agree on the same side exit so
/// the observable deopt target is unchanged.
fn is_pure_arith_side_eq(
    f: &SsaFunction,
    i: &SsaInstr,
) -> Option<(ValId, Vec<ValId>, Option<BlockId>)> {
    let (dst, uses, ovf) = match i {
        SsaInstr::Add {
            dst, lhs, rhs, overflow,
        }
        | SsaInstr::Sub {
            dst, lhs, rhs, overflow,
        }
        | SsaInstr::Mul {
            dst, lhs, rhs, overflow,
        } => {
            let mut uses = Vec::with_capacity(2);
            uses.push(*lhs);
            uses.resize(2, *rhs);
            (*dst, uses, *overflow)
        }
        _ => return None,
    };
    // Reorder only specialized `I64` arith: `Term` arith carries `badarith` /
    // bignum-slow-path semantics and must not be moved across a sibling in the
    // same block (observable exception order).
    let di = dst.0 as usize;
    if di >= f.val_types.len() || f.val_types[di] != ValType::I64 {
        return None;
    }
    Some((dst, uses, ovf))
}

fn same_arithmetic_exit(first: Option<BlockId>, second: Option<BlockId>) -> bool {
    match (first, second) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

fn uses_val(xs: &[ValId], v: ValId) -> bool {
    let mut i = 0;
    let mut hit = false;
    while i < xs.len() {
        if xs[i] == v {
            hit = true;
        }
        i += 1;
    }
    hit
}

fn is_const_val(f: &SsaFunction, defs: &[cfg::DefSite], v: ValId) -> bool {
    let i = v.0 as usize;
    if i >= defs.len() {
        return false;
    }
    match &defs[i] {
        cfg::DefSite::Instr { block, idx } => {
            let bi = *block as usize;
            let ki = *idx as usize;
            if bi >= f.blocks.len() || ki >= f.blocks[bi].instrs.len() {
                return false;
            }
            matches!(
                &f.blocks[bi].instrs[ki],
                SsaInstr::ConstSmall { .. }
                    | SsaInstr::ConstAtom { .. }
                    | SsaInstr::ConstNil { .. }
                    | SsaInstr::ConstFloatBits { .. }
                    | SsaInstr::ConstLiteral { .. }
            )
        }
        _ => false,
    }
}

fn nonconst_exclusive(f: &SsaFunction, defs: &[cfg::DefSite], a: &[ValId], b: &[ValId]) -> usize {
    // Count values in `b` that are not in `a` and are not simple constants.
    let mut n = 0;
    let mut i = 0;
    while i < b.len() {
        if !uses_val(a, b[i]) && !is_const_val(f, defs, b[i]) {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Swap adjacent pure-arith pairs `(A, B)` when `B` has a non-constant operand `A` does not
/// read (and `A` and `B` otherwise share at least one operand). Rationale: moving `B`
/// earlier lets its exclusive operand's last use fall sooner, freeing that physical
/// register for IRC to coalesce `A`'s destination into. The filter on "non-const" makes
/// the heuristic directional — const operands are rematerialisable and don't drive
/// coalescing — so the pass is idempotent (it won't oscillate between orders).
fn any_shared(a: &[ValId], b: &[ValId]) -> bool {
    let mut i = 0;
    let mut hit = false;
    while i < b.len() {
        if uses_val(a, b[i]) {
            hit = true;
        }
        i += 1;
    }
    hit
}

pub fn schedule_coalesce_adjacent_arith(f: &mut SsaFunction) -> u32 {
    let defs = cfg::def_sites(f);
    let mut swaps: u32 = 0;
    let mut b = 0;
    while b < f.blocks.len() {
        let n = f.blocks[b].instrs.len();
        if n >= 2 {
            let mut k = n - 1;
            while k > 0 {
                let i0 = k - 1;
                let i1 = k;
                let (a0, a1) = {
                    let s = &f.blocks[b].instrs;
                    (
                        is_pure_arith_side_eq(f, &s[i0]),
                        is_pure_arith_side_eq(f, &s[i1]),
                    )
                };
                if let (Some((d0, u0, s0)), Some((d1, u1, s1))) = (a0, a1) {
                    if same_arithmetic_exit(s0, s1) && !uses_val(&u1, d0) && !uses_val(&u0, d1) && d0 != d1 {
                        let b_exclusive_nonconst = nonconst_exclusive(f, &defs, &u0, &u1);
                        let a_exclusive_nonconst = nonconst_exclusive(f, &defs, &u1, &u0);
                        let shared = any_shared(&u0, &u1);
                        // Direction: swap only when `B` has a non-const operand that `A`
                        // doesn't, and `A` does not have a non-const operand that `B`
                        // doesn't (i.e., `B`'s exclusive side strictly outweighs). This
                        // avoids the symmetric fire that otherwise oscillates the pair.
                        if shared
                            && b_exclusive_nonconst >= 1
                            && a_exclusive_nonconst == 0
                        {
                            f.blocks[b].instrs.swap(i0, i1);
                            swaps += 1;
                        }
                    }
                }
                k -= 1;
            }
        }
        b += 1;
    }
    swaps
}
