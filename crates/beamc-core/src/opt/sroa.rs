//! SROA multi-value return: a function that always returns a fresh `k`-tuple gets an
//! `UnboxedWorker` clone returning the `k` elements in registers; the original becomes
//! a boxed wrapper (`HeapCheck` + `MakeTuple` of the worker results). Direct call sites
//! whose result is only read through `TupleGet` call the worker and never allocate.

use super::cfg::{self, DefSite};
use super::facts::{self, Facts};
use super::ir;
use super::rewrite;
use super::util::BitSet;
use crate::ssa::{
    BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId, ValType,
};
use crate::witness::{SroaReturnPlan, ValFact};
use alloc::vec::Vec;

/// Every `Return` returns one value defined by a `MakeTuple` of `arity` elements in `f`;
/// no tail calls (they would return someone else's representation).
pub fn returns_fresh_tuple(f: &SsaFunction, arity: u32) -> bool {
    if f.ret_types.len() != 1
        || f.ret_types[0] != ValType::Term
        || f.conv != CallConv::Boxed
        || super::callgraph::is_nif_stub(f)
    {
        return false;
    }
    let defs = cfg::def_sites(f);
    let mut ok = true;
    let mut saw_return = false;
    let mut b = 0;
    while b < f.blocks.len() {
        let (permitted, value) = return_value(&f.blocks[b].term);
        let (valid, returned) = match value {
            Some(v) => (returns_tuple(f, &defs, v, arity), true),
            None => (permitted, false),
        };
        ok &= valid;
        saw_return |= returned;
        b += 1;
    }
    ok && saw_return
}

fn return_value(term: &SsaTerm) -> (bool, Option<ValId>) {
    match term {
        SsaTerm::Return(values) if values.len() == 1 => (true, Some(values[0])),
        SsaTerm::Raise { .. }
        | SsaTerm::Unreachable
        | SsaTerm::Jump { .. }
        | SsaTerm::Branch { .. }
        | SsaTerm::Switch { .. } => (true, None),
        // A tail call or a malformed return cannot certify the tuple shape.
        _ => (false, None),
    }
}

fn returns_tuple(f: &SsaFunction, defs: &[DefSite], v: ValId, arity: u32) -> bool {
    match tuple_elems(f, defs, v) {
        Some(elems) => elems.len() == arity as usize,
        None => false,
    }
}

fn tuple_elems(f: &SsaFunction, defs: &[DefSite], v: ValId) -> Option<Vec<ValId>> {
    let i = v.0 as usize;
    if i >= defs.len() {
        return None;
    }
    match &defs[i] {
        DefSite::Instr { block, idx } => match &f.blocks[*block as usize].instrs[*idx as usize] {
            SsaInstr::MakeTuple { elems, .. } => Some(elems.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Is every use of `t` in `f` a `TupleGet` with index `< arity`?
pub fn only_tuple_gets(f: &SsaFunction, t: ValId, arity: u32) -> bool {
    let mut ok = true;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        ok &= block_allows_tuple_gets(&f.blocks[b], t, arity, &mut uses);
        b += 1;
    }
    ok
}

fn block_allows_tuple_gets(
    block: &SsaBlock,
    t: ValId,
    arity: u32,
    uses: &mut Vec<ValId>,
) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < block.instrs.len() {
        ok &= allows_tuple_get(&block.instrs[i], t, arity, uses);
        i += 1;
    }
    uses.resize(0, ValId(0));
    ir::term_uses(&block.term, uses);
    ok & !contains(uses, t)
}

fn allows_tuple_get(instr: &SsaInstr, t: ValId, arity: u32, uses: &mut Vec<ValId>) -> bool {
    match instr {
        SsaInstr::TupleGet { tuple, idx, .. } => *tuple != t || *idx < arity,
        _ => {
            uses.resize(0, ValId(0));
            ir::instr_uses(instr, uses);
            !contains(uses, t)
        }
    }
}

fn contains(v: &[ValId], x: ValId) -> bool {
    let mut k = 0;
    let mut found = false;
    while k < v.len() {
        if v[k] == x {
            found = true;
        }
        k += 1;
    }
    found
}

fn record_caller(callers: &mut [Vec<u32>], instr: &SsaInstr, caller: u32) {
    if let SsaInstr::CallDirect { callee, .. } = instr {
        let c = callee.0 as usize;
        if c < callers.len() {
            let bucket = &mut callers[c];
            let len = bucket.len();
            if len == 0 || bucket[len - 1] != caller {
                bucket.push(caller);
            }
        }
    }
}

fn record_block_callers(callers: &mut [Vec<u32>], block: &SsaBlock, caller: u32) {
    let mut i = 0;
    while i < block.instrs.len() {
        record_caller(callers, &block.instrs[i], caller);
        i += 1;
    }
}

/// Apply verified SROA plans. Returns the number of rewritten call sites.
///
/// Also returns, through `wrappers`, the wrapper `FuncId` (i.e. the original wrapper
/// index) each newly appended function originates from, in append order. `opt::opt`
/// reads it instead of scanning the whole program per clone (`origin_of_clone`).
pub fn sroa(
    p: &mut SsaProgram,
    fx: &mut Facts,
    plans: &[SroaReturnPlan],
    done: &mut BitSet,
    wrappers: &mut Vec<u32>,
) -> u32 {
    // One pass: callers_of[callee_fi] = list of (caller_fi); used by `rewrite_calls` so
    // each applied plan only scans its own callers rather than the whole program
    // (previous: O(plans × F)). `apply_one` adds the worker's own id after it appends.
    let nf0 = p.functions.len();
    let mut callers_of: Vec<Vec<u32>> = Vec::new();
    callers_of.resize(nf0, Vec::new());
    let mut gi0 = 0;
    while gi0 < nf0 {
        let g = &p.functions[gi0];
        let mut b = 0;
        while b < g.blocks.len() {
            record_block_callers(&mut callers_of, &g.blocks[b], gi0 as u32);
            b += 1;
        }
        gi0 += 1;
    }
    let mut rewritten: u32 = 0;
    let mut k = 0;
    while k < plans.len() {
        let fi = plans[k].func.0 as usize;
        let arity = plans[k].arity;
        if fi < p.functions.len()
            && !done.contains(fi)
            && arity > 0
            && returns_fresh_tuple(&p.functions[fi], arity)
        {
            done.insert(fi);
            rewritten += apply_one(p, fx, fi, arity, &callers_of);
            // The worker is the one function appended by `apply_one`, and it originates
            // from the wrapper `fi` (the wrapper keeps the original FuncId).
            wrappers.push(fi as u32);
        }
        k += 1;
    }
    rewritten
}

#[allow(clippy::vec_init_then_push)]
fn apply_one(
    p: &mut SsaProgram,
    fx: &mut Facts,
    fi: usize,
    arity: u32,
    callers_of: &[Vec<u32>],
) -> u32 {
    let wid = p.functions.len();
    // Worker: clone with multi-value returns.
    let mut w = p.functions[fi].clone();
    w.id = FuncId(wid as u32);
    w.conv = CallConv::UnboxedWorker;
    let mut rts = Vec::with_capacity(arity as usize);
    let mut q = 0;
    while q < arity {
        rts.push(ValType::Term);
        q += 1;
    }
    w.ret_types = rts;
    let defs = cfg::def_sites(&p.functions[fi]);
    let mut ret_facts: Vec<Option<ValFact>> = Vec::new();
    ret_facts.resize(arity as usize, None);
    let mut b = 0;
    while b < w.blocks.len() {
        let t = w.blocks[b].term.clone();
        if let SsaTerm::Return(vs) = t {
            if let Some(es) = tuple_elems(&p.functions[fi], &defs, vs[0]) {
                let mut e = 0;
                while e < es.len() {
                    let ef = fx.val(fi, es[e]);
                    ret_facts[e] = Some(match ret_facts[e] {
                        None => ef,
                        Some(x) => facts::join(x, ef),
                    });
                    e += 1;
                }
                w.blocks[b].term = SsaTerm::Return(es);
            }
        }
        b += 1;
    }
    let mut wrets = Vec::with_capacity(arity as usize);
    q = 0;
    while q < arity {
        wrets.push(match ret_facts[q as usize] {
            Some(x) => x,
            None => ValFact::Any,
        });
        q += 1;
    }
    let wvals = fx.vals[fi].clone();
    p.functions.push(w);
    fx.vals.push(wvals);
    fx.rets.push(wrets.clone());
    fx.exec.push(all_blocks(&p.functions[wid]));
    // Wrapper: entry(params) -> call worker; HeapCheck; MakeTuple; Return.
    let old = &p.functions[fi];
    let params = old.blocks[0].params.clone();
    let ptypes = old.param_types.clone();
    let mut vt: Vec<ValType> = Vec::new();
    let mut vf: Vec<ValFact> = Vec::new();
    let mut np: Vec<ValId> = Vec::with_capacity(params.len());
    q = 0;
    while q < params.len() as u32 {
        np.push(ValId(vt.len() as u32));
        vt.push(ptypes[q as usize]);
        vf.push(fx.val(fi, params[q as usize]));
        q += 1;
    }
    let mut es: Vec<ValId> = Vec::with_capacity(arity as usize);
    q = 0;
    while q < arity {
        es.push(ValId(vt.len() as u32));
        vt.push(ValType::Term);
        vf.push(wrets[q as usize]);
        q += 1;
    }
    let t = ValId(vt.len() as u32);
    vt.push(ValType::Term);
    vf.push(ValFact::Tuple { arity });
    let entry_params = np.clone();
    let mut instrs = Vec::with_capacity(3);
    instrs.push(SsaInstr::CallDirect {
        dsts: es.clone(),
        callee: FuncId(wid as u32),
        args: np,
        exc: None,
    });
    instrs.push(SsaInstr::HeapCheck { words: arity + 1 });
    instrs.push(SsaInstr::MakeTuple {
        dst: t,
        elems: es,
        stack_alloc: false,
    });
    let mut ret = Vec::with_capacity(1);
    ret.resize(1, t);
    let entry = SsaBlock {
        id: BlockId(0),
        params: entry_params,
        instrs,
        term: SsaTerm::Return(ret),
    };
    let f = &mut p.functions[fi];
    let mut blocks = Vec::with_capacity(1);
    blocks.push(entry);
    f.blocks = blocks;
    f.val_types = vt;
    fx.vals[fi] = vf;
    fx.exec[fi] = all_blocks(&p.functions[fi]);
    // Rewrite eligible direct call sites in every caller of the wrapper (plus the
    // newly appended worker, which inherits the wrapper's self-calls). Previously this
    // iterated 0..p.functions.len() for every applied plan, giving O(plans × F); now
    // only the pre-built caller list of `fi` is visited.
    let mut n: u32 = 0;
    let callers: &[u32] = if fi < callers_of.len() {
        &callers_of[fi]
    } else {
        &[]
    };
    let mut cj = 0;
    while cj < callers.len() {
        let gi = callers[cj] as usize;
        if gi != fi {
            n += rewrite_calls(p, fx, gi, fi, wid, arity);
        }
        cj += 1;
    }
    // The worker (just appended) was cloned from the wrapper and inherits any self call.
    if wid != fi {
        n += rewrite_calls(p, fx, wid, fi, wid, arity);
    }
    n
}

fn all_blocks(f: &SsaFunction) -> BitSet {
    let mut e = BitSet::new(f.blocks.len());
    let mut b = 0;
    while b < f.blocks.len() {
        e.insert(b);
        b += 1;
    }
    e
}

/// Position of the `CallDirect` of `fi` whose single result is `t`.
fn find_site(g: &crate::ssa::SsaFunction, fi: usize, t: ValId) -> Option<(usize, usize)> {
    let mut found: Option<(usize, usize)> = None;
    let mut b = 0;
    while b < g.blocks.len() {
        let mut i = 0;
        while i < g.blocks[b].instrs.len() {
            if found.is_none() && is_result(&g.blocks[b].instrs[i], fi, t) {
                found = Some((b, i));
            }
            i += 1;
        }
        b += 1;
    }
    found
}

fn direct_result(instr: &SsaInstr, fi: usize) -> Option<ValId> {
    match instr {
        SsaInstr::CallDirect { dsts, callee, .. }
            if callee.0 as usize == fi && dsts.len() == 1 =>
        {
            Some(dsts[0])
        }
        _ => None,
    }
}

fn is_result(instr: &SsaInstr, fi: usize, t: ValId) -> bool {
    match direct_result(instr, fi) {
        Some(dst) => dst == t,
        None => false,
    }
}

fn record_site(
    sites: &mut Vec<(usize, usize, ValId)>,
    g: &SsaFunction,
    b: usize,
    i: usize,
    fi: usize,
    arity: u32,
) {
    let t = match direct_result(&g.blocks[b].instrs[i], fi) {
        Some(t) => t,
        None => return,
    };
    if only_tuple_gets(g, t, arity) {
        sites.push((b, i, t));
    }
}

#[allow(clippy::mem_replace_with_default)]
fn rewrite_calls(
    p: &mut SsaProgram,
    fx: &mut Facts,
    gi: usize,
    fi: usize,
    wid: usize,
    arity: u32,
) -> u32 {
    let mut n: u32 = 0;
    let mut sites: Vec<(usize, usize, ValId)> = Vec::new();
    {
        let g = &p.functions[gi];
        let mut b = 0;
        while b < g.blocks.len() {
            let mut i = 0;
            while i < g.blocks[b].instrs.len() {
                record_site(&mut sites, g, b, i, fi, arity);
                i += 1;
            }
            b += 1;
        }
    }
    let mut s = 0;
    while s < sites.len() {
        let t = sites[s].2;
        // Re-locate the call: forwarding the `TupleGet`s of an earlier site deletes
        // instructions and shifts the recorded indices of later sites in the same block.
        if let Some((b, i)) = find_site(&p.functions[gi], fi, t) {
            let mut es: Vec<ValId> = Vec::with_capacity(arity as usize);
            let mut q = 0;
            while q < arity {
                let fact = fx.rets[wid][q as usize];
                es.push(rewrite::new_val(
                    &mut p.functions[gi],
                    fx,
                    gi,
                    ValType::Term,
                    fact,
                ));
                q += 1;
            }
            let g = &mut p.functions[gi];
            if let SsaInstr::CallDirect { dsts, callee, .. } = &mut g.blocks[b].instrs[i] {
                *dsts = es.clone();
                *callee = FuncId(wid as u32);
            }
            // Forward every TupleGet on the old tuple to the matching element.
            let mut subst = rewrite::identity_subst(g.val_types.len());
            let mut bb = 0;
            while bb < g.blocks.len() {
                let old = core::mem::replace(&mut g.blocks[bb].instrs, Vec::new());
                let mut out = Vec::with_capacity(old.len());
                let mut ii = 0;
                while ii < old.len() {
                    let mut drop = false;
                    if let SsaInstr::TupleGet { dst, tuple, idx } = &old[ii] {
                        if *tuple == t {
                            subst[dst.0 as usize] = es[*idx as usize];
                            drop = true;
                        }
                    }
                    if !drop {
                        out.push(old[ii].clone());
                    }
                    ii += 1;
                }
                g.blocks[bb].instrs = out;
                bb += 1;
            }
            rewrite::apply_subst(g, &mut subst);
            n += 1;
        }
        s += 1;
    }
    n
}

/// SROA of tuple-valued block parameters: a non-entry block parameter whose every
/// incoming argument is a `MakeTuple` of the same arity `k` and which is only read by
/// `TupleGet idx < k` is replaced by `k` parameters carrying the elements.
#[allow(clippy::mem_replace_with_default)]
pub fn sroa_phis(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let mut n: u32 = 0;
    let mut guard = 0;
    let mut progress = true;
    while progress && guard < 64 {
        progress = false;
        guard += 1;
        let f = &p.functions[fi];
        let defs = cfg::def_sites(f);
        let edges = rewrite::in_edges(f);
        let mut found: Option<(usize, usize, u32)> = None;
        let mut b = 1;
        while b < f.blocks.len() && found.is_none() {
            let es = &edges[b];
            let mut k = 0;
            while k < f.blocks[b].params.len() && found.is_none() && !es.is_empty() {
                let pv = f.blocks[b].params[k];
                let mut arity: Option<usize> = None;
                let mut ok = f.val_types[pv.0 as usize] == ValType::Term;
                let mut e = 0;
                while ok && e < es.len() {
                    match rewrite::edge_arg(f, es[e].0, es[e].1, k) {
                        Some(a) => match tuple_elems(f, &defs, a) {
                            Some(el) => match arity {
                                None => arity = Some(el.len()),
                                Some(x) => {
                                    if x != el.len() {
                                        ok = false;
                                    }
                                }
                            },
                            None => ok = false,
                        },
                        None => ok = false,
                    }
                    e += 1;
                }
                if ok {
                    if let Some(ar) = arity {
                        if ar > 0 && only_tuple_gets(f, pv, ar as u32) {
                            found = Some((b, k, ar as u32));
                        }
                    }
                }
                k += 1;
            }
            b += 1;
        }
        if let Some((b, k, ar)) = found {
            let pv = p.functions[fi].blocks[b].params[k];
            let mut np: Vec<ValId> = Vec::with_capacity(ar as usize);
            let mut q = 0;
            while q < ar {
                np.push(rewrite::new_val(
                    &mut p.functions[fi],
                    fx,
                    fi,
                    ValType::Term,
                    ValFact::Any,
                ));
                q += 1;
            }
            let f = &mut p.functions[fi];
            let defs = cfg::def_sites(f);
            // Splice params.
            let old = f.blocks[b].params.clone();
            let mut ps: Vec<ValId> = Vec::with_capacity(old.len() + ar as usize);
            let mut x = 0;
            while x < old.len() {
                if x == k {
                    let mut y = 0;
                    while y < np.len() {
                        ps.push(np[y]);
                        y += 1;
                    }
                } else {
                    ps.push(old[x]);
                }
                x += 1;
            }
            f.blocks[b].params = ps;
            // Splice edge args.
            let es = edges_into(f, b);
            let mut e = 0;
            while e < es.len() {
                splice_edge(f, &defs, es[e].0 as usize, es[e].1, k);
                e += 1;
            }
            // Forward reads.
            let mut subst = rewrite::identity_subst(f.val_types.len());
            let mut bb = 0;
            while bb < f.blocks.len() {
                let oldi = core::mem::replace(&mut f.blocks[bb].instrs, Vec::new());
                let mut out = Vec::with_capacity(oldi.len());
                let mut i = 0;
                while i < oldi.len() {
                    let mut drop = false;
                    if let SsaInstr::TupleGet { dst, tuple, idx } = &oldi[i] {
                        if *tuple == pv {
                            subst[dst.0 as usize] = np[*idx as usize];
                            drop = true;
                        }
                    }
                    if !drop {
                        out.push(oldi[i].clone());
                    }
                    i += 1;
                }
                f.blocks[bb].instrs = out;
                bb += 1;
            }
            rewrite::apply_subst(f, &mut subst);
            n += 1;
            progress = true;
        }
    }
    n
}

fn edges_into(f: &SsaFunction, b: usize) -> Vec<(u32, u32)> {
    let all = rewrite::in_edges(f);
    all[b].clone()
}

fn splice(args: &[ValId], k: usize, el: &[ValId]) -> Vec<ValId> {
    let mut out = Vec::with_capacity(args.len() + el.len());
    let mut x = 0;
    while x < args.len() {
        if x == k {
            let mut y = 0;
            while y < el.len() {
                out.push(el[y]);
                y += 1;
            }
        } else {
            out.push(args[x]);
        }
        x += 1;
    }
    out
}

fn splice_edge(f: &mut SsaFunction, defs: &[DefSite], pred: usize, arm: u32, k: usize) {
    if let Some(arg) = rewrite::edge_arg(f, pred as u32, arm, k) {
        let el = match tuple_elems(f, defs, arg) {
            Some(e) => e,
            None => Vec::new(),
        };
        splice_arm_args(&mut f.blocks[pred].term, arm, k, &el);
    }
}

fn splice_arm_args(term: &mut SsaTerm, arm: u32, k: usize, elems: &[ValId]) {
    if let Some(args) = ir::arm_args_mut(term, arm) {
        *args = splice(args, k, elems);
    }
}
