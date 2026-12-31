//! Cross-module inlining of oracle-planned `CallDirect` sites. Core re-validates every
//! site: the callee must not be recursive (so no call-graph cycle loses its call-entry
//! reduction), the call must have no exception handler (`exc: None`), and the callee must
//! be small. Callee `Line` metadata is copied verbatim, and so is every `RedsCheck` except the
//! callee's function-entry charge when its entry block is not a loop target: like the OTP
//! compiler's own inlining, an inlined body is not a call and charges no call reduction (every
//! cycle through the inlined body still contains the caller's or the callee's loop checks,
//! re-verified after the pass and again by `lower_rt::verify_cycle_reductions`).

use super::facts::Facts;
use super::ir;
use super::rewrite;
use super::util::BitSet;
use crate::ssa::{BlockId, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use crate::witness::ValFact;
use crate::witness::InlineSitePlan;
use alloc::string::String;
use alloc::vec::Vec;

pub const INLINE_MAX_CALLEE_INSTRS: usize = 96;
pub const INLINE_MAX_CALLER_INSTRS: usize = 4096;

/// A validated site, identified stably by the call's first result value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InlineKey {
    pub caller: FuncId,
    pub dst0: ValId,
    pub callee: FuncId,
}

/// Validate plans against the *input* program (coordinates are input positions).
///
/// Duplicate-check runs in O(1) amortized per plan by bucketing seen `(dst0, callee)`
/// pairs under their caller (previously an O(sites^2) linear rescan of `out`).
pub fn resolve(p: &SsaProgram, plans: &[InlineSitePlan], recursive: &BitSet) -> Vec<InlineKey> {
    let nf = p.functions.len();
    // Cache `ir::instr_count` per function (called for every plan against the same callee).
    let mut sizes: Vec<usize> = Vec::new();
    sizes.resize(nf, 0);
    let mut fi = 0;
    while fi < nf {
        sizes[fi] = ir::instr_count(&p.functions[fi]);
        fi += 1;
    }
    let mut seen_by_caller: Vec<Vec<(ValId, FuncId)>> = Vec::new();
    seen_by_caller.resize(nf, Vec::new());
    let mut out: Vec<InlineKey> = Vec::new();
    let mut k = 0;
    while k < plans.len() {
        let pl = &plans[k];
        let ci = pl.caller.0 as usize;
        let ce = pl.callee.0 as usize;
        if ci < nf
            && ce < nf
            && ci != ce
            && !recursive.contains(ce)
            && !super::callgraph::is_nif_stub(&p.functions[ce])
        {
            let f = &p.functions[ci];
            let bi = pl.block.0 as usize;
            if bi < f.blocks.len() && (pl.instr_idx as usize) < f.blocks[bi].instrs.len() {
                if let SsaInstr::CallDirect {
                    dsts,
                    callee,
                    exc: None,
                    ..
                } = &f.blocks[bi].instrs[pl.instr_idx as usize]
                {
                    if *callee == pl.callee
                        && !dsts.is_empty()
                        && sizes[ce] <= INLINE_MAX_CALLEE_INSTRS
                    {
                        let entry = (dsts[0], pl.callee);
                        let bucket = &seen_by_caller[ci];
                        let mut dup = false;
                        let mut q = 0;
                        while q < bucket.len() {
                            if bucket[q].0 == entry.0 && bucket[q].1 == entry.1 {
                                dup = true;
                            }
                            q += 1;
                        }
                        if !dup {
                            seen_by_caller[ci].push(entry);
                            out.push(InlineKey {
                                caller: pl.caller,
                                dst0: dsts[0],
                                callee: pl.callee,
                            });
                        }
                    }
                }
            }
        }
        k += 1;
    }
    out
}

fn matches_call(instr: &SsaInstr, target: FuncId, first_dst: ValId) -> bool {
    match instr {
        SsaInstr::CallDirect {
            dsts,
            callee,
            exc: None,
            ..
        } => *callee == target && !dsts.is_empty() && dsts[0] == first_dst,
        _ => false,
    }
}

fn last_matching_instr(instrs: &[SsaInstr], callee: FuncId, first_dst: ValId) -> usize {
    let mut found = usize::MAX;
    let mut i = 0;
    while i < instrs.len() {
        let matches = matches_call(&instrs[i], callee, first_dst);
        found = if matches { i } else { found };
        i += 1;
    }
    found
}

fn update_call_site(
    previous: Option<(usize, usize)>,
    block: usize,
    found: usize,
) -> Option<(usize, usize)> {
    if found == usize::MAX {
        previous
    } else {
        Some((block, found))
    }
}

fn find_call(p: &SsaProgram, key: &InlineKey) -> Option<(usize, usize)> {
    let f = &p.functions[key.caller.0 as usize];
    let mut site = None;
    let mut b = 0;
    while b < f.blocks.len() {
        let found = last_matching_instr(&f.blocks[b].instrs, key.callee, key.dst0);
        site = update_call_site(site, b, found);
        b += 1;
    }
    site
}

fn bif_may_load_nif(atoms: &[String], module: u32, function: u32, arity: usize) -> bool {
    match (atoms.get(module as usize), atoms.get(function as usize)) {
        // The resolver follows erlang:apply/2 and /3 in the same module context.
        (Some(m), Some(f)) => {
            m == "erlang"
                && ((f == "load_nif" && arity == 2)
                    || (f == "apply" && (arity == 2 || arity == 3)))
        }
        _ => false,
    }
}

fn instr_loads_nif(instr: &SsaInstr, atoms: &[String]) -> bool {
    match instr {
        SsaInstr::CallBif { mod_atom, fun_atom, args, .. } => {
            bif_may_load_nif(atoms, *mod_atom, *fun_atom, args.len())
        }
        SsaInstr::CallApply { .. } | SsaInstr::CallFun { .. } => true,
        _ => false,
    }
}

fn term_loads_nif(term: &SsaTerm, atoms: &[String]) -> bool {
    match term {
        SsaTerm::TailCallBif { mod_atom, fun_atom, args } => {
            bif_may_load_nif(atoms, *mod_atom, *fun_atom, args.len())
        }
        SsaTerm::TailCallApply { .. } | SsaTerm::TailCallFun { .. } => true,
        _ => false,
    }
}

fn block_loads_nif(block: &SsaBlock, atoms: &[String]) -> bool {
    let mut found = term_loads_nif(&block.term, atoms);
    let mut i = 0;
    while i < block.instrs.len() && !found {
        found = instr_loads_nif(&block.instrs[i], atoms);
        i += 1;
    }
    found
}

/// Whether the function has a call that may invoke `load_nif/2` in its own module context.
pub fn loads_nif(f: &SsaFunction, atoms: &[String]) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() && !found {
        found = block_loads_nif(&f.blocks[b], atoms);
        b += 1;
    }
    found
}

fn single_result(dst: ValId) -> Vec<ValId> {
    let mut dsts = Vec::with_capacity(1);
    dsts.resize(1, dst);
    dsts
}

/// Inline one site. Returns `true` on success.
#[allow(clippy::mem_replace_with_default)]
pub fn inline_site(p: &mut SsaProgram, fx: &mut Facts, key: &InlineKey) -> bool {
    let ci = key.caller.0 as usize;
    let ce = key.callee.0 as usize;
    let (b, i) = match find_call(p, key) {
        Some(x) => x,
        None => return false,
    };
    if ir::instr_count(&p.functions[ci]) + ir::instr_count(&p.functions[ce])
        > INLINE_MAX_CALLER_INSTRS
    {
        return false;
    }
    // The loader and its resolver take the module from the call site. Recheck
    // the current callee, which can already contain other inlined functions.
    if p.functions[ci].mod_atom != p.functions[ce].mod_atom
        && loads_nif(&p.functions[ce], &p.atom_table)
    {
        return false;
    }
    let callee = p.functions[ce].clone();
    let (dsts, args) = match &p.functions[ci].blocks[b].instrs[i] {
        SsaInstr::CallDirect { dsts, args, .. } => (dsts.clone(), args.clone()),
        _ => return false,
    };
    // Fresh value numbers for every callee value (facts copied: the callee's verified
    // facts hold for every execution of its body, including this one).
    let mut vmap: Vec<ValId> = Vec::with_capacity(callee.val_types.len());
    let mut v = 0;
    while v < callee.val_types.len() {
        let fact = fx.val(ce, ValId(v as u32));
        vmap.push(rewrite::new_val(
            &mut p.functions[ci],
            fx,
            ci,
            callee.val_types[v],
            fact,
        ));
        v += 1;
    }
    // When the callee entry block is not a loop target, bind its params to the call
    // arguments directly (enables forwarding of argument tuples etc.).
    let mut entry_has_preds = false;
    let mut q0 = 0;
    while q0 < callee.blocks.len() {
        let mut ts: Vec<BlockId> = Vec::new();
        ir::term_succs(&callee.blocks[q0].term, &mut ts);
        let mut t = 0;
        while t < ts.len() {
            if ts[t].0 == 0 {
                entry_has_preds = true;
            }
            t += 1;
        }
        q0 += 1;
    }
    let mut jump_args = args.clone();
    if !entry_has_preds {
        let ps = &callee.blocks[0].params;
        let mut k = 0;
        while k < ps.len() {
            vmap[ps[k].0 as usize] = args[k];
            k += 1;
        }
        jump_args = Vec::new();
    }
    let f = &mut p.functions[ci];
    // Split the caller block: [..i] | call | [i+1..] -> continuation block.
    let cont = f.blocks.len() as u32;
    let base = cont + 1;
    let mut head = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
    let mut tail: Vec<SsaInstr> = Vec::new();
    let mut k = i + 1;
    while k < head.len() {
        tail.push(head[k].clone());
        k += 1;
    }
    head.resize(i, SsaInstr::RecvRemove);
    let old_term = core::mem::replace(
        &mut f.blocks[b].term,
        SsaTerm::Jump {
            target: BlockId(base),
            args: jump_args,
        },
    );
    f.blocks[b].instrs = head;
    f.blocks.push(SsaBlock {
        id: BlockId(cont),
        params: dsts,
        instrs: tail,
        term: old_term,
    });
    // Copy callee blocks.
    let mut bmap: Vec<u32> = Vec::with_capacity(callee.blocks.len());
    let mut q = 0;
    while q < callee.blocks.len() {
        bmap.push(base + q as u32);
        q += 1;
    }
    q = 0;
    while q < callee.blocks.len() {
        let cb = &callee.blocks[q];
        let mut params = if q == 0 && !entry_has_preds {
            Vec::new()
        } else {
            cb.params.clone()
        };
        let mut pi = 0;
        while pi < params.len() {
            params[pi] = vmap[params[pi].0 as usize];
            pi += 1;
        }
        let mut instrs: Vec<SsaInstr> = Vec::with_capacity(cb.instrs.len() + 1);
        let drop_entry_reds = q == 0 && !entry_has_preds;
        let mut ii = 0;
        while ii < cb.instrs.len() {
            let skip = match cb.instrs[ii] {
                SsaInstr::RedsCheck { .. } => drop_entry_reds,
                _ => false,
            };
            if !skip {
                let mut ins = cb.instrs[ii].clone();
                ir::instr_subst_uses(&mut ins, &vmap);
                ir::instr_subst_defs(&mut ins, &vmap);
                ir::instr_remap_blocks(&mut ins, &bmap);
                instrs.push(ins);
            }
            ii += 1;
        }
        let mut term = cb.term.clone();
        ir::term_subst_uses(&mut term, &vmap);
        ir::term_remap_blocks(&mut term, &bmap);
        let term = match term {
            SsaTerm::Return(vs) => SsaTerm::Jump {
                target: BlockId(cont),
                args: vs,
            },
            other => other,
        };
        f.blocks.push(SsaBlock {
            id: BlockId(base + q as u32),
            params,
            instrs,
            term,
        });
        q += 1;
    }
    // Tail calls inside the inlined body become calls + jump to the continuation.
    q = 0;
    while q < callee.blocks.len() {
        let bi = (base as usize) + q;
        let t = p.functions[ci].blocks[bi].term.clone();
        let call: Option<(SsaInstr, Vec<ValId>)> = match t {
            SsaTerm::TailCallDirect { callee: g, args: targs } => {
                let rts = p.functions[g.0 as usize].ret_types.clone();
                let mut ds: Vec<ValId> = Vec::with_capacity(rts.len());
                let mut r = 0;
                while r < rts.len() {
                    let fact = if r < fx.rets[g.0 as usize].len() { fx.rets[g.0 as usize][r] } else { ValFact::Any };
                    ds.push(rewrite::new_val(&mut p.functions[ci], fx, ci, rts[r], fact));
                    r += 1;
                }
                Some((SsaInstr::CallDirect { dsts: ds.clone(), callee: g, args: targs, exc: None }, ds))
            }
            SsaTerm::TailCallApply { mod_val, fun_val, args: targs } => {
                let d = rewrite::new_val(&mut p.functions[ci], fx, ci, ValType::Term, ValFact::Any);
                Some((SsaInstr::CallApply { dst: d, mod_val, fun_val, args: targs, exc: None }, single_result(d)))
            }
            SsaTerm::TailCallFun { fun_val, args: targs } => {
                let d = rewrite::new_val(&mut p.functions[ci], fx, ci, ValType::Term, ValFact::Any);
                Some((SsaInstr::CallFun { dst: d, fun_val, args: targs, exc: None }, single_result(d)))
            }
            SsaTerm::TailCallBif { mod_atom, fun_atom, args: targs } => {
                let d = rewrite::new_val(&mut p.functions[ci], fx, ci, ValType::Term, ValFact::Any);
                Some((SsaInstr::CallBif { dst: d, mod_atom, fun_atom, args: targs, exc: None }, single_result(d)))
            }
            _ => None,
        };
        if let Some((ins, ds)) = call {
            let f = &mut p.functions[ci];
            f.blocks[bi].instrs.push(ins);
            f.blocks[bi].term = SsaTerm::Jump { target: BlockId(cont), args: ds };
        }
        q += 1;
    }
    true
}
