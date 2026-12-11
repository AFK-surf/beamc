//! After-the-fact hint derivation for the CFG-changing optimizer passes: the six with
//! closed-form proofs (`merge_blocks`, `remove_unreachable`, `licm`, `sink_boxes`, bsm
//! `hoist_starts`, `tco`) and `spec::unroll_counted` / `spec::spec_loops`.
//!
//! The passes themselves are not touched: production keeps calling them, and their proofs
//! stay about the code that runs. Where Route B validates one of them (functions with `ext`
//! rows), the correspondence the validator needs is recovered here from the pair (`f` = pass
//! input, `g` = pass output), relying on what these rewrites keep stable: block ids up to a
//! documented renumbering, and value ids (a moved instruction still defines the same value).
//!
//! Everything here is **untrusted** (see `hints`): a wrong or missing correspondence only makes
//! the validator reject and keep the input. A derivation that does not find the shape it
//! expects returns `Hints::empty()` rather than a partial guess. Every vector is bounded by the
//! size of `f` / `g`, and the work is linear in it up to small factors (the unroll factor, a
//! block's instruction count). `f` is the pass input, which passed `wf`; `g` may be anything:
//! indexing driven by `g` is range-checked, so a malformed output never panics here.

use super::hints::{EdgeHoist, Hints, Inserted, Merge, Moved, Repr, Resume, ResumeFnHint, TcoHint, UnrollHint, NONE};
use crate::opt::{cfg, ir};
use crate::ssa::{BlockId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId};
use alloc::vec::Vec;

/// `remove_unreachable`: `g` keeps the blocks of `f` reachable from the entry, in order.
/// `BlockMap.source[j]` is the `f` index of the `j`-th kept block (`copy` all 0). Empty when
/// nothing was dropped (same-CFG path) or when the block counts do not fit.
pub fn derive_remove_unreachable(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let mut h = Hints::empty();
    let n = f.blocks.len();
    if g.blocks.len() >= n {
        return h;
    }
    let live = cfg::reachable_set(f);
    let mut source: Vec<u32> = Vec::with_capacity(g.blocks.len());
    let mut b = 0;
    let mut fits = true;
    while b < n {
        if live.contains(b) {
            if source.len() < g.blocks.len() {
                source.push(b as u32);
            } else {
                fits = false;
            }
        }
        b += 1;
    }
    if !fits || source.len() != g.blocks.len() {
        return h;
    }
    let mut copy: Vec<u32> = Vec::with_capacity(source.len());
    while copy.len() < source.len() {
        copy.push(0);
    }
    h.blocks.source = source;
    h.blocks.copy = copy;
    h
}

/// The shape `merge_blocks` leaves behind in a block it merged away.
fn emptied(b: &SsaBlock) -> bool {
    b.params.is_empty() && b.instrs.is_empty() && matches!(b.term, SsaTerm::Unreachable)
}

/// Same terminator kind with the same successor list (edge arguments are ignored: merging
/// substitutes the absorbed block's params).
fn same_shape(a: &SsaTerm, b: &SsaTerm) -> bool {
    if core::mem::discriminant(a) != core::mem::discriminant(b) {
        return false;
    }
    let mut sa = Vec::new();
    let mut sb = Vec::new();
    ir::term_succs(a, &mut sa);
    ir::term_succs(b, &mut sb);
    sa == sb
}

/// `merge_blocks`: the block count is unchanged; a block `b` merged into `a` is left emptied
/// in `g` and its instructions follow `a`'s. For every block `a` of `g` that is not itself
/// emptied, follow `f`'s `Jump` chain from `a` while `g`'s terminator of `a` differs from the
/// chain's current one and the target is emptied in `g`; each step is one `Merge`. The chain
/// must account exactly for `g`'s instruction count of `a`.
pub fn derive_merge_blocks(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let mut h = Hints::empty();
    let n = f.blocks.len();
    if g.blocks.len() != n {
        return h;
    }
    let mut used: Vec<bool> = Vec::new();
    used.resize(n, false);
    let mut merges: Vec<Merge> = Vec::new();
    let mut ok = true;
    let mut a = 0;
    while a < n && ok {
        let ga = &g.blocks[a];
        if !emptied(ga) || emptied(&f.blocks[a]) {
            let mut len = f.blocks[a].instrs.len();
            let mut cur = a;
            let mut go = true;
            let mut guard = 0;
            while go && guard < n {
                guard += 1;
                go = false;
                if !same_shape(&ga.term, &f.blocks[cur].term) {
                    if let SsaTerm::Jump { target, .. } = &f.blocks[cur].term {
                        let b = target.0 as usize;
                        if b != 0 && b != a && b < n && !used[b] && emptied(&g.blocks[b]) {
                            used[b] = true;
                            merges.push(Merge { into: a as u32, from: b as u32, at: len as u32 });
                            len += f.blocks[b].instrs.len();
                            cur = b;
                            go = true;
                        }
                    }
                }
            }
            if len != ga.instrs.len() || !same_shape(&ga.term, &f.blocks[cur].term) {
                ok = false;
            }
        }
        a += 1;
    }
    // Every block emptied by the pass must have been absorbed by some chain.
    let mut b = 0;
    while b < n && ok {
        if emptied(&g.blocks[b]) && !emptied(&f.blocks[b]) && !used[b] {
            ok = false;
        }
        b += 1;
    }
    if !ok || merges.is_empty() {
        return h;
    }
    h.merges = merges;
    h
}

/// Where each value of `f` is defined by an instruction: `(block, index)`, `(NONE, NONE)` for
/// params and undefined values. Bounded by `f.val_types.len()`; out-of-range defs are ignored.
fn instr_def_sites(f: &SsaFunction) -> Vec<(u32, u32)> {
    let nv = f.val_types.len();
    let mut site: Vec<(u32, u32)> = Vec::with_capacity(nv);
    while site.len() < nv {
        site.push((NONE, NONE));
    }
    let mut ds: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            ds.clear();
            ir::instr_defs(&f.blocks[b].instrs[i], &mut ds);
            let mut k = 0;
            while k < ds.len() {
                let v = ds[k].0 as usize;
                if v < nv {
                    site[v] = (b as u32, i as u32);
                }
                k += 1;
            }
            i += 1;
        }
        b += 1;
    }
    site
}

/// The block map of a pass that keeps every block of `f` at its index and appends new ones
/// (`licm` preheaders): identity, then `NONE`. Empty when `g` has no new block.
fn identity_then_new(h: &mut Hints, nf: usize, ng: usize) {
    if ng <= nf {
        return;
    }
    let mut source: Vec<u32> = Vec::with_capacity(ng);
    let mut copy: Vec<u32> = Vec::with_capacity(ng);
    while source.len() < ng {
        let j = source.len();
        source.push(if j < nf { j as u32 } else { NONE });
        copy.push(0);
    }
    h.blocks.source = source;
    h.blocks.copy = copy;
}

/// Instructions that moved to another block (`licm` hoists, `sink_boxes`): every instruction
/// of `g` that defines a value of `f` defined in a different block of `f`. Moves are listed in
/// ascending `(to_block, to_index)` order (the scan order of `g`). Instructions without a
/// definition never move in these passes. Shared by `derive_licm` and `derive_sink`.
fn derive_moves(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let mut h = Hints::empty();
    let site = instr_def_sites(f);
    let mut ds: Vec<ValId> = Vec::new();
    let mut moved: Vec<Moved> = Vec::new();
    let mut b = 0;
    while b < g.blocks.len() {
        let mut i = 0;
        while i < g.blocks[b].instrs.len() {
            ds.clear();
            ir::instr_defs(&g.blocks[b].instrs[i], &mut ds);
            if !ds.is_empty() && (ds[0].0 as usize) < site.len() {
                let (fb, fi) = site[ds[0].0 as usize];
                if fb != NONE && fb as usize != b {
                    moved.push(Moved { from_block: fb, from_index: fi, to_block: b as u32, to_index: i as u32 });
                }
            }
            i += 1;
        }
        b += 1;
    }
    h.points.moved = moved;
    h
}

/// `licm`: hoisted instructions (`PointMap`) and the preheaders it appended (`BlockMap`:
/// identity on `f`'s blocks, `NONE` for each new forwarding block). Empty when nothing moved.
pub fn derive_licm(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let mut h = derive_moves(f, g);
    if h.points.moved.is_empty() || g.blocks.len() < f.blocks.len() {
        return Hints::empty();
    }
    identity_then_new(&mut h, f.blocks.len(), g.blocks.len());
    h
}

/// `sink_boxes`: sunk instructions (`PointMap`); the CFG is unchanged.
pub fn derive_sink(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let h = derive_moves(f, g);
    if h.points.moved.is_empty() || g.blocks.len() != f.blocks.len() {
        return Hints::empty();
    }
    h
}

fn start_match(i: &SsaInstr) -> Option<(ValId, ValId, BlockId)> {
    match i {
        SsaInstr::Prim { op: PrimOp::BsStartMatch, dsts, args, fail: Some(fb) } => {
            if dsts.len() == 1 && args.len() == 1 {
                Some((dsts[0], args[0], *fb))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// bsm `hoist_starts`: a header `h` lost its `m = BsStartMatch(c, fail)` (no instruction of
/// `g` defines `m` any more) and every predecessor whose `Jump h` now passes a fresh value
/// (`>= f.val_types.len()`) at `c`'s param index got that value defined by a trailing
/// `BsStartMatch(_, fail)`. Empty when no header lost its start.
pub fn derive_bsm_hoist(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let mut h = Hints::empty();
    let n = f.blocks.len();
    if g.blocks.len() != n {
        return h;
    }
    let nv = f.val_types.len();
    let g_site = instr_def_sites(g);
    let mut hoists: Vec<EdgeHoist> = Vec::new();
    let mut hb = 0;
    while hb < n {
        let fh = &f.blocks[hb];
        if g.blocks[hb].instrs.len() + 1 == fh.instrs.len() {
            let mut si = usize::MAX;
            let mut i = 0;
            while i < fh.instrs.len() {
                if let Some((m, _, _)) = start_match(&fh.instrs[i]) {
                    let gone = (m.0 as usize) >= g_site.len() || g_site[m.0 as usize].0 == NONE;
                    if gone && si == usize::MAX {
                        si = i;
                    }
                }
                i += 1;
            }
            if si != usize::MAX {
                if let Some((_, c, fail)) = start_match(&fh.instrs[si]) {
                    let mut pidx = NONE;
                    let mut k = 0;
                    while k < fh.params.len() {
                        if fh.params[k] == c {
                            pidx = k as u32;
                        }
                        k += 1;
                    }
                    if pidx != NONE {
                        let copies = edge_copies(g, hb, pidx as usize, fail, nv);
                        hoists.push(EdgeHoist { header: hb as u32, from_index: si as u32, param_index: pidx, copies });
                    }
                }
            }
        }
        hb += 1;
    }
    if hoists.is_empty() {
        return h;
    }
    h.edge_hoists = hoists;
    h
}

/// The predecessors of `header` in `g` whose `Jump header` passes, at `pidx`, a fresh value
/// defined by their last instruction, a `BsStartMatch(_, fail)`.
fn edge_copies(g: &SsaFunction, header: usize, pidx: usize, fail: BlockId, nv: usize) -> Vec<(u32, u32, u32)> {
    let mut out: Vec<(u32, u32, u32)> = Vec::new();
    let mut p = 0;
    while p < g.blocks.len() {
        let blk = &g.blocks[p];
        if let SsaTerm::Jump { target, args } = &blk.term {
            if target.0 as usize == header && pidx < args.len() && !blk.instrs.is_empty() {
                let last = blk.instrs.len() - 1;
                if let Some((nm, _, fb)) = start_match(&blk.instrs[last]) {
                    if nm == args[pidx] && (nm.0 as usize) >= nv && fb == fail {
                        out.push((p as u32, last as u32, nm.0));
                    }
                }
            }
        }
        p += 1;
    }
    out
}

/// `tco`: `g` has one more block; its entry is new (fresh params forwarded by a `Jump` to the
/// moved old entry `header` = `f.blocks.len()`); every self tail call of `f` is a `Jump header`
/// in `g`, after an `Inserted` `RedsCheck` when `g`'s block is one instruction longer.
pub fn derive_tco(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let mut h = Hints::empty();
    let n = f.blocks.len();
    if n == 0 || g.blocks.len() != n + 1 {
        return h;
    }
    let header = n as u32;
    let entry_ok = match &g.blocks[0].term {
        SsaTerm::Jump { target, args } => target.0 == header && *args == g.blocks[0].params && g.blocks[0].instrs.is_empty(),
        _ => false,
    };
    if !entry_ok {
        return h;
    }
    let mut inserted: Vec<Inserted> = Vec::new();
    let mut ok = true;
    let mut b = 0;
    while b < n {
        let self_tail = matches!(&f.blocks[b].term, SsaTerm::TailCallDirect { callee, .. } if *callee == f.id);
        if self_tail {
            let gb = if b == 0 { n } else { b };
            let flen = f.blocks[b].instrs.len();
            let glen = g.blocks[gb].instrs.len();
            if glen == flen + 1 {
                inserted.push(Inserted { block: gb as u32, index: flen as u32 });
            } else if glen != flen {
                ok = false;
            }
        }
        b += 1;
    }
    if !ok {
        return h;
    }
    // `Inserted` ascending by `(block, index)`: the moved entry (`header`, the largest id) may
    // have been pushed first.
    let mut sorted: Vec<Inserted> = Vec::with_capacity(inserted.len());
    let mut k = 0;
    while k < inserted.len() {
        if inserted[k].block != header {
            sorted.push(Inserted { block: inserted[k].block, index: inserted[k].index });
        }
        k += 1;
    }
    k = 0;
    while k < inserted.len() {
        if inserted[k].block == header {
            sorted.push(Inserted { block: inserted[k].block, index: inserted[k].index });
        }
        k += 1;
    }
    let mut source: Vec<u32> = Vec::with_capacity(n + 1);
    let mut copy: Vec<u32> = Vec::with_capacity(n + 1);
    source.push(NONE);
    copy.push(0);
    let mut j = 1;
    while j <= n {
        source.push(if j == n { 0 } else { j as u32 });
        copy.push(0);
        j += 1;
    }
    h.blocks.source = source;
    h.blocks.copy = copy;
    h.inserted = sorted;
    h.tco.push(TcoHint { header });
    h
}

// ---------------------------------------------------------------------------------
// `spec::unroll_counted`.

/// `g` instruction `gi` is `f` instruction `fi` cloned with its uses renamed by `env` (an
/// `f`-value-indexed renaming), fresh definitions, and its side exit (if any) moved to `exit`.
/// On success binds `fi`'s definitions to `gi`'s in `env` and records them in `vm` / `vc`
/// with iteration `iter`.
fn clone_matches(
    fi: &SsaInstr,
    gi: &SsaInstr,
    env: &mut [ValId],
    exit: Option<BlockId>,
    vm: &mut [u32],
    vc: &mut [u32],
    iter: u32,
) -> bool {
    let mut df: Vec<ValId> = Vec::new();
    let mut dg: Vec<ValId> = Vec::new();
    ir::instr_defs(fi, &mut df);
    ir::instr_defs(gi, &mut dg);
    if df.len() != dg.len() {
        return false;
    }
    let mut uses: Vec<ValId> = Vec::new();
    ir::instr_uses(fi, &mut uses);
    let mut k = 0;
    let mut in_range = true;
    while k < uses.len() {
        in_range &= (uses[k].0 as usize) < env.len();
        k += 1;
    }
    k = 0;
    while k < df.len() {
        in_range &= (df[k].0 as usize) < env.len() && (dg[k].0 as usize) < vm.len();
        k += 1;
    }
    if !in_range {
        return false;
    }
    let mut exp = fi.clone();
    ir::instr_subst_uses(&mut exp, env);
    if let Some(e) = exit {
        if ir::instr_side_exit(&exp).is_some() {
            ir::set_side_exit(&mut exp, e);
        }
    }
    // Bind the definitions in `env` (uses are already renamed), compare, and undo on a
    // mismatch: no per-instruction copy of `env`.
    let mut saved: Vec<ValId> = Vec::with_capacity(df.len());
    k = 0;
    while k < df.len() {
        saved.push(env[df[k].0 as usize]);
        env[df[k].0 as usize] = dg[k];
        k += 1;
    }
    ir::instr_subst_defs(&mut exp, env);
    if exp != *gi {
        k = df.len();
        while k > 0 {
            k -= 1;
            env[df[k].0 as usize] = saved[k];
        }
        return false;
    }
    k = 0;
    while k < df.len() {
        vm[dg[k].0 as usize] = df[k].0;
        vc[dg[k].0 as usize] = iter;
        k += 1;
    }
    true
}

fn i64_const_of(f: &SsaFunction, site: &[(u32, u32)], v: ValId) -> Option<i64> {
    if (v.0 as usize) >= site.len() {
        return None;
    }
    let (b, i) = site[v.0 as usize];
    if b == NONE {
        return None;
    }
    match &f.blocks[b as usize].instrs[i as usize] {
        SsaInstr::ConstSmall { val, .. } => Some(*val),
        _ => None,
    }
}

fn param_index(params: &[ValId], v: ValId) -> u32 {
    let mut found = NONE;
    let mut k = 0;
    while k < params.len() {
        if params[k] == v {
            found = k as u32;
        }
        k += 1;
    }
    found
}

/// The `f` block of loop header `h` that jumps back to it (the two-block loop's body).
fn body_of(f: &SsaFunction, h: usize) -> usize {
    let mut b = usize::MAX;
    let mut succ: Vec<BlockId> = Vec::new();
    ir::term_succs(&f.blocks[h].term, &mut succ);
    let mut k = 0;
    while k < succ.len() {
        let s = succ[k].0 as usize;
        if s < f.blocks.len() && s != h {
            if let SsaTerm::Jump { target, .. } = &f.blocks[s].term {
                if target.0 as usize == h {
                    b = s;
                }
            }
        }
        k += 1;
    }
    b
}

/// `unroll_counted`: every group `H4, B4[, D4]` appended to `f` (see `spec.rs`, "Counted-loop
/// unrolling"). Old blocks keep their ids (entry edges retargeted `H -> H4`), so `BlockMap` is
/// identity on them plus `H4 -> H`, `B4 -> B` and `D4 -> D` (`D4 -> H` for an integer loop,
/// whose `D4` is the trampoline `Jump H(H4 params)`); `ValueMap` maps every cloned definition
/// (header constants, the `K` iterations of `B` with their iteration number, the clone of `D`);
/// one `UnrollHint` per group carries the guard data and the reductions; a binary-match `D4`
/// (a clone of `D`) is a `Resume` at `H` with `H4`'s params. Empty if any group does not have
/// that shape.
pub fn derive_unroll(f: &SsaFunction, g: &SsaFunction) -> Hints {
    let mut h = Hints::empty();
    let nf = f.blocks.len();
    let ng = g.blocks.len();
    if ng <= nf || g.val_types.len() < f.val_types.len() {
        return h;
    }
    let ngv = g.val_types.len();
    let mut vm: Vec<u32> = Vec::with_capacity(ngv);
    let mut vc: Vec<u32> = Vec::with_capacity(ngv);
    while vm.len() < ngv {
        vm.push(NONE);
        vc.push(0);
    }
    let mut source: Vec<u32> = Vec::with_capacity(ng);
    let mut copy: Vec<u32> = Vec::with_capacity(ng);
    while source.len() < nf {
        source.push(source.len() as u32);
        copy.push(0);
    }
    // Shared by every group (no per-group O(|f|) work): the def sites of `f`, and one renaming
    // that each group restores to the identity on the entries it bound.
    let site = instr_def_sites(f);
    let mut env = crate::opt::rewrite::identity_subst(f.val_types.len());
    let mut ok = true;
    let mut j = nf;
    let mut guard = 0;
    while j < ng && ok && guard < ng {
        guard += 1;
        match unroll_group(f, g, j, &site, &mut env, &mut vm, &mut vc) {
            Some((u, d4, hb, bb, db, resume)) => {
                let len = if d4 { 3 } else { 2 };
                source.push(hb);
                source.push(bb);
                copy.push(0);
                copy.push(0);
                if d4 {
                    source.push(db);
                    copy.push(0);
                    let mut args: Vec<u32> = Vec::new();
                    let p4 = &g.blocks[j].params;
                    let mut k = 0;
                    while k < p4.len() {
                        args.push(p4[k].0);
                        k += 1;
                    }
                    if resume {
                        h.resumes.resumes.push(Resume { deopt_block: (j + 2) as u32, resume_block: hb, args });
                    }
                }
                h.unroll.push(u);
                j += len;
            }
            None => ok = false,
        }
    }
    if !ok || source.len() != ng {
        return Hints::empty();
    }
    h.blocks.source = source;
    h.blocks.copy = copy;
    h.values.source = vm;
    h.values.copy = vc;
    h
}

/// One unroll group at `g` block `j`: `(hint, has D4, H, B, D4's source, D4 is a Resume)` in
/// `f` ids (an integer loop's `D4` is the trampoline to `H`, its source `H`).
fn unroll_group(
    f: &SsaFunction,
    g: &SsaFunction,
    j: usize,
    site: &[(u32, u32)],
    env: &mut [ValId],
    vm: &mut [u32],
    vc: &mut [u32],
) -> Option<(UnrollHint, bool, u32, u32, u32, bool)> {
    let nf = f.blocks.len();
    let ng = g.blocks.len();
    if j + 1 >= ng {
        return None;
    }
    let h4 = &g.blocks[j];
    let b4 = &g.blocks[j + 1];
    // H4 branches to the remainder loop H (an old block) and to B4.
    let (hh, is_bs) = match &h4.term {
        SsaTerm::Branch { then_bb, else_bb, .. } => {
            if else_bb.0 as usize == j + 1 && (then_bb.0 as usize) < nf {
                (then_bb.0 as usize, false)
            } else if then_bb.0 as usize == j + 1 && (else_bb.0 as usize) < nf {
                (else_bb.0 as usize, true)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    match &b4.term {
        SsaTerm::Jump { target, .. } => {
            if target.0 as usize != j {
                return None;
            }
        }
        _ => return None,
    }
    let fh = &f.blocks[hh];
    let bb = body_of(f, hh);
    if bb == usize::MAX || fh.params.len() != h4.params.len() || fh.instrs.len() < 2 {
        return None;
    }
    let fb = &f.blocks[bb];
    let jargs: Vec<ValId> = match &fb.term {
        SsaTerm::Jump { args, .. } => args.clone(),
        _ => Vec::new(),
    };
    if jargs.len() != fh.params.len() {
        return None;
    }
    // D4: the block B4's side exits go to, right after B4.
    let mut d4 = false;
    let mut i = 0;
    while i < b4.instrs.len() {
        if let Some(e) = ir::instr_side_exit(&b4.instrs[i]) {
            if e.0 as usize == j + 2 && j + 2 < ng {
                d4 = true;
            } else {
                return None;
            }
        }
        i += 1;
    }
    let mut fd = NONE;
    i = 0;
    while i < fb.instrs.len() {
        if let Some(e) = ir::instr_side_exit(&fb.instrs[i]) {
            fd = e.0;
        }
        i += 1;
    }
    if d4 && (fd == NONE || fd as usize >= nf) {
        return None;
    }
    let exit = if d4 { Some(BlockId((j + 2) as u32)) } else { None };
    // Header environment: H params -> H4 params, H's constants (and non-final position reads)
    // -> their clones at the start of H4.
    let mut k = 0;
    while k < fh.params.len() {
        let p = fh.params[k].0 as usize;
        if p >= env.len() || (h4.params[k].0 as usize) >= vm.len() {
            return None;
        }
        env[p] = h4.params[k];
        vm[h4.params[k].0 as usize] = fh.params[k].0;
        k += 1;
    }
    let nh = fh.instrs.len();
    let mut gp = 0;
    let mut q = 1;
    while q < nh {
        let wanted = match &fh.instrs[q] {
            SsaInstr::ConstSmall { .. } => true,
            SsaInstr::Prim { op: PrimOp::BsGetPosition, .. } => q + 1 < nh,
            _ => false,
        };
        if wanted {
            if gp >= h4.instrs.len() || !clone_matches(&fh.instrs[q], &h4.instrs[gp], env, None, vm, vc, 0) {
                return None;
            }
            gp += 1;
        }
        q += 1;
    }
    // K step constants `it * step`, then the guard.
    let kk = crate::opt::spec::UNROLL_K as usize;
    let mut step: i64 = 0;
    let mut steps: Vec<ValId> = Vec::with_capacity(kk);
    let mut it = 0;
    while it < kk {
        match h4.instrs.get(gp + it) {
            Some(SsaInstr::ConstSmall { dst, val }) => {
                if it == 0 {
                    step = *val;
                }
                steps.push(*dst);
            }
            _ => return None,
        }
        it += 1;
    }
    gp += kk;
    let mut u = UnrollHint {
        group_header: j as u32,
        source_header: hh as u32,
        factor: kk as u32,
        counter_param: NONE,
        step: 0,
        exit_value: 0,
        group_limit: 0,
        descending: false,
        bs_ctx_param: NONE,
        bs_step: 0,
        bs_bits: 0,
        bs_unit: 0,
        reductions: Vec::new(),
    };
    if is_bs {
        let (fbits, funit, fctx) = match &fh.instrs[nh - 1] {
            SsaInstr::Prim { op: PrimOp::BsEnsureAtLeast { bits, unit }, args, .. } if args.len() == 1 => (*bits, *unit, args[0]),
            _ => return None,
        };
        let (gbits, gunit, gctx) = match h4.instrs.get(gp) {
            Some(SsaInstr::Prim { op: PrimOp::BsEnsureAtLeast { bits, unit }, args, .. }) if args.len() == 1 => (*bits, *unit, args[0]),
            _ => return None,
        };
        let pc = param_index(&fh.params, fctx);
        if pc == NONE || h4.params[pc as usize] != gctx || gunit != funit || gbits < fbits || kk < 2 {
            return None;
        }
        u.bs_ctx_param = pc;
        u.counter_param = pc;
        u.bs_bits = fbits;
        u.bs_unit = funit as u64;
        u.bs_step = (gbits - fbits) / (kk as u64 - 1);
    } else {
        let (x, y) = match &fh.instrs[nh - 1] {
            SsaInstr::CmpEq { lhs, rhs, .. } => (*lhs, *rhs),
            _ => return None,
        };
        let (n, c0) = match i64_const_of(f, site, y) {
            Some(c) => (x, c),
            None => (y, i64_const_of(f, site, x)?),
        };
        let limit = match h4.instrs.get(gp) {
            Some(SsaInstr::ConstSmall { dst, val }) => (*dst, *val),
            _ => return None,
        };
        let (lhs, rhs) = match h4.instrs.get(gp + 1) {
            Some(SsaInstr::CmpLt { lhs, rhs, .. }) => (*lhs, *rhs),
            _ => return None,
        };
        let cj = param_index(&fh.params, n);
        if cj == NONE {
            return None;
        }
        let pj = h4.params[cj as usize];
        u.descending = lhs == pj && rhs == limit.0;
        if !(u.descending || lhs == limit.0 && rhs == pj) {
            return None;
        }
        u.counter_param = cj;
        u.exit_value = c0;
        u.group_limit = limit.1;
    }
    // B4: `RedsCheck`, then K clones of B (reduction adds dropped, the counter step computed
    // from the group start, the last one possibly moved to the end), then the reduction sums.
    if !matches!(b4.instrs.first(), Some(SsaInstr::RedsCheck { .. })) {
        return None;
    }
    let cj = u.counter_param as usize;
    let counter_next = if is_bs { ValId(NONE) } else { jargs[cj] };
    let mut gi = 1;
    let mut iu = 0;
    let mut red: Vec<bool> = Vec::new();
    red.resize(fh.params.len(), false);
    let mut deferred_step = usize::MAX;
    while iu < kk {
        let mut fi = 0;
        while fi < fb.instrs.len() {
            let ins = &fb.instrs[fi];
            let mut df: Vec<ValId> = Vec::new();
            ir::instr_defs(ins, &mut df);
            let is_step = !is_bs && df.len() == 1 && df[0] == counter_next;
            if is_step {
                // `Add/Sub { lhs: p4[j], rhs: steps[iu], overflow: None }`.
                let at = if gi < b4.instrs.len() && step_instr_ok(&b4.instrs[gi], ins, h4.params[cj], steps[iu]) {
                    gi += 1;
                    gi - 1
                } else if iu + 1 == kk {
                    deferred_step = fi;
                    usize::MAX
                } else {
                    return None;
                };
                if at != usize::MAX {
                    bind_step(&b4.instrs[at], ins, env, vm, vc, iu as u32);
                }
                if u.step == 0 {
                    u.step = match ins {
                        SsaInstr::Sub { .. } => step.wrapping_neg(),
                        _ => step,
                    };
                }
            } else if gi < b4.instrs.len() && clone_matches(ins, &b4.instrs[gi], env, exit, vm, vc, iu as u32) {
                gi += 1;
            } else {
                // A reduction site `acc' = acc + x` (acc a header param, acc' its jump arg):
                // dropped from the clones, summed at the end.
                let r = reduction_param(ins, &fh.params, &jargs);
                if r == NONE {
                    return None;
                }
                red[r as usize] = true;
            }
            fi += 1;
        }
        // Next iteration: header params -> the values passed back (reductions stay put).
        let mut next: Vec<ValId> = Vec::with_capacity(fh.params.len());
        k = 0;
        while k < fh.params.len() {
            let a = jargs[k].0 as usize;
            next.push(if red[k] || a >= env.len() { h4.params[k] } else { env[a] });
            k += 1;
        }
        k = 0;
        while k < fh.params.len() {
            env[fh.params[k].0 as usize] = next[k];
            k += 1;
        }
        iu += 1;
    }
    // Tail: reduction sums (new values, no counterpart) and the deferred last step.
    if deferred_step != usize::MAX {
        let last = b4.instrs.len();
        if last == 0 || last <= gi || !step_instr_ok(&b4.instrs[last - 1], &fb.instrs[deferred_step], h4.params[cj], steps[kk - 1]) {
            return None;
        }
        bind_step(&b4.instrs[last - 1], &fb.instrs[deferred_step], env, vm, vc, (kk - 1) as u32);
    }
    let gargs: &[ValId] = match &b4.term {
        SsaTerm::Jump { args, .. } => args,
        _ => &[],
    };
    if gargs.len() != fh.params.len() {
        return None;
    }
    k = 0;
    while k < fh.params.len() {
        if red[k] {
            u.reductions.push((gargs[k].0, jargs[k].0));
        }
        k += 1;
    }
    // Ascending by `g` value.
    let mut a = 0;
    while a < u.reductions.len() {
        let mut m = a;
        let mut b = a + 1;
        while b < u.reductions.len() {
            if u.reductions[b].0 < u.reductions[m].0 {
                m = b;
            }
            b += 1;
        }
        u.reductions.swap(a, m);
        a += 1;
    }
    // Integer loop: D4 restarts the group in the scalar loop, `Jump H(H4 params)`.
    if d4 && !is_bs {
        let gdb = &g.blocks[j + 2];
        let ok = gdb.params.is_empty()
            && gdb.instrs.is_empty()
            && match &gdb.term {
                SsaTerm::Jump { target, args } => target.0 as usize == hh && *args == h4.params,
                _ => false,
            };
        if !ok {
            return None;
        }
    }
    // Binary-match loop: D4 is a clone of D with the header environment of the group start.
    if d4 && is_bs {
        let fdb = &f.blocks[fd as usize];
        let gdb = &g.blocks[j + 2];
        if fdb.instrs.len() != gdb.instrs.len() {
            return None;
        }
        // D4 sees the group start: H params -> H4 params (H's constants -> their clones are
        // still bound; D reads nothing defined in B, so B's bindings cannot match there).
        k = 0;
        while k < fh.params.len() {
            env[fh.params[k].0 as usize] = h4.params[k];
            k += 1;
        }
        i = 0;
        while i < fdb.instrs.len() {
            if !clone_matches(&fdb.instrs[i], &gdb.instrs[i], env, None, vm, vc, 0) {
                return None;
            }
            i += 1;
        }
    }
    // Back to the identity on everything this group bound: H's params and the definitions of
    // H, B and D.
    reset_env(env, &fh.params);
    reset_defs(env, fh);
    reset_defs(env, fb);
    if d4 && is_bs {
        reset_defs(env, &f.blocks[fd as usize]);
    }
    let src = if d4 && !is_bs { hh as u32 } else { fd };
    Some((u, d4, hh as u32, bb as u32, src, d4 && is_bs))
}

fn reset_env(env: &mut [ValId], vals: &[ValId]) {
    let mut k = 0;
    while k < vals.len() {
        let v = vals[k].0 as usize;
        if v < env.len() {
            env[v] = vals[k];
        }
        k += 1;
    }
}

fn reset_defs(env: &mut [ValId], blk: &SsaBlock) {
    let mut ds: Vec<ValId> = Vec::new();
    let mut i = 0;
    while i < blk.instrs.len() {
        ds.clear();
        ir::instr_defs(&blk.instrs[i], &mut ds);
        reset_env(env, &ds);
        i += 1;
    }
}

/// `g` instruction `gi` is the unrolled counter step of `f` step `fi`: same operation,
/// `lhs` the group-start counter, `rhs` the cumulative step constant, no overflow exit.
fn step_instr_ok(gi: &SsaInstr, fi: &SsaInstr, counter: ValId, k: ValId) -> bool {
    match (gi, fi) {
        (SsaInstr::Add { lhs, rhs, overflow: None, .. }, SsaInstr::Add { .. })
        | (SsaInstr::Sub { lhs, rhs, overflow: None, .. }, SsaInstr::Sub { .. }) => *lhs == counter && *rhs == k,
        _ => false,
    }
}

fn bind_step(gi: &SsaInstr, fi: &SsaInstr, env: &mut [ValId], vm: &mut [u32], vc: &mut [u32], iter: u32) {
    let mut df: Vec<ValId> = Vec::new();
    let mut dg: Vec<ValId> = Vec::new();
    ir::instr_defs(fi, &mut df);
    ir::instr_defs(gi, &mut dg);
    if df.len() == 1 && dg.len() == 1 && (df[0].0 as usize) < env.len() && (dg[0].0 as usize) < vm.len() {
        env[df[0].0 as usize] = dg[0];
        vm[dg[0].0 as usize] = df[0].0;
        vc[dg[0].0 as usize] = iter;
    }
}

/// The header param index `r` of a reduction site `jargs[r] = Add(params[r], x)`, else `NONE`.
fn reduction_param(ins: &SsaInstr, params: &[ValId], jargs: &[ValId]) -> u32 {
    match ins {
        SsaInstr::Add { dst, lhs, rhs, .. } => {
            let mut r = NONE;
            let mut k = 0;
            while k < params.len() && k < jargs.len() {
                if jargs[k] == *dst && ((params[k] == *lhs) != (params[k] == *rhs)) {
                    r = k as u32;
                }
                k += 1;
            }
            r
        }
        _ => NONE,
    }
}

// ---------------------------------------------------------------------------------
// `spec::spec_loops`.

/// `a` and `b` are the same instruction up to block references (side exits).
fn same_up_to_blocks(a: &SsaInstr, b: &SsaInstr) -> bool {
    let mut x = a.clone();
    let mut y = b.clone();
    if ir::instr_side_exit(&x).is_some() {
        ir::set_side_exit(&mut x, BlockId(0));
    }
    if ir::instr_side_exit(&y).is_some() {
        ir::set_side_exit(&mut y, BlockId(0));
    }
    x == y
}

fn same_block_up_to_targets(a: &SsaBlock, b: &SsaBlock) -> bool {
    if a.params != b.params || a.instrs.len() != b.instrs.len() {
        return false;
    }
    if core::mem::discriminant(&a.term) != core::mem::discriminant(&b.term) {
        return false;
    }
    let mut ua: Vec<ValId> = Vec::new();
    let mut ub: Vec<ValId> = Vec::new();
    ir::term_uses(&a.term, &mut ua);
    ir::term_uses(&b.term, &mut ub);
    if ua != ub {
        return false;
    }
    let mut i = 0;
    let mut ok = true;
    while i < a.instrs.len() && ok {
        ok = same_up_to_blocks(&a.instrs[i], &b.instrs[i]);
        i += 1;
    }
    ok
}

/// The resume function `r` (id `func`) built from `f` (the pass input) or, for blocks an
/// earlier loop of the same call already rewrote, from `g`: entry `Jump copy(H)(fresh..)`,
/// then copies of the region blocks in ascending source order, then possibly an
/// `Unreachable` block. Returns the hint and `H`.
fn resume_fn(f: &SsaFunction, g: &SsaFunction, r: &SsaFunction, func: u32) -> Option<(ResumeFnHint, u32)> {
    let nr = r.blocks.len();
    if nr < 2 {
        return None;
    }
    let mut block_source: Vec<u32> = Vec::with_capacity(nr);
    block_source.push(NONE);
    let mut next = 0;
    let mut k = 1;
    while k < nr {
        let rb = &r.blocks[k];
        let mut found = NONE;
        if rb.instrs.is_empty() && rb.params.is_empty() && matches!(rb.term, SsaTerm::Unreachable) && k + 1 == nr {
            // The restart failure target (or an empty unreachable source block).
            found = NONE;
        } else {
            let mut s = next;
            while s < f.blocks.len() && found == NONE {
                if same_block_up_to_targets(&f.blocks[s], rb) || (s < g.blocks.len() && same_block_up_to_targets(&g.blocks[s], rb)) {
                    found = s as u32;
                }
                s += 1;
            }
            if found == NONE {
                return None;
            }
            next = found as usize + 1;
        }
        block_source.push(found);
        k += 1;
    }
    let entry = &r.blocks[0];
    let (target, jargs) = match &entry.term {
        SsaTerm::Jump { target, args } => (target.0 as usize, args),
        _ => return None,
    };
    if target >= nr || block_source[target] == NONE {
        return None;
    }
    let h = block_source[target];
    let nh = f.blocks[h as usize].params.len();
    if entry.params.len() < nh || jargs.len() != nh {
        return None;
    }
    let mut outer: Vec<u32> = Vec::new();
    let mut q = nh;
    while q < entry.params.len() {
        outer.push(entry.params[q].0);
        q += 1;
    }
    // Restarted contexts: `jargs[k]` is not the fresh param `k` but a `BsStartMatch` of it.
    let mut restarted_ctx: Vec<u32> = Vec::new();
    q = 0;
    while q < nh {
        if jargs[q] != entry.params[q] {
            restarted_ctx.push(q as u32);
        }
        q += 1;
    }
    Some((ResumeFnHint { func, block_source, outer, restarted_ctx }, h))
}

fn push_repr(reprs: &mut Vec<Repr>, seen: &mut [bool], value: ValId, shadow: ValId) {
    let s = shadow.0 as usize;
    if s < seen.len() && !seen[s] {
        seen[s] = true;
        reprs.push(Repr { value: value.0, shadow: shadow.0, kind: 1, index: 0 });
    }
}

/// `spec_loops` on function `f` (`g` its output, `created` the resume functions the call
/// appended, the first with id `first_id`). Per created function a `ResumeFnHint`; every new
/// block of `g` is a preheader (a `Jump` to an old block) or a deopt / preheader-failure block (`BlockMap`
/// `NONE`), the latter a `Resume` at the loop header with its tail-call arguments; `ReprMap`
/// pairs every `I64` shadow with the `Term` value it shadows (linked by a `BoxI64` /
/// `UnboxI64` in `g`, or a constant right after the value's definition); a preheader rebox
/// `ob = BoxI64(UnboxI64(v))` maps to `v` in `ValueMap`; in old blocks, every instruction of
/// `g` that is not `f`'s instruction at the aligned position (same constructor, same
/// definitions) is `Inserted`.
pub fn derive_spec_loops(f: &SsaFunction, g: &SsaFunction, created: &[SsaFunction], first_id: u32) -> Hints {
    let mut h = Hints::empty();
    let nf = f.blocks.len();
    let ng = g.blocks.len();
    let nfv = f.val_types.len();
    let ngv = g.val_types.len();
    if created.is_empty() || ng < nf || ngv < nfv {
        return h;
    }
    // Resume functions.
    let mut headers: Vec<u32> = Vec::with_capacity(created.len());
    let mut c = 0;
    while c < created.len() {
        match resume_fn(f, g, &created[c], first_id + c as u32) {
            Some((r, hd)) => {
                h.resume_fns.push(r);
                headers.push(hd);
            }
            None => return Hints::empty(),
        }
        c += 1;
    }
    // New blocks: preheaders and resume blocks.
    let mut source: Vec<u32> = Vec::with_capacity(ng);
    let mut copy: Vec<u32> = Vec::with_capacity(ng);
    let mut b = 0;
    while b < ng {
        source.push(if b < nf { b as u32 } else { NONE });
        copy.push(0);
        if b >= nf {
            let blk = &g.blocks[b];
            match &blk.term {
                SsaTerm::TailCallDirect { callee, args } => {
                    let idx = callee.0.wrapping_sub(first_id) as usize;
                    if idx >= headers.len() {
                        return Hints::empty();
                    }
                    let mut a: Vec<u32> = Vec::with_capacity(args.len());
                    let mut k = 0;
                    while k < args.len() {
                        a.push(args[k].0);
                        k += 1;
                    }
                    h.resumes.resumes.push(Resume { deopt_block: b as u32, resume_block: headers[idx], args: a });
                }
                // A preheader (`licm::preheader`): forwards to an old block; spec_loops adds its
                // input checks to it and may pass shadows on its edge.
                SsaTerm::Jump { target, .. } => {
                    if target.0 as usize >= nf {
                        return Hints::empty();
                    }
                }
                _ => return Hints::empty(),
            }
        }
        b += 1;
    }
    // Shadows, reboxes, inserted instructions.
    let mut vm: Vec<u32> = Vec::with_capacity(ngv);
    let mut vc: Vec<u32> = Vec::with_capacity(ngv);
    while vm.len() < ngv {
        vm.push(NONE);
        vc.push(0);
    }
    let mut reprs: Vec<Repr> = Vec::new();
    let mut seen: Vec<bool> = Vec::with_capacity(ngv);
    while seen.len() < ngv {
        seen.push(false);
    }
    let mut unboxed_from: Vec<u32> = Vec::with_capacity(ngv);
    while unboxed_from.len() < ngv {
        unboxed_from.push(NONE);
    }
    b = 0;
    while b < ng {
        let blk = &g.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            match &blk.instrs[i] {
                SsaInstr::UnboxI64 { dst, src, .. } => {
                    if (dst.0 as usize) >= nfv && (dst.0 as usize) < ngv && (src.0 as usize) < nfv {
                        push_repr(&mut reprs, &mut seen, *src, *dst);
                        unboxed_from[dst.0 as usize] = src.0;
                    }
                }
                SsaInstr::BoxI64 { dst, src } => {
                    if (src.0 as usize) >= nfv && (src.0 as usize) < ngv {
                        if (dst.0 as usize) < nfv {
                            push_repr(&mut reprs, &mut seen, *dst, *src);
                        } else if (dst.0 as usize) < ngv && unboxed_from[src.0 as usize] != NONE {
                            vm[dst.0 as usize] = unboxed_from[src.0 as usize];
                        }
                    }
                }
                // `d = ...; shadow(d) = ConstSmall c` (a speculated constant definition).
                SsaInstr::ConstSmall { dst, .. } if i > 0 && (dst.0 as usize) >= nfv && b < nf => {
                    let mut ds: Vec<ValId> = Vec::new();
                    ir::instr_defs(&blk.instrs[i - 1], &mut ds);
                    if ds.len() == 1 && (ds[0].0 as usize) < nfv {
                        push_repr(&mut reprs, &mut seen, ds[0], *dst);
                    }
                }
                _ => {}
            }
            i += 1;
        }
        b += 1;
    }
    // Ascending by shadow: place by shadow index (shadows are distinct values of `g`).
    let mut at: Vec<u32> = Vec::with_capacity(ngv);
    while at.len() < ngv {
        at.push(NONE);
    }
    let mut k = 0;
    while k < reprs.len() {
        at[reprs[k].shadow as usize] = k as u32;
        k += 1;
    }
    let mut sorted: Vec<Repr> = Vec::with_capacity(reprs.len());
    let mut v = 0;
    while v < ngv {
        if at[v] != NONE {
            let r = &reprs[at[v] as usize];
            sorted.push(Repr { value: r.value, shadow: r.shadow, kind: r.kind, index: r.index });
        }
        v += 1;
    }
    let reprs = sorted;
    // Alignment of old blocks.
    let mut inserted: Vec<Inserted> = Vec::new();
    let mut fd: Vec<ValId> = Vec::new();
    let mut gd: Vec<ValId> = Vec::new();
    b = 0;
    while b < nf {
        let fb = &f.blocks[b];
        let gb = &g.blocks[b];
        let mut fi = 0;
        let mut gi = 0;
        while gi < gb.instrs.len() {
            let mut kept = false;
            if fi < fb.instrs.len() {
                fd.clear();
                gd.clear();
                ir::instr_defs(&fb.instrs[fi], &mut fd);
                ir::instr_defs(&gb.instrs[gi], &mut gd);
                kept = fd == gd && core::mem::discriminant(&fb.instrs[fi]) == core::mem::discriminant(&gb.instrs[gi]);
                if !kept && !fd.is_empty() && fd == gd {
                    // Replaced in place (a compare rewritten to `I64`): same definition.
                    kept = true;
                }
            }
            if kept {
                fi += 1;
            } else {
                inserted.push(Inserted { block: b as u32, index: gi as u32 });
                // `f`'s instruction was replaced by a shadow op + `BoxI64` of its value: the
                // `BoxI64` redefines it, so skip `f`'s instruction there.
                if fi < fb.instrs.len() {
                    fd.clear();
                    ir::instr_defs(&fb.instrs[fi], &mut fd);
                    if let SsaInstr::BoxI64 { dst, .. } = &gb.instrs[gi] {
                        if fd.len() == 1 && fd[0] == *dst {
                            fi += 1;
                        }
                    }
                }
            }
            gi += 1;
        }
        b += 1;
    }
    h.blocks.source = source;
    h.blocks.copy = copy;
    h.values.source = vm;
    h.values.copy = vc;
    h.reprs.reprs = reprs;
    h.inserted = inserted;
    h
}
