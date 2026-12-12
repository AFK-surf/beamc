//! Route B hint derivation (`beamc_core::opt_verify::derive`) on the repo corpus.
//!
//! Replays the optimizer pipeline (`opt::optimize_program_with_stats`, sequential reference
//! order) on every tracked `.beam`, with the oracle's planning witness, and around every call
//! of a pass with a derivation it snapshots the input `f`, runs the real pass to get `g`,
//! derives the hint from `(f, g)` and checks it is **complete**: replaying the hint on `f`
//! (a test-only reference applier) reproduces `g` exactly. Prints the coverage per pass and
//! requires 100%.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt::{self, facts, fold, gvn, ir, licm, rewrite, sink, spec, sroa, unbox, OptStats};
use beamc_core::opt_verify::derive;
use beamc_core::opt_verify::hints::Hints;
use beamc_core::ssa::{lift_program, BlockId, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use beamc_core::ssa::verify::{verify_code, VERIFY_OK};
use beamc_core::ssa::verify_incr::{changed_blocks, verify_code_advance, verify_code_after, verify_code_base};
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Default, Debug)]
struct Cov {
    calls: u64,
    changed: u64,
    complete: u64,
    misses: Vec<String>,
}

const PASSES: [&str; 8] = ["remove_unreachable", "merge_blocks", "tco", "bsm_hoist", "licm", "sink", "unroll", "spec_loops"];

type Derive = fn(&SsaFunction, &SsaFunction) -> Hints;
type Check = fn(&SsaFunction, &Hints, &SsaFunction) -> bool;

fn is_empty(h: &Hints) -> bool {
    h.blocks.source.is_empty()
        && h.merges.is_empty()
        && h.points.moved.is_empty()
        && h.edge_hoists.is_empty()
        && h.tco.is_empty()
        && h.inserted.is_empty()
        && h.unroll.is_empty()
}

/// spec_loops: complete when (1) every resume function has a `ResumeFnHint` whose mapped
/// blocks are copies of the named source blocks of `f` or `g`, (2) every new block of `g` is a
/// `Resume` or a preheader `Jump`, (3) removing the `Inserted` instructions from each old block
/// leaves `f`'s instructions in order (each with the same definitions, or replaced by an
/// inserted `BoxI64` of its value), and (4) every new value defined in an old block is a
/// `ReprMap` shadow, a `ValueMap` rebox, a constant or a match position.
fn check_spec(f: &SsaFunction, g: &SsaFunction, created: &[SsaFunction], h: &Hints) -> bool {
    let nf = f.blocks.len();
    let nfv = f.val_types.len() as u32;
    if h.resume_fns.len() != created.len() || h.blocks.source.len() != g.blocks.len() {
        return false;
    }
    for (r, fh) in created.iter().zip(&h.resume_fns) {
        if fh.block_source.len() != r.blocks.len() {
            return false;
        }
        for (k, &s) in fh.block_source.iter().enumerate().skip(1) {
            if s == u32::MAX {
                if k + 1 != r.blocks.len() || !matches!(r.blocks[k].term, SsaTerm::Unreachable) {
                    return false;
                }
                continue;
            }
            let s = s as usize;
            let same = |b: &beamc_core::ssa::SsaBlock| b.params == r.blocks[k].params && b.instrs.len() == r.blocks[k].instrs.len();
            if !(same(&f.blocks[s]) || g.blocks.get(s).is_some_and(same)) {
                return false;
            }
        }
    }
    for (b, blk) in g.blocks.iter().enumerate().skip(nf) {
        let resume = h.resumes.resumes.iter().any(|r| r.deopt_block as usize == b);
        let pre = matches!(&blk.term, SsaTerm::Jump { target, .. } if (target.0 as usize) < nf);
        if !(resume || pre) {
            return false;
        }
    }
    let shadows: std::collections::HashSet<u32> = h.reprs.reprs.iter().map(|r| r.shadow).collect();
    for b in 0..nf {
        let ins: Vec<usize> = h.inserted.iter().filter(|x| x.block as usize == b).map(|x| x.index as usize).collect();
        let gb = &g.blocks[b];
        let mut kept = Vec::new();
        let mut boxed = std::collections::HashSet::new();
        for (i, gi) in gb.instrs.iter().enumerate() {
            if ins.contains(&i) {
                if let SsaInstr::BoxI64 { dst, .. } = gi {
                    boxed.insert(dst.0);
                }
                let mut ds = Vec::new();
                ir::instr_defs(gi, &mut ds);
                for d in ds {
                    let explained = d.0 < nfv
                        || shadows.contains(&d.0)
                        || h.values.source[d.0 as usize] != u32::MAX
                        || matches!(gi, SsaInstr::ConstSmall { .. } | SsaInstr::Prim { op: PrimOp::BsGetPosition, .. });
                    if !explained {
                        return false;
                    }
                }
            } else {
                kept.push(gi);
            }
        }
        let mut k = kept.into_iter();
        for fi in &f.blocks[b].instrs {
            let mut fd = Vec::new();
            ir::instr_defs(fi, &mut fd);
            if fd.len() == 1 && boxed.contains(&fd[0].0) {
                continue;
            }
            let Some(gi) = k.next() else { return false };
            let mut gd = Vec::new();
            ir::instr_defs(gi, &mut gd);
            if fd != gd {
                return false;
            }
        }
        if k.next().is_some() {
            return false;
        }
    }
    true
}

/// Incoming edges (side exits + terminator arms) per block (`rewrite::pred_counts`).
fn pred_counts(f: &SsaFunction) -> Vec<u32> {
    let mut c = vec![0u32; f.blocks.len()];
    for blk in &f.blocks {
        for i in &blk.instrs {
            if let Some(t) = ir::instr_side_exit(i) {
                c[t.0 as usize] += 1;
            }
        }
        let mut arms = Vec::new();
        ir::term_arms(&blk.term, &mut arms);
        for (_, t) in arms {
            c[t.0 as usize] += 1;
        }
    }
    c
}

/// The trivial-phi forwarding half of `rewrite::forward_single_pred_params` (before its
/// unroll and remat steps). The end-of-replay comparison with the real optimizer checks
/// this copy stays faithful.
fn forward_only(f: &mut SsaFunction) {
    let edges = rewrite::in_edges(f);
    let preds = pred_counts(f);
    let mut subst = rewrite::identity_subst(f.val_types.len());
    let mut n = 0;
    for b in 1..f.blocks.len() {
        if !f.blocks[b].params.is_empty() && edges[b].len() == 1 && preds[b] == 1 {
            let (pred, arm) = edges[b][0];
            if pred as usize != b {
                let ps = std::mem::take(&mut f.blocks[b].params);
                if let Some(args) = ir::arm_args_mut(&mut f.blocks[pred as usize].term, arm) {
                    for k in 0..ps.len().min(args.len()) {
                        subst[ps[k].0 as usize] = args[k];
                    }
                    *args = Vec::new();
                }
                n += 1;
            }
        }
    }
    if n > 0 {
        rewrite::apply_subst(f, &mut subst);
    }
}

/// unroll: the hint is complete when (1) the old blocks of `g` are `f`'s with entry edges
/// redirected `H -> H4`, (2) every new block is mapped to its source, and (3) every value
/// defined in a new block either has a `ValueMap` source or is one of the group's own values
/// (step constants, the guard, reduction sums, `RedsCheck` has none).
fn check_unroll(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let nf = f.blocks.len();
    if h.blocks.source.len() != g.blocks.len() || h.unroll.is_empty() {
        return false;
    }
    let mut norm = g.clone();
    norm.blocks.truncate(nf);
    for u in &h.unroll {
        for blk in &mut norm.blocks {
            ir::term_retarget(&mut blk.term, BlockId(u.group_header), BlockId(u.source_header));
        }
    }
    if norm.blocks != f.blocks {
        return false;
    }
    // Every new block covered; count the unexplained new values per group.
    let mut unexplained = 0usize;
    for b in nf..g.blocks.len() {
        if h.blocks.source[b] == u32::MAX {
            return false;
        }
        for i in &g.blocks[b].instrs {
            let mut ds = Vec::new();
            ir::instr_defs(i, &mut ds);
            for d in ds {
                if h.values.source[d.0 as usize] == u32::MAX {
                    unexplained += 1;
                }
            }
        }
    }
    // Per group: K step constants + guard (1 bs, or limit + compare) + per reduction at most
    // K-1 tree adds + 1 final add.
    let k = beamc_core::opt::spec::UNROLL_K as usize;
    let allowed: usize = h
        .unroll
        .iter()
        .map(|u| k + if u.bs_ctx_param != u32::MAX { 1 } else { 2 } + u.reductions.len() * k)
        .sum();
    unexplained <= allowed
}

// ---------------------------------------------------------------------------------
// Mutants: `g` is untrusted on the Route B path, so deriving from a malformed output must not
// panic (it may only give no hint).

/// Deterministic mutants of `g`: a block deleted / duplicated, a terminator target, an
/// instruction's uses or definitions pointed out of range, `val_types` truncated, a block's
/// instructions truncated. `seed` picks the positions.
fn mutants(g: &SsaFunction, seed: u64) -> Vec<SsaFunction> {
    let mut x = seed | 1;
    let mut rnd = |n: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        if n == 0 { 0 } else { (x % n as u64) as usize }
    };
    let nb = g.blocks.len();
    let mut out = Vec::new();
    if nb == 0 {
        return out;
    }
    let far = ValId(u32::MAX - 1);
    let bad_vals = vec![far; g.val_types.len()];
    let mut m = g.clone();
    m.blocks.remove(rnd(nb));
    out.push(m);
    let mut m = g.clone();
    let b = rnd(nb);
    m.blocks.push(g.blocks[b].clone());
    out.push(m);
    let mut m = g.clone();
    let b = rnd(nb);
    let mut succ = Vec::new();
    ir::term_succs(&m.blocks[b].term, &mut succ);
    if let Some(&t) = succ.first() {
        ir::term_retarget(&mut m.blocks[b].term, t, BlockId(1_000_000));
    }
    let mut ins: Vec<(usize, usize)> = Vec::new();
    for (bi, blk) in g.blocks.iter().enumerate() {
        for ii in 0..blk.instrs.len() {
            ins.push((bi, ii));
        }
    }
    if let Some(&(bi, ii)) = ins.get(rnd(ins.len())) {
        ir::instr_retarget(&mut m.blocks[bi].instrs[ii], BlockId(0), BlockId(1_000_000));
        if let Some(e) = ir::instr_side_exit(&m.blocks[bi].instrs[ii]) {
            ir::instr_retarget(&mut m.blocks[bi].instrs[ii], e, BlockId(1_000_000));
        }
    }
    out.push(m);
    if let Some(&(bi, ii)) = ins.get(rnd(ins.len())) {
        let mut m = g.clone();
        ir::instr_subst_uses(&mut m.blocks[bi].instrs[ii], &bad_vals);
        out.push(m);
        let mut m = g.clone();
        ir::instr_subst_defs(&mut m.blocks[bi].instrs[ii], &bad_vals);
        out.push(m);
    }
    let mut m = g.clone();
    let b = rnd(nb);
    ir::term_subst_uses(&mut m.blocks[b].term, &bad_vals);
    out.push(m);
    let mut m = g.clone();
    m.val_types.truncate(g.val_types.len() / 2);
    out.push(m);
    let mut m = g.clone();
    let b = rnd(nb);
    let half = m.blocks[b].instrs.len() / 2;
    m.blocks[b].instrs.truncate(half);
    m.blocks[b].params.clear();
    out.push(m);
    out
}

/// `run()`'s result and its fastest time over `BEAMC_TIMING_REPS` runs (default 1; the
/// published numbers use 5), in nanoseconds.
fn min_time<T>(mut run: impl FnMut() -> T) -> (T, u128) {
    let reps: u32 = std::env::var("BEAMC_TIMING_REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(1).max(1);
    let mut best = u128::MAX;
    let mut out = None;
    for _ in 0..reps {
        let t = Instant::now();
        let r = run();
        best = best.min(t.elapsed().as_nanos());
        out = Some(r);
    }
    (out.unwrap(), best)
}

fn no_panic_val<T>(run: impl FnOnce() -> T) -> T {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
        Ok(v) => v,
        Err(_) => panic!("verify_code_after panicked on a malformed output"),
    }
}

fn no_panic<T>(what: &str, run: impl FnOnce() -> T) {
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
    assert!(r.is_ok(), "derive panicked on a malformed output: {what}");
}

// ---------------------------------------------------------------------------------
// Reference appliers (test-only): what a hint claims `g` is, built from `f`.

fn apply_remove_unreachable(f: &SsaFunction, h: &Hints) -> Option<SsaFunction> {
    let src = &h.blocks.source;
    let mut map = vec![0u32; f.blocks.len()];
    for (j, &s) in src.iter().enumerate() {
        *map.get_mut(s as usize)? = j as u32;
    }
    let mut g = f.clone();
    g.blocks = src
        .iter()
        .enumerate()
        .map(|(j, &s)| {
            let mut b = f.blocks[s as usize].clone();
            b.id = BlockId(j as u32);
            for i in &mut b.instrs {
                ir::instr_remap_blocks(i, &map);
            }
            ir::term_remap_blocks(&mut b.term, &map);
            b
        })
        .collect();
    Some(g)
}

fn apply_merges(f: &SsaFunction, h: &Hints) -> Option<SsaFunction> {
    let mut g = f.clone();
    let mut subst = rewrite::identity_subst(f.val_types.len());
    for m in &h.merges {
        let (a, b) = (m.into as usize, m.from as usize);
        if g.blocks[a].instrs.len() != m.at as usize {
            return None;
        }
        let args = match &g.blocks[a].term {
            SsaTerm::Jump { target, args } if target.0 as usize == b => args.clone(),
            _ => return None,
        };
        let fb = f.blocks[b].clone();
        for (k, p) in fb.params.iter().enumerate() {
            subst[p.0 as usize] = *args.get(k)?;
        }
        g.blocks[a].instrs.extend(fb.instrs);
        g.blocks[a].term = fb.term;
        g.blocks[b].instrs.clear();
        g.blocks[b].params.clear();
        g.blocks[b].term = SsaTerm::Unreachable;
    }
    rewrite::apply_subst(&mut g, &mut subst);
    Some(g)
}

/// `g`'s new blocks that only forward to an old block (licm preheaders): `(block, target)`.
fn forwarders(g: &SsaFunction, nf: usize) -> Vec<(BlockId, BlockId)> {
    (nf..g.blocks.len())
        .filter_map(|j| match &g.blocks[j].term {
            SsaTerm::Jump { target, args } if *args == g.blocks[j].params => Some((BlockId(j as u32), *target)),
            _ => None,
        })
        .collect()
}

fn retarget_all(f: &mut SsaFunction, from: BlockId, to: BlockId) {
    for b in &mut f.blocks {
        for i in &mut b.instrs {
            ir::instr_retarget(i, from, to);
        }
        ir::term_retarget(&mut b.term, from, to);
    }
}

/// licm / sink: `f` with the moved instructions taken out and placed at their `g` positions;
/// new blocks (licm preheaders) take params and terminator from `g`, and edges `g` redirects
/// to a new forwarding block are compared modulo that redirection (the validator infers it
/// from `BlockMap` = `NONE`).
fn check_moves(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let nf = f.blocks.len();
    if g.blocks.len() < nf || g.val_types.get(..f.val_types.len()) != Some(&f.val_types[..]) {
        return false;
    }
    let mut is_moved = vec![Vec::new(); nf];
    for (b, blk) in f.blocks.iter().enumerate() {
        is_moved[b] = vec![false; blk.instrs.len()];
    }
    let mut placed: Vec<Vec<Option<SsaInstr>>> = g.blocks.iter().map(|b| vec![None; b.instrs.len()]).collect();
    for m in &h.points.moved {
        let Some(i) = f.blocks.get(m.from_block as usize).and_then(|b| b.instrs.get(m.from_index as usize)) else {
            return false;
        };
        is_moved[m.from_block as usize][m.from_index as usize] = true;
        let Some(slot) = placed.get_mut(m.to_block as usize).and_then(|b| b.get_mut(m.to_index as usize)) else {
            return false;
        };
        *slot = Some(i.clone());
    }
    let mut out = f.clone();
    out.val_types = g.val_types.clone();
    for (b, slots) in placed.into_iter().enumerate() {
        let mut stay = if b < nf {
            f.blocks[b].instrs.iter().zip(&is_moved[b]).filter(|(_, m)| !**m).map(|(i, _)| i.clone()).collect::<Vec<_>>()
        } else {
            Vec::new()
        }
        .into_iter();
        let instrs: Option<Vec<SsaInstr>> = slots.into_iter().map(|s| s.or_else(|| stay.next())).collect();
        let Some(instrs) = instrs else { return false };
        if stay.next().is_some() {
            return false;
        }
        if b < nf {
            out.blocks[b].instrs = instrs;
        } else {
            let mut nb = g.blocks[b].clone();
            nb.instrs = instrs;
            out.blocks.push(nb);
        }
    }
    let mut gn = g.clone();
    for (ph, hd) in forwarders(g, nf) {
        retarget_all(&mut gn, ph, hd);
        retarget_all(&mut out, ph, hd);
    }
    out == gn
}

fn check_with(apply: fn(&SsaFunction, &Hints) -> Option<SsaFunction>, f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    apply(f, h).as_ref() == Some(g)
}

fn check_remove_unreachable(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    check_with(apply_remove_unreachable, f, h, g)
}

fn check_merges(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    check_with(apply_merges, f, h, g)
}

fn check_tco(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let hd = h.tco.first().map(|t| t.header);
    let mut out = f.clone();
    out.val_types = g.val_types.clone();
    let Some(entry) = g.blocks.first() else { return false };
    let moved = rewrite::prepend_entry(&mut out, entry.params.clone(), Vec::new(), entry.params.clone());
    if Some(moved) != hd {
        return false;
    }
    for (b, blk) in out.blocks.iter_mut().enumerate() {
        if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
            if *callee == f.id {
                let args = args.clone();
                if h.inserted.iter().any(|x| x.block as usize == b && x.index as usize == blk.instrs.len()) {
                    blk.instrs.push(SsaInstr::RedsCheck { cost: 1 });
                }
                blk.term = SsaTerm::Jump { target: BlockId(moved), args };
            }
        }
    }
    out == *g
}

fn check_bsm(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let mut out = f.clone();
    out.val_types = g.val_types.clone();
    let mut subst = rewrite::identity_subst(g.val_types.len());
    for e in &h.edge_hoists {
        let Some(SsaInstr::Prim { dsts, args, fail, .. }) =
            f.blocks.get(e.header as usize).and_then(|b| b.instrs.get(e.from_index as usize)).cloned()
        else {
            return false;
        };
        subst[dsts[0].0 as usize] = args[0];
        for &(p, _, nm) in &e.copies {
            let Some(blk) = out.blocks.get_mut(p as usize) else { return false };
            let a = match &mut blk.term {
                SsaTerm::Jump { args: ja, .. } => match ja.get_mut(e.param_index as usize) {
                    Some(x) => std::mem::replace(x, ValId(nm)),
                    None => return false,
                },
                _ => return false,
            };
            blk.instrs.push(SsaInstr::Prim { dsts: vec![ValId(nm)], op: PrimOp::BsStartMatch, args: vec![a], fail });
        }
    }
    // Remove the header starts (indices are `f`'s; copies are only appended at block ends).
    for e in &h.edge_hoists {
        let blk = &mut out.blocks[e.header as usize];
        let fl = f.blocks[e.header as usize].instrs.len();
        let tail: Vec<SsaInstr> = blk.instrs.split_off(fl);
        blk.instrs.remove(e.from_index as usize);
        blk.instrs.extend(tail);
    }
    rewrite::apply_subst(&mut out, &mut subst);
    out == *g
}

// ---------------------------------------------------------------------------------
// Instrumented pipeline.

/// Incremental-verification measurements per pass (`verify_incr` differential test).
#[derive(Default)]
struct VStat {
    pairs: u64,
    same_cfg: u64,
    mutants: u64,
    /// Mutants `verify_code` rejects.
    rejected: u64,
    /// Blocks of `f` and changed blocks, over all pairs.
    blocks: u64,
    changed: u64,
    /// Nanoseconds: `verify_code(f)`, `verify_code_base(f)`, `verify_code(g)`, `verify_code_after`.
    t_vf: u128,
    t_base: u128,
    t_full: u128,
    t_inc: u128,
}

/// One validation scenario of the chained-base estimate.
struct Chain {
    label: &'static str,
    steps: &'static [&'static str],
    last: Option<SsaFunction>,
    before: u128,
    after: u128,
    hits: u64,
    misses: u64,
}

struct Ctx {
    chains: Vec<Chain>,
    tally: Vec<Cov>,
    module: String,
    /// `Some`: the replay feeds `verify_incr`'s differential test instead of the hint checks.
    vstats: Option<std::collections::BTreeMap<&'static str, VStat>>,
}

fn same_cfg(f: &SsaFunction, g: &SsaFunction) -> bool {
    f.blocks.len() == g.blocks.len()
        && f.blocks.iter().zip(&g.blocks).all(|(a, b)| {
            let mut sa = Vec::new();
            let mut sb = Vec::new();
            ir::term_succs(&a.term, &mut sa);
            ir::term_succs(&b.term, &mut sb);
            a.params == b.params && sa == sb
        })
}

impl Ctx {
    /// `verify_code_after(base(f), f, g', changed) == verify_code(g')` for `g` and its mutants,
    /// with timings of the real pair.
    fn vcheck(&mut self, name: &'static str, f: &SsaFunction, g: &SsaFunction) {
        let Some(vs) = self.vstats.as_mut() else { return };
        if f == g || verify_code(f) != VERIFY_OK {
            return;
        }
        let st = vs.entry(name).or_default();
        st.pairs += 1;
        if same_cfg(f, g) {
            st.same_cfg += 1;
        }
        let changed = changed_blocks(f, g);
        st.blocks += f.blocks.len() as u64;
        st.changed += changed.iter().filter(|c| **c).count() as u64;
        // Each timing is the minimum of `BEAMC_TIMING_REPS` runs (`min_time`).
        let (vf, t_vf) = min_time(|| verify_code(f));
        let (vb, t_base) = min_time(|| verify_code_base(f).0);
        let (full, t_full) = min_time(|| verify_code(g));
        let (_, base) = verify_code_base(f);
        assert_eq!(vb, vf);
        let mut base = base.expect("f verified");
        let (inc, t_inc) = min_time(|| verify_code_after(&mut base, f, g, &changed));
        st.t_vf += t_vf;
        st.t_base += t_base;
        st.t_full += t_full;
        st.t_inc += t_inc;
        let is_same = same_cfg(f, g);
        // Validation scenarios: the validated steps keep `g`'s base for the next validated step
        // of the same function (`verify_code_advance`); any other step that changes the function
        // breaks the chain (the next validated step verifies its input in full).
        for sc in &mut self.chains {
            if !sc.steps.contains(&name) {
                continue;
            }
            sc.before += t_vf + t_full;
            let hit = sc.last.as_ref().is_some_and(|l| l == f);
            if hit {
                sc.hits += 1;
            } else {
                sc.after += t_base;
                sc.misses += 1;
            }
            sc.after += if is_same { t_inc } else { t_full };
            sc.last = if full == VERIFY_OK { Some(g.clone()) } else { None };
        }
        assert_eq!(inc, full, "verify_code_after != verify_code in {} ({name})", self.module);
        // An advanced base is exactly `g`'s.
        let (_, b2) = verify_code_base(f);
        let mut adv = b2.expect("f verified");
        assert_eq!(verify_code_advance(&mut adv, f, g, &changed), full);
        if full == VERIFY_OK {
            let (_, fresh) = verify_code_base(g);
            assert!(adv.same_as(&fresh.expect("g verified")), "advanced base != verify_code_base(g) in {} ({name})", self.module);
        }
        for (k, m) in mutants(g, st.pairs.wrapping_mul(0x9e37_79b9_7f4a_7c15)).iter().enumerate() {
            st.mutants += 1;
            let c = changed_blocks(f, m);
            let got = no_panic_val(|| verify_code_after(&mut base, f, m, &c));
            let want = verify_code(m);
            if want != VERIFY_OK {
                st.rejected += 1;
            }
            assert_eq!(got, want, "mutant {k} of {} ({name}): incremental != full", self.module);
        }
    }

    /// Run `op` on `f`, feeding the pair to `vcheck` when measuring.
    fn vstep(&mut self, name: &'static str, f: &mut SsaFunction, op: impl FnOnce(&mut SsaFunction)) {
        if self.vstats.is_some() {
            let before = f.clone();
            op(f);
            self.vcheck(name, &before, f);
        } else {
            op(f);
        }
    }

    fn check(&mut self, pass: usize, f: &SsaFunction, g: &SsaFunction, derive: Derive, complete: Check) {
        if self.vstats.is_some() {
            self.vcheck(PASSES[pass], f, g);
            return;
        }
        let cov = &mut self.tally[pass];
        cov.calls += 1;
        if f == g {
            return;
        }
        cov.changed += 1;
        // Hints are untrusted input: deriving from a mismatched pair or a malformed output must
        // not panic.
        let _ = derive(g, f);
        for (k, m) in mutants(g, cov.changed.wrapping_mul(0x9e37_79b9_7f4a_7c15)).iter().enumerate() {
            no_panic(&format!("{} mutant {k} of {}", PASSES[pass], self.module), || derive(f, m));
        }
        let h = derive(f, g);
        for u in &h.unroll {
            eprintln!(
                "unroll group in {}: bs {} reductions {} resumes {}",
                self.module,
                u.bs_ctx_param != u32::MAX,
                u.reductions.len(),
                h.resumes.resumes.len()
            );
        }
        if !is_empty(&h) && complete(f, &h, g) {
            cov.complete += 1;
        } else if cov.misses.len() < 20 {
            cov.misses.push(format!("{} fun_atom {} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
        }
    }

    fn check_spec(&mut self, f: &SsaFunction, g: &SsaFunction, created: &[SsaFunction], first: u32) {
        if self.vstats.is_some() {
            self.vcheck("spec_loops", f, g);
            return;
        }
        let cov = &mut self.tally[7];
        cov.calls += 1;
        if created.is_empty() {
            assert_eq!(f, g, "spec_loops changed a function without creating a resume function");
            return;
        }
        cov.changed += 1;
        let _ = derive::derive_spec_loops(g, f, created, first);
        let _ = derive::derive_spec_loops(f, g, &created[..created.len() - 1], first);
        let seed = cov.changed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        for (k, m) in mutants(g, seed).iter().enumerate() {
            no_panic(&format!("spec_loops mutant {k} of {}", self.module), || derive::derive_spec_loops(f, m, created, first));
        }
        for (k, m) in mutants(&created[0], seed ^ 1).iter().enumerate() {
            let mut c = created.to_vec();
            c[0] = m.clone();
            no_panic(&format!("spec_loops resume-fn mutant {k} of {}", self.module), || derive::derive_spec_loops(f, g, &c, first));
        }
        for wrong in [0, first.wrapping_add(1), u32::MAX] {
            no_panic("spec_loops first_id", || derive::derive_spec_loops(f, g, created, wrong));
        }
        let h = derive::derive_spec_loops(f, g, created, first);
        if check_spec(f, g, created, &h) {
            cov.complete += 1;
        } else if cov.misses.len() < 20 {
            cov.misses.push(format!("{} fun_atom {} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
        }
    }

    fn cleanup(&mut self, f: &mut SsaFunction) {
        let a = f.clone();
        rewrite::remove_unreachable(f);
        self.check(0, &a, f, derive::derive_remove_unreachable, check_remove_unreachable);
        let b = f.clone();
        rewrite::merge_blocks(f);
        self.check(1, &b, f, derive::derive_merge_blocks, check_merges);
        let c = f.clone();
        rewrite::remove_unreachable(f);
        self.check(0, &c, f, derive::derive_remove_unreachable, check_remove_unreachable);
        self.vstep("dce", f, rewrite::dce);
        self.vstep("dce", f, rewrite::dce);
        self.vstep("schedule", f, |f| {
            rewrite::schedule_coalesce_adjacent_arith(f);
        });
    }
}

/// `optimize_program_with_stats` with every `rewrite::cleanup` instrumented. Asserts at the
/// end that the replay produced the same program as the real optimizer.
fn replay(ctx: &mut Ctx, prog: &SsaProgram, w: &beamc_core::witness::ProgramWitness) {
    let Ok(mut run) = opt::opt_begin(prog, w) else { return };
    if run.fell_back || run.empty {
        return;
    }
    // Step 4: fold_one.
    for i in 0..run.p.functions.len() {
        fold::fold_function(&mut run.p, i, &mut run.fx, true);
        ctx.cleanup(&mut run.p.functions[i]);
    }
    opt::opt_fold_done(&mut run);
    opt::opt_checkpoint(&mut run);
    // Steps 5-6.
    if !run.fell_back {
        opt::opt_inline(&mut run);
        for i in 0..run.p.functions.len() {
            let f0 = run.p.functions[i].clone();
            run.st.tco_loops += opt::tco::tco(&mut run.p, i, &mut run.fx);
            ctx.check(2, &f0, &run.p.functions[i], derive::derive_tco, check_tco);
            let f1 = run.p.functions[i].clone();
            let h = opt::bsm::hoist_starts(&mut run.p.functions[i], &mut run.fx, i);
            ctx.check(3, &f1, &run.p.functions[i], derive::derive_bsm_hoist, check_bsm);
            if h > 0 {
                run.st.bs_starts_hoisted += h;
                ctx.cleanup(&mut run.p.functions[i]);
            }
        }
        opt::opt_tco_done(&mut run);
    }
    opt::opt_checkpoint(&mut run);
    let w2 = w.clone();
    opt::opt_sroa_dualabi(&mut run, &w2);
    opt::opt_checkpoint(&mut run);
    opt::opt_prepare_rounds(&mut run);
    if opt::rounds_enabled(&run) {
        for round in 0..opt::SCALAR_ROUNDS {
            let mut i = 0;
            while i < run.p.functions.len() {
                scalar_pre(ctx, &mut run.p, &mut run.fx, i, &mut run.st);
                if round == 1 {
                    let f0 = run.p.functions[i].clone();
                    let n0 = run.p.functions.len();
                    let created = spec::spec_loops(&mut run.p, i, &mut run.fx, &run.no_spec);
                    ctx.check_spec(&f0, &run.p.functions[i], &run.p.functions[n0..], n0 as u32);
                    for &c in &created {
                        run.no_spec.insert(c);
                        let o = run.origin[i];
                        run.origin.push(o);
                    }
                    run.st.spec_loops += created.len() as u32;
                    if !created.is_empty() {
                        ctx.cleanup(&mut run.p.functions[i]);
                    }
                }
                scalar_post(ctx, &mut run.p, &mut run.fx, i, &mut run.st);
                i += 1;
            }
            opt::opt_end_round(&mut run, round);
        }
    }
    if !run.fell_back {
        for i in 0..run.p.functions.len() {
            let f = &mut run.p.functions[i];
            ctx.cleanup(f);
            // `rewrite::forward_single_pred_params`, split at the unroll step.
            forward_only(f);
            let f0 = f.clone();
            spec::unroll_counted(f);
            ctx.check(6, &f0, f, derive::derive_unroll, check_unroll);
            ctx.vstep("remat", f, |f| {
                rewrite::remat_consts(f);
            });
            ctx.cleanup(f);
        }
    }
    // Same program as the real optimizer (before the final flag sanitizing / validation).
    let (real, _) = opt::optimize_program_with_stats(prog, w).expect("optimizer");
    if !run.fell_back && real.functions.len() == run.p.functions.len() {
        for (a, b) in real.functions.iter().zip(&run.p.functions) {
            assert_eq!(a.blocks, b.blocks, "replay diverged from the optimizer in {}", ctx.module);
        }
    }
}

fn scalar_pre(ctx: &mut Ctx, p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    fx.reset_exec_one(p, i);
    let f0 = p.functions[i].clone();
    fold::canon_cmps(p, i, fx);
    fold::local_fixpoint(p, i, fx);
    fold::fold_function(p, i, fx, false);
    ctx.vcheck("fold", &f0, &p.functions[i]);
    ctx.cleanup(&mut p.functions[i]);
    let f1 = p.functions[i].clone();
    st.sroa_phis += sroa::sroa_phis(p, i, fx);
    ctx.vcheck("sroa_phis", &f1, &p.functions[i]);
    let f2 = p.functions[i].clone();
    st.unboxed += unbox::unbox(p, i, fx);
    ctx.vcheck("unbox", &f2, &p.functions[i]);
    ctx.cleanup(&mut p.functions[i]);
}

fn scalar_post(ctx: &mut Ctx, p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    let f0 = p.functions[i].clone();
    fold::peephole(p, i, fx);
    ctx.vcheck("peephole", &f0, &p.functions[i]);
    let f1 = p.functions[i].clone();
    st.gvn_removed += gvn::gvn(p, i);
    ctx.vcheck("gvn", &f1, &p.functions[i]);
    ctx.cleanup(&mut p.functions[i]);
    let f0 = p.functions[i].clone();
    st.licm_hoisted += licm::licm(p, i, fx);
    ctx.check(4, &f0, &p.functions[i], derive::derive_licm, check_moves);
    ctx.cleanup(&mut p.functions[i]);
    let f1 = p.functions[i].clone();
    st.boxes_sunk += sink::sink_boxes(&mut p.functions[i]);
    ctx.check(5, &f1, &p.functions[i], derive::derive_sink, check_moves);
}

/// Tracked `.beam` files (`git ls-files`), or every `.beam` under the tree outside `target/`
/// when it is not a git checkout (a synced copy).
fn corpus(root: &Path) -> Vec<PathBuf> {
    if let Ok(out) = std::process::Command::new("git").args(["ls-files", "*.beam"]).current_dir(root).output() {
        if out.status.success() && !out.stdout.is_empty() {
            return String::from_utf8(out.stdout).unwrap().lines().map(|l| root.join(l)).collect();
        }
    }
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            let name = e.file_name();
            if p.is_dir() {
                if name != "target" && name != ".git" && name != ".lake" {
                    stack.push(p);
                }
            } else if p.extension().is_some_and(|x| x == "beam") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

fn report(name: &str, c: &Cov) -> bool {
    let pct = if c.changed == 0 { 100.0 } else { 100.0 * c.complete as f64 / c.changed as f64 };
    eprintln!("{name}: calls {} changed {} complete {} ({pct:.2}%)", c.calls, c.changed, c.complete);
    for m in &c.misses {
        eprintln!("  miss: {m}");
    }
    c.complete == c.changed
}

#[test]
fn derived_hints_are_complete_on_the_repo_corpus() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let files = corpus(&root);
    assert!(files.len() >= 100, "corpus not found ({} files)", files.len());
    let mut ctx = Ctx { chains: Vec::new(), tally: (0..PASSES.len()).map(|_| Cov::default()).collect(), module: String::new(), vstats: None };
    let mut modules = 0;
    for path in &files {
        let Ok(bytes) = std::fs::read(path) else { continue };
        let Ok(m) = decode_module(&bytes) else { continue };
        let beam = BeamProgram { modules: vec![m] };
        let Ok(ssa) = lift_program(&beam) else { continue };
        let w = beamc_oracle::plan_program(&beam, &ssa);
        ctx.module = path.strip_prefix(&root).unwrap_or(path).display().to_string();
        replay(&mut ctx, &ssa, &w);
        modules += 1;
    }
    eprintln!("modules replayed: {modules} of {}", files.len());
    let mut ok = true;
    for (k, name) in PASSES.iter().enumerate() {
        ok &= report(name, &ctx.tally[k]);
        assert!(ctx.tally[k].changed > 0, "{name} never changed a function: the replay does not exercise it");
    }
    assert!(ok, "incomplete derived hints");
}

/// Programs to replay: every tracked `.beam` alone, or (`P4_W1_LIST`, a file of paths
/// relative to the repo root) one program of all the listed modules (the W1 bundle).
fn programs(root: &Path) -> Vec<(String, SsaProgram, beamc_core::witness::ProgramWitness)> {
    let mut out = Vec::new();
    if let Ok(list) = std::env::var("P4_W1_LIST") {
        let text = std::fs::read_to_string(&list).expect("W1 list");
        let mut modules = Vec::new();
        for l in text.split_whitespace() {
            let bytes = std::fs::read(root.join(l)).expect("W1 module");
            modules.push(decode_module(&bytes).expect("decode"));
        }
        let beam = BeamProgram { modules };
        let ssa = lift_program(&beam).expect("lift");
        let w = beamc_oracle::plan_program(&beam, &ssa);
        out.push(("W1".to_string(), ssa, w));
        return out;
    }
    for path in corpus(root) {
        let Ok(bytes) = std::fs::read(&path) else { continue };
        let Ok(m) = decode_module(&bytes) else { continue };
        let beam = BeamProgram { modules: vec![m] };
        let Ok(ssa) = lift_program(&beam) else { continue };
        let w = beamc_oracle::plan_program(&beam, &ssa);
        out.push((path.strip_prefix(root).unwrap_or(&path).display().to_string(), ssa, w));
    }
    out
}

/// `verify_incr`: on every changed function of every optimizer step of the replay (and on 8
/// mutants of each output), `verify_code_after(verify_code_base(f), f, g, changed)` returns
/// exactly `verify_code(g)`. Prints single-thread timings per step.
#[test]
fn incremental_verify_matches_full_verify_on_the_corpus() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let chain = |label, steps| Chain { label, steps, last: None, before: 0, after: 0, hits: 0, misses: 0 };
    let mut ctx = Ctx {
        chains: vec![
            chain("v0 (schedule + remat)", &["schedule", "remat"][..]),
            chain("B1 (+ gvn / dce / peephole / fold)", &["schedule", "remat", "gvn", "dce", "peephole", "fold"][..]),
        ],
        tally: (0..PASSES.len()).map(|_| Cov::default()).collect(),
        module: String::new(),
        vstats: Some(Default::default()),
    };
    let progs = programs(&root);
    assert!(!progs.is_empty());
    for (name, ssa, w) in &progs {
        ctx.module = name.clone();
        replay(&mut ctx, ssa, w);
    }
    let vs = ctx.vstats.take().unwrap();
    let us = |n: u128| n as f64 / 1000.0;
    let (mut a, mut b, mut c, mut d, mut pairs, mut same) = (0u128, 0u128, 0u128, 0u128, 0u64, 0u64);
    let (mut muts, mut rej) = (0u64, 0u64);
    eprintln!("step: pairs (same-CFG) mutants changed/blocks | verify_code(f) / base(f) / verify_code(g) / after (us)");
    for (k, st) in &vs {
        eprintln!(
            "{k}: {} ({}) {} {}/{} | {:.0} / {:.0} / {:.0} / {:.0}",
            st.pairs,
            st.same_cfg,
            st.mutants,
            st.changed,
            st.blocks,
            us(st.t_vf),
            us(st.t_base),
            us(st.t_full),
            us(st.t_inc)
        );
        a += st.t_vf;
        b += st.t_base;
        c += st.t_full;
        d += st.t_inc;
        pairs += st.pairs;
        same += st.same_cfg;
        muts += st.mutants;
        rej += st.rejected;
    }
    eprintln!(
        "TOTAL {} programs, {pairs} pairs ({same} same-CFG): verify_code(f) {:.0} us, base(f) {:.0} us, verify_code(g) {:.0} us, after {:.0} us (after/full {:.3}, base/verify_code(f) {:.3})",
        progs.len(),
        us(a),
        us(b),
        us(c),
        us(d),
        d as f64 / c as f64,
        b as f64 / a as f64
    );
    eprintln!("mutants {muts}, of which verify_code rejects {rej}: incremental == full on all");
    for sc in &ctx.chains {
        eprintln!(
            "CHAIN {}: verify f+g {:.0} us -> base/advance {:.0} us ({:.3}); chain hits {} misses {}",
            sc.label,
            us(sc.before),
            us(sc.after),
            sc.after as f64 / sc.before.max(1) as f64,
            sc.hits,
            sc.misses
        );
    }
    assert!(pairs > 0);
}
