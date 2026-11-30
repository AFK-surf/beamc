//! Speculative integer loop versioning with overflow deoptimisation.
//!
//! For an outermost natural loop `L` (header `H`, preheader `P`) whose body only contains
//! *replayable* instructions (no calls, sends, receives or effectful primitives), integer
//! loop state that static ranges cannot bound (e.g. an accumulator `Acc + I`) is carried as
//! raw `I64`:
//!  * `Term` `Add/Sub/Mul` (`overflow: None`) on speculated operands become `I64` ops with
//!    `overflow: Some(D)` (`jo` / `b.vs`), unless verified facts already exclude overflow;
//!  * loop-entry inputs that are not statically integers are checked once in `P`
//!    (`UnboxI64`, failure -> `P_fail`);
//!  * `D` and `P_fail` re-box the loop state *as of the start of the current iteration*
//!    and tail-call `g_H`, a generic `Term` clone of the region reachable from `H` whose
//!    entry receives `H`'s parameters plus every value from outside the region it uses.
//!
//! Correctness: shadows hold the exact integer values of their `Term` counterparts; an
//! `I64` op that does not overflow computes the exact Erlang result (`BoxI64` re-creates a
//! bignum if needed). On overflow the iteration is restarted in `g_H` from `H`: everything
//! the iteration executed so far is replayable (pure / deterministic, `RedsCheck` only
//! double-counts reductions), so the observable behaviour is unchanged. `g_H` keeps the
//! loop's `RedsCheck`s, so soft real-time is preserved on both versions.

use alloc::vec::Vec;
use crate::ssa::{BlockId, CallConv, FuncId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use crate::witness::ValFact;
use super::cfg::{self, DefSite};
use super::facts::{self, Facts};
use super::ir;
use super::rewrite;
use super::util::{BitSet, Stack};

pub const SPEC_MAX_REGION_INSTRS: usize = 512;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    No,
    Box(ValId),
    Const(i64),
    Arith(u8, ValId, ValId),
    Param,
    /// A `Term` defined in the body by any other instruction (e.g. a `bs_get` integer) whose
    /// verified fact is a fixnum range: shadowed by `UnboxI64` right after its definition.
    Fix,
}

fn replayable(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove => false,
        SsaInstr::Prim { op, fail, .. } => fail.is_none() && ir::is_pure_prim(op),
        _ => true,
    }
}

fn def_block(defs: &[DefSite], v: ValId) -> usize {
    let i = v.0 as usize;
    if i >= defs.len() {
        return usize::MAX;
    }
    match defs[i] {
        DefSite::Param { block, .. } | DefSite::Instr { block, .. } => block as usize,
        _ => usize::MAX,
    }
}

fn reach_from(g: &cfg::Cfg, h: usize, n: usize) -> BitSet {
    let mut r = BitSet::new(n);
    let mut st: Stack<u32> = Stack::new();
    r.insert(h);
    st.push(h as u32);
    while !st.is_empty() {
        let x = st.take() as usize;
        let mut k = 0;
        while k < g.succs[x].len() {
            let s = g.succs[x][k] as usize;
            if r.insert(s) {
                st.push(s as u32);
            }
            k += 1;
        }
    }
    r
}

fn arith_kind(i: &SsaInstr, tys: &[ValType]) -> Kind {
    match i {
        SsaInstr::Add { dst, lhs, rhs, overflow: None } if tys[dst.0 as usize] == ValType::Term => Kind::Arith(0, *lhs, *rhs),
        SsaInstr::Sub { dst, lhs, rhs, overflow: None } if tys[dst.0 as usize] == ValType::Term => Kind::Arith(1, *lhs, *rhs),
        SsaInstr::Mul { dst, lhs, rhs, overflow: None } if tys[dst.0 as usize] == ValType::Term => Kind::Arith(2, *lhs, *rhs),
        SsaInstr::BoxI64 { src, .. } => Kind::Box(*src),
        SsaInstr::ConstSmall { dst, val } if tys[dst.0 as usize] == ValType::Term => Kind::Const(*val),
        _ => Kind::No,
    }
}

/// Speculate the loops of function `fi`. Returns the ids of created resume functions.
pub fn spec_loops(p: &mut SsaProgram, fi: usize, fx: &mut Facts, no_spec: &BitSet) -> Vec<usize> {
    let mut created: Vec<usize> = Vec::new();
    if no_spec.contains(fi) || super::callgraph::is_nif_stub(&p.functions[fi]) {
        return created;
    }
    let g0 = cfg::build(&p.functions[fi]);
    let l0 = cfg::natural_loops(&p.functions[fi], &g0);
    let mut k = 0;
    while k < l0.headers.len() {
        if let Some(id) = spec_one(p, fi, fx, l0.headers[k] as usize) {
            created.push(id);
        }
        k += 1;
    }
    created
}

fn spec_one(p: &mut SsaProgram, fi: usize, fx: &mut Facts, h: usize) -> Option<usize> {
    if h == 0 {
        return None;
    }
    // Loop body + preheader (created first so the analysis sees the final CFG).
    let body = {
        let f = &p.functions[fi];
        let g = cfg::build(f);
        let loops = cfg::natural_loops(f, &g);
        let mut li = usize::MAX;
        let mut q = 0;
        while q < loops.headers.len() {
            if loops.headers[q] as usize == h {
                li = q;
            }
            q += 1;
        }
        if li == usize::MAX {
            return None;
        }
        loops.bodies[li].clone()
    };
    // Cheap pre-checks before touching the function.
    let mut all_replayable = true;
    {
        let f = &p.functions[fi];
        let mut b = 0;
        while b < f.blocks.len() && all_replayable {
            if body.contains(b) {
                let mut i = 0;
                while i < f.blocks[b].instrs.len() {
                    let ins = &f.blocks[b].instrs[i];
                    if !replayable(ins) && !bs_readonly(ins) && bs_mutated_ctx(ins).is_none() {
                        all_replayable = false;
                    }
                    i += 1;
                }
            }
            b += 1;
        }
    }
    if !all_replayable {
        return None;
    }
    let ph = super::licm::preheader(p, fi, fx, h, &body)?;
    let f = &p.functions[fi];
    let n = f.blocks.len();
    let g = cfg::build(f);
    let region = reach_from(&g, h, n);
    // Outermost: nothing reachable from H strictly dominates H.
    let mut b = 0;
    let mut instrs_in_region = 0usize;
    let mut nested = false;
    while b < n {
        if region.contains(b) {
            if b != h && g.dominates(b, h) {
                nested = true;
            }
            instrs_in_region += f.blocks[b].instrs.len() + 1;
        }
        b += 1;
    }
    if nested || instrs_in_region > SPEC_MAX_REGION_INSTRS || region.contains(ph) {
        return None;
    }
    let defs = cfg::def_sites(f);
    let edges = rewrite::in_edges(f);
    let nv = f.val_types.len();
    // Match contexts advanced by the body must be the same object on every iteration (a
    // header param passed back unchanged, or a value from outside the loop): the deopt path
    // rewinds them to their position at the start of the iteration before replaying it.
    let restore = match restorable_ctxs(f, &defs, &edges, &body, h) {
        Some(r) => r,
        None => return None,
    };
    // Candidate kinds for Term values defined in the loop body.
    let mut kind: Vec<Kind> = Vec::new();
    kind.resize(nv, Kind::No);
    b = 0;
    while b < n {
        if body.contains(b) {
            let blk = &f.blocks[b];
            let mut q = 0;
            while q < blk.params.len() {
                if f.val_types[blk.params[q].0 as usize] == ValType::Term
                    && !used_as_prim_operand(f, blk.params[q])
                {
                    kind[blk.params[q].0 as usize] = Kind::Param;
                }
                q += 1;
            }
            let mut i = 0;
            while i < blk.instrs.len() {
                let mut ds: Vec<ValId> = Vec::new();
                ir::instr_defs(&blk.instrs[i], &mut ds);
                if ds.len() == 1 {
                    let d = ds[0].0 as usize;
                    kind[d] = arith_kind(&blk.instrs[i], &f.val_types);
                    if kind[d] == Kind::No
                        && f.val_types[d] == ValType::Term
                        && facts::int_range(fx.val(fi, ds[0])).is_some()
                        && arith_operand_in_body(f, &body, ds[0])
                    {
                        kind[d] = Kind::Fix;
                    }
                }
                i += 1;
            }
        }
        b += 1;
    }
    let mut s = BitSet::new(nv);
    let mut v = 0;
    while v < nv {
        if kind[v] != Kind::No {
            s.insert(v);
        }
        v += 1;
    }
    let mut changed = true;
    while changed {
        changed = false;
        v = 0;
        while v < nv {
            if s.contains(v) {
                let keep = match kind[v] {
                    Kind::Arith(_, l, r) => ok_operand(f, &defs, &body, &s, l) && ok_operand(f, &defs, &body, &s, r),
                    Kind::Param => {
                        let (blk, idx) = match defs[v] {
                            DefSite::Param { block, idx } => (block as usize, idx as usize),
                            _ => (0, 0),
                        };
                        let es = &edges[blk];
                        let mut ok = !es.is_empty();
                        let mut e = 0;
                        while e < es.len() {
                            match rewrite::edge_arg(f, es[e].0, es[e].1, idx) {
                                Some(a) => {
                                    if !ok_operand(f, &defs, &body, &s, a) {
                                        ok = false;
                                    }
                                }
                                None => ok = false,
                            }
                            e += 1;
                        }
                        ok
                    }
                    _ => true,
                };
                if !keep {
                    s.clear_bit(v);
                    changed = true;
                }
            }
            v += 1;
        }
    }
    // Profitability: a speculated loop-carried header param and an unproven arith op.
    let mut has_param = false;
    let hp = f.blocks[h].params.clone();
    let mut q = 0;
    while q < hp.len() {
        if s.contains(hp[q].0 as usize) {
            has_param = true;
        }
        q += 1;
    }
    let mut has_unproven = false;
    v = 0;
    while v < nv {
        if s.contains(v) {
            if let Kind::Arith(op, l, r) = kind[v] {
                if !proven(fx, fi, op, l, r) {
                    has_unproven = true;
                }
            }
        }
        v += 1;
    }
    if !has_param || !has_unproven {
        return None;
    }
    // Outside inputs that need a dynamic check in P: Term values defined outside the body
    // (not Box/Const) used by speculated arith, as speculated-param entry args, or compared
    // against a speculated value inside the body.
    let mut checked = BitSet::new(nv);
    v = 0;
    while v < nv {
        if s.contains(v) {
            match kind[v] {
                Kind::Arith(_, l, r) => {
                    mark_input(f, &defs, &body, &mut checked, l);
                    mark_input(f, &defs, &body, &mut checked, r);
                }
                Kind::Param => {
                    if let DefSite::Param { block, idx } = defs[v] {
                        let es = &edges[block as usize];
                        let mut e = 0;
                        while e < es.len() {
                            if let Some(a) = rewrite::edge_arg(f, es[e].0, es[e].1, idx as usize) {
                                mark_input(f, &defs, &body, &mut checked, a);
                            }
                            e += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        v += 1;
    }
    b = 0;
    while b < n {
        if body.contains(b) {
            let mut i = 0;
            while i < f.blocks[b].instrs.len() {
                let (x, y) = match &f.blocks[b].instrs[i] {
                    SsaInstr::CmpLt { lhs, rhs, .. } | SsaInstr::CmpEq { lhs, rhs, .. } => (*lhs, *rhs),
                    SsaInstr::Prim { op: crate::ssa::PrimOp::Cmp(_), args, .. } if args.len() == 2 => (args[0], args[1]),
                    _ => (ValId(u32::MAX), ValId(u32::MAX)),
                };
                if x.0 != u32::MAX {
                    if s.contains(y.0 as usize) {
                        mark_input(f, &defs, &body, &mut checked, x);
                    }
                    if s.contains(x.0 as usize) {
                        mark_input(f, &defs, &body, &mut checked, y);
                    }
                }
                i += 1;
            }
        }
        b += 1;
    }
    // Values used inside the region but defined outside it (resume-function inputs).
    let mut outer = BitSet::new(nv);
    let mut uses: Vec<ValId> = Vec::new();
    b = 0;
    while b < n {
        if region.contains(b) {
            let blk = &f.blocks[b];
            let mut i = 0;
            while i < blk.instrs.len() {
                uses.clear();
                ir::instr_uses(&blk.instrs[i], &mut uses);
                mark_outer(&defs, &region, &mut outer, &uses);
                i += 1;
            }
            uses.clear();
            ir::term_uses(&blk.term, &mut uses);
            mark_outer(&defs, &region, &mut outer, &uses);
        }
        b += 1;
    }
    let mut outer_list: Vec<ValId> = Vec::new();
    v = 0;
    while v < nv {
        if outer.contains(v) {
            outer_list.push(ValId(v as u32));
        }
        v += 1;
    }
    // Entry args of H from the preheader.
    let entry_args: Vec<ValId> = match &f.blocks[ph].term {
        SsaTerm::Jump { target, args } => {
            if target.0 as usize == h {
                args.clone()
            } else {
                return None;
            }
        }
        _ => return None,
    };
    // Header params that are advanced match contexts travel to the resume function as their
    // remaining tail.
    let mut ctx_idx: Vec<usize> = Vec::new();
    q = 0;
    while q < f.blocks[h].params.len() {
        let pv = f.blocks[h].params[q];
        let mut r = 0;
        while r < restore.len() {
            if restore[r] == pv {
                ctx_idx.push(q);
            }
            r += 1;
        }
        q += 1;
    }
    let gid = build_resume(p, fi, fx, h, &region, &outer_list, &ctx_idx);
    // ---------------- Rewrite the fast version ----------------
    let f = &mut p.functions[fi];
    let mut shadow: Vec<ValId> = Vec::new();
    shadow.resize(nv, ValId(u32::MAX));
    v = 0;
    while v < nv {
        if s.contains(v) {
            shadow[v] = match kind[v] {
                Kind::Box(x) => x,
                _ => {
                    let fact = fx.val(fi, ValId(v as u32));
                    rewrite::new_val(f, fx, fi, ValType::I64, int_or_any(fact))
                }
            };
        }
        v += 1;
    }
    // Deopt and preheader-failure blocks.
    let d_blk = f.blocks.len() as u32;
    let pf_blk = d_blk + 1;
    {
        let mut di: Vec<SsaInstr> = Vec::new();
        let mut dargs: Vec<ValId> = Vec::with_capacity(hp.len() + outer_list.len());
        q = 0;
        while q < hp.len() {
            let hv = hp[q];
            if s.contains(hv.0 as usize) {
                let bx = rewrite::new_val(f, fx, fi, ValType::Term, ValFact::Any);
                di.push(SsaInstr::BoxI64 { dst: bx, src: shadow[hv.0 as usize] });
                dargs.push(bx);
            } else {
                dargs.push(hv);
            }
            q += 1;
        }
        append(&mut dargs, &outer_list);
        f.blocks.push(SsaBlock {
            id: BlockId(d_blk),
            params: Vec::new(),
            instrs: di,
            term: SsaTerm::TailCallDirect { callee: FuncId(gid as u32), args: dargs },
        });
        let mut pargs = entry_args.clone();
        append(&mut pargs, &outer_list);
        f.blocks.push(SsaBlock {
            id: BlockId(pf_blk),
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::TailCallDirect { callee: FuncId(gid as u32), args: pargs },
        });
    }
    // Preheader: checked inputs, constant / boxed outside shadows.
    let mut pairs: Vec<(ValId, ValId)> = Vec::new();
    v = 0;
    while v < nv {
        if checked.contains(v) {
            let fact = facts::meet(fx.val(fi, ValId(v as u32)), facts::FIX_RANGE);
            let so = rewrite::new_val(f, fx, fi, ValType::I64, fact);
            let ob = rewrite::new_val(f, fx, fi, ValType::Term, fact);
            f.blocks[ph].instrs.push(SsaInstr::UnboxI64 { dst: so, src: ValId(v as u32), fail: BlockId(pf_blk) });
            f.blocks[ph].instrs.push(SsaInstr::BoxI64 { dst: ob, src: so });
            shadow[v] = so;
            pairs.push((ValId(v as u32), ob));
        } else if !s.contains(v) && def_block(&defs, ValId(v as u32)) != usize::MAX && !body.contains(def_block(&defs, ValId(v as u32))) {
            // Outside Box / Const operands used by speculated code.
            if let DefSite::Instr { block, idx } = defs[v] {
                match arith_kind(&f.blocks[block as usize].instrs[idx as usize], &f.val_types) {
                    Kind::Box(x) => shadow[v] = x,
                    Kind::Const(c) => {
                        if used_by_spec(&kind, &s, &defs, &edges, f, ValId(v as u32)) {
                            let sc = rewrite::new_val(f, fx, fi, ValType::I64, ValFact::SmallInt { lo: c, hi: c });
                            f.blocks[ph].instrs.push(SsaInstr::ConstSmall { dst: sc, val: c });
                            shadow[v] = sc;
                        }
                    }
                    _ => {}
                }
            }
        }
        v += 1;
    }
    // Edge arguments into speculated params (body back edges and the preheader edge),
    // computed on the original arguments before any substitution.
    b = 0;
    while b < n {
        if body.contains(b) || b == ph {
            let mut arms: Vec<(u32, BlockId)> = Vec::new();
            ir::term_arms(&f.blocks[b].term, &mut arms);
            let mut ak = 0;
            while ak < arms.len() {
                let (arm, tb) = arms[ak];
                if body.contains(tb.0 as usize) {
                    let tps = f.blocks[tb.0 as usize].params.clone();
                    if let Some(args) = ir::arm_args_mut(&mut f.blocks[b].term, arm) {
                        let mut x = 0;
                        while x < args.len() && x < tps.len() {
                            if s.contains(tps[x].0 as usize) {
                                let sh = shadow[args[x].0 as usize];
                                if sh.0 != u32::MAX {
                                    args[x] = sh;
                                }
                            }
                            x += 1;
                        }
                    }
                }
                ak += 1;
            }
        }
        b += 1;
    }
    let mut in_subst = rewrite::identity_subst(f.val_types.len());
    let mut pk = 0;
    while pk < pairs.len() {
        in_subst[pairs[pk].0 .0 as usize] = pairs[pk].1;
        pk += 1;
    }
    // Body rewrite.
    b = 0;
    while b < n {
        if body.contains(b) {
            let old = core::mem::take(&mut f.blocks[b].instrs);
            let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 4);
            let ps = f.blocks[b].params.clone();
            let mut np: Vec<ValId> = Vec::with_capacity(ps.len());
            q = 0;
            while q < ps.len() {
                let pv = ps[q].0 as usize;
                if s.contains(pv) {
                    np.push(shadow[pv]);
                    out.push(SsaInstr::BoxI64 { dst: ps[q], src: shadow[pv] });
                } else {
                    np.push(ps[q]);
                }
                q += 1;
            }
            f.blocks[b].params = np;
            let mut i = 0;
            while i < old.len() {
                let mut ins = old[i].clone();
                ir::instr_subst_uses(&mut ins, &in_subst);
                let mut ds: Vec<ValId> = Vec::new();
                ir::instr_defs(&old[i], &mut ds);
                let mut handled = false;
                if ds.len() == 1 && s.contains(ds[0].0 as usize) {
                    let d = ds[0].0 as usize;
                    match kind[d] {
                        Kind::Fix => {
                            out.push(ins.clone());
                            out.push(SsaInstr::UnboxI64 { dst: shadow[d], src: ds[0], fail: BlockId(d_blk) });
                            handled = true;
                        }
                        Kind::Const(c) => {
                            out.push(ins.clone());
                            out.push(SsaInstr::ConstSmall { dst: shadow[d], val: c });
                            handled = true;
                        }
                        Kind::Arith(op, l, r) => {
                            let (sl, sr) = (shadow[l.0 as usize], shadow[r.0 as usize]);
                            let ovf = if proven(fx, fi, op, l, r) { None } else { Some(BlockId(d_blk)) };
                            out.push(if op == 0 {
                                SsaInstr::Add { dst: shadow[d], lhs: sl, rhs: sr, overflow: ovf }
                            } else if op == 1 {
                                SsaInstr::Sub { dst: shadow[d], lhs: sl, rhs: sr, overflow: ovf }
                            } else {
                                SsaInstr::Mul { dst: shadow[d], lhs: sl, rhs: sr, overflow: ovf }
                            });
                            out.push(SsaInstr::BoxI64 { dst: ds[0], src: shadow[d] });
                            handled = true;
                        }
                        _ => {}
                    }
                }
                if !handled {
                    out.push(ins);
                }
                i += 1;
            }
            f.blocks[b].instrs = out;
            ir::term_subst_uses(&mut f.blocks[b].term, &in_subst);
        }
        b += 1;
    }
    // Rewind advanced match contexts on deopt: positions read at the top of the header.
    q = 0;
    while q < restore.len() {
        let c = restore[q];
        let existing = header_position_read(f, h, c);
        let pos = if existing.0 != u32::MAX {
            existing
        } else {
            let pv = rewrite::new_val(f, fx, fi, ValType::Term, ValFact::Any);
            insert_position_read(f, h, c, pv);
            pv
        };
        f.blocks[d_blk as usize].instrs.push(SsaInstr::Prim {
            dsts: Vec::new(),
            op: PrimOp::BsSetPosition,
            args: alloc::vec![c, pos],
            fail: None,
        });
        q += 1;
    }
    // Contexts passed to the resume function as tails (after the rewind).
    q = 0;
    while q < ctx_idx.len() {
        let k = ctx_idx[q];
        let mut bi = 0;
        while bi < 2 {
            let blk = if bi == 0 { d_blk as usize } else { pf_blk as usize };
            let cur = match &f.blocks[blk].term {
                SsaTerm::TailCallDirect { args, .. } => args[k],
                _ => ValId(u32::MAX),
            };
            if cur.0 != u32::MAX {
                let t = rewrite::new_val(f, fx, fi, ValType::Term, ValFact::Any);
                f.blocks[blk].instrs.push(SsaInstr::Prim {
                    dsts: alloc::vec![t],
                    op: PrimOp::BsGetTail,
                    args: alloc::vec![cur],
                    fail: None,
                });
                if let SsaTerm::TailCallDirect { args, .. } = &mut f.blocks[blk].term {
                    args[k] = t;
                }
            }
            bi += 1;
        }
        q += 1;
    }
    Some(gid)
}

/// Is `v` an operand of a primitive other than a comparison (e.g. a match context)? Such
/// a param is not an integer worth carrying unboxed.
fn used_as_prim_operand(f: &SsaFunction, v: ValId) -> bool {
    let mut hit = false;
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            if let SsaInstr::Prim { op, args, .. } = &f.blocks[b].instrs[i] {
                let cmp = match op {
                    PrimOp::Cmp(_) => true,
                    _ => false,
                };
                if !cmp {
                    let mut k = 0;
                    while k < args.len() {
                        if args[k] == v {
                            hit = true;
                        }
                        k += 1;
                    }
                }
            }
            i += 1;
        }
        b += 1;
    }
    hit
}

/// Insert `pos = BsGetPosition(c)` at the top of header `h`, after its re-boxed params.
fn insert_position_read(f: &mut SsaFunction, h: usize, c: ValId, pos: ValId) {
    let old = core::mem::take(&mut f.blocks[h].instrs);
    let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len() + 1);
    let mut k = 0;
    let mut lead = true;
    while k < old.len() {
        let is_box = match old[k] {
            SsaInstr::BoxI64 { .. } => true,
            _ => false,
        };
        if lead && !is_box {
            ni.push(SsaInstr::Prim {
                dsts: alloc::vec![pos],
                op: PrimOp::BsGetPosition,
                args: alloc::vec![c],
                fail: None,
            });
            lead = false;
        }
        ni.push(old[k].clone());
        k += 1;
    }
    if lead {
        ni.push(SsaInstr::Prim {
            dsts: alloc::vec![pos],
            op: PrimOp::BsGetPosition,
            args: alloc::vec![c],
            fail: None,
        });
    }
    f.blocks[h].instrs = ni;
}

/// A `BsGetPosition(c)` of header `h` executed before anything in `h` can move `c`
/// (`ValId(u32::MAX)` when none).
fn header_position_read(f: &SsaFunction, h: usize, c: ValId) -> ValId {
    let mut found = ValId(u32::MAX);
    let mut clean = true;
    let mut k = 0;
    while k < f.blocks[h].instrs.len() {
        let ins = &f.blocks[h].instrs[k];
        if clean && found.0 == u32::MAX {
            if let SsaInstr::Prim { op: PrimOp::BsGetPosition, dsts, args, .. } = ins {
                if args.len() == 1 && args[0] == c && dsts.len() == 1 {
                    found = dsts[0];
                }
            }
        }
        let keeps = match ins {
            SsaInstr::Prim { .. } => bs_readonly(ins) || ir::is_pure(ins),
            SsaInstr::RedsCheck { .. } | SsaInstr::Line { .. } | SsaInstr::BoxI64 { .. } => true,
            other => ir::is_pure(other),
        };
        if !keeps {
            clean = false;
        }
        k += 1;
    }
    found
}

/// Binary-match primitives that read but never change a match context.
fn bs_readonly(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::Prim { op, fail: None, .. } => matches!(
            op,
            PrimOp::BsGetPosition
                | PrimOp::BsEnsureAtLeast { .. }
                | PrimOp::BsEnsureExactly { .. }
                | PrimOp::BsTestTail { .. }
                | PrimOp::BsTestUnit { .. }
        ),
        _ => false,
    }
}

/// The match context a `bs_get` / `bs_skip` (no failure edge) advances.
fn bs_mutated_ctx(i: &SsaInstr) -> Option<ValId> {
    match i {
        SsaInstr::Prim {
            op: PrimOp::BsGet { .. } | PrimOp::BsSkip { .. },
            args,
            fail: None,
            ..
        } => {
            if args.is_empty() {
                None
            } else {
                Some(args[0])
            }
        }
        _ => None,
    }
}

/// Contexts advanced in the loop body, each either defined outside the body or a header
/// param whose every back edge passes the param itself. `None` when some is neither.
fn restorable_ctxs(
    f: &SsaFunction,
    defs: &[DefSite],
    edges: &[Vec<(u32, u32)>],
    body: &BitSet,
    h: usize,
) -> Option<Vec<ValId>> {
    let mut out: Vec<ValId> = Vec::new();
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        if body.contains(b) {
            let mut i = 0;
            while i < f.blocks[b].instrs.len() {
                if let Some(c) = bs_mutated_ctx(&f.blocks[b].instrs[i]) {
                    let mut seen = false;
                    let mut k = 0;
                    while k < out.len() {
                        if out[k] == c {
                            seen = true;
                        }
                        k += 1;
                    }
                    if !seen {
                        let db = def_block(defs, c);
                        let good = if db == usize::MAX {
                            false
                        } else if !body.contains(db) {
                            true
                        } else {
                            match defs[c.0 as usize] {
                                DefSite::Param { block, idx } => {
                                    block as usize == h && self_carried(f, edges, body, h, idx as usize, c)
                                }
                                _ => false,
                            }
                        };
                        if good {
                            out.push(c);
                        } else {
                            ok = false;
                        }
                    }
                }
                i += 1;
            }
        }
        b += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

/// Does every back edge (from the loop body) into `h` pass `c` itself at position `idx`?
fn self_carried(f: &SsaFunction, edges: &[Vec<(u32, u32)>], body: &BitSet, h: usize, idx: usize, c: ValId) -> bool {
    let es = &edges[h];
    let mut ok = true;
    let mut e = 0;
    while e < es.len() {
        if body.contains(es[e].0 as usize) && rewrite::edge_arg(f, es[e].0, es[e].1, idx) != Some(c) {
            ok = false;
        }
        e += 1;
    }
    ok
}

/// Is `v` an operand of a `Term` `Add/Sub/Mul` in the loop body?
fn arith_operand_in_body(f: &SsaFunction, body: &BitSet, v: ValId) -> bool {
    let mut hit = false;
    let mut b = 0;
    while b < f.blocks.len() {
        if body.contains(b) {
            let mut i = 0;
            while i < f.blocks[b].instrs.len() {
                if let Kind::Arith(_, l, r) = arith_kind(&f.blocks[b].instrs[i], &f.val_types) {
                    if l == v || r == v {
                        hit = true;
                    }
                }
                i += 1;
            }
        }
        b += 1;
    }
    hit
}

fn used_by_spec(kind: &[Kind], s: &BitSet, defs: &[DefSite], edges: &[Vec<(u32, u32)>], f: &SsaFunction, v: ValId) -> bool {
    let mut used = false;
    let mut x = 0;
    while x < kind.len() {
        if s.contains(x) {
            match kind[x] {
                Kind::Arith(_, l, r) => {
                    if l == v || r == v {
                        used = true;
                    }
                }
                Kind::Param => {
                    if let DefSite::Param { block, idx } = defs[x] {
                        let es = &edges[block as usize];
                        let mut e = 0;
                        while e < es.len() {
                            if rewrite::edge_arg(f, es[e].0, es[e].1, idx as usize) == Some(v) {
                                used = true;
                            }
                            e += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        x += 1;
    }
    used
}

fn append(dst: &mut Vec<ValId>, src: &[ValId]) {
    let mut k = 0;
    while k < src.len() {
        dst.push(src[k]);
        k += 1;
    }
}

fn int_or_any(f: ValFact) -> ValFact {
    if facts::int_range(f).is_some() {
        f
    } else {
        ValFact::Any
    }
}

fn proven(fx: &Facts, fi: usize, op: u8, l: ValId, r: ValId) -> bool {
    match (facts::int_range(fx.val(fi, l)), facts::int_range(fx.val(fi, r))) {
        (Some(a), Some(b)) => facts::arith_interval(op, a, b).is_some(),
        _ => false,
    }
}

/// Speculated value, or a `Term` value defined outside the loop body.
fn ok_operand(f: &SsaFunction, defs: &[DefSite], body: &BitSet, s: &BitSet, v: ValId) -> bool {
    let i = v.0 as usize;
    if s.contains(i) {
        return true;
    }
    let db = def_block(defs, v);
    db != usize::MAX && !body.contains(db) && f.val_types[i] == ValType::Term
}

fn mark_input(f: &SsaFunction, defs: &[DefSite], body: &BitSet, checked: &mut BitSet, v: ValId) {
    let db = def_block(defs, v);
    if db == usize::MAX || body.contains(db) || f.val_types[v.0 as usize] != ValType::Term {
        return;
    }
    let free = match defs[v.0 as usize] {
        DefSite::Instr { block, idx } => matches!(
            arith_kind(&f.blocks[block as usize].instrs[idx as usize], &f.val_types),
            Kind::Box(_) | Kind::Const(_)
        ),
        _ => false,
    };
    if !free {
        checked.insert(v.0 as usize);
    }
}

fn mark_outer(defs: &[DefSite], region: &BitSet, outer: &mut BitSet, uses: &[ValId]) {
    let mut k = 0;
    while k < uses.len() {
        let db = def_block(defs, uses[k]);
        if db != usize::MAX && !region.contains(db) {
            outer.insert(uses[k].0 as usize);
        }
        k += 1;
    }
}

/// Generic resume function: entry `(H params', outer values)` -> clone of the region.
fn build_resume(
    p: &mut SsaProgram,
    fi: usize,
    fx: &mut Facts,
    h: usize,
    region: &BitSet,
    outer: &[ValId],
    ctx_params: &[usize],
) -> usize {
    let f = &p.functions[fi];
    let n = f.blocks.len();
    let gid = p.functions.len();
    let mut map: Vec<u32> = Vec::new();
    map.resize(n, 0);
    let mut next: u32 = 1;
    let mut b = 0;
    while b < n {
        if region.contains(b) {
            map[b] = next;
            next += 1;
        }
        b += 1;
    }
    let mut val_types = f.val_types.clone();
    let mut vals = fx.vals[fi].clone();
    let hp = f.blocks[h].params.clone();
    let mut fresh: Vec<ValId> = Vec::with_capacity(hp.len());
    let mut q = 0;
    while q < hp.len() {
        fresh.push(ValId(val_types.len() as u32));
        val_types.push(f.val_types[hp[q].0 as usize]);
        vals.push(fx.val(fi, hp[q]));
        q += 1;
    }
    let mut params = fresh.clone();
    append(&mut params, outer);
    let mut ptypes: Vec<ValType> = Vec::with_capacity(params.len());
    q = 0;
    while q < params.len() {
        ptypes.push(val_types[params[q].0 as usize]);
        q += 1;
    }
    // Match contexts arrive as the remaining tail (a bitstring) and are started again here,
    // so no context crosses the function boundary (see the deopt block of `spec_one`).
    let mut entry: Vec<SsaInstr> = Vec::new();
    let mut jargs = fresh.clone();
    let unreach = next;
    q = 0;
    while q < ctx_params.len() {
        let k = ctx_params[q];
        let c2 = ValId(val_types.len() as u32);
        val_types.push(ValType::Term);
        vals.push(ValFact::Any);
        entry.push(SsaInstr::Prim {
            dsts: alloc::vec![c2],
            op: PrimOp::BsStartMatch,
            args: alloc::vec![fresh[k]],
            fail: Some(BlockId(unreach)),
        });
        jargs[k] = c2;
        q += 1;
    }
    let mut blocks: Vec<SsaBlock> = Vec::with_capacity(next as usize + 1);
    blocks.push(SsaBlock {
        id: BlockId(0),
        params: params.clone(),
        instrs: entry,
        term: SsaTerm::Jump { target: BlockId(map[h]), args: jargs },
    });
    b = 0;
    while b < n {
        if region.contains(b) {
            let mut blk = f.blocks[b].clone();
            blk.id = BlockId(map[b]);
            let mut i = 0;
            while i < blk.instrs.len() {
                ir::instr_remap_blocks(&mut blk.instrs[i], &map);
                i += 1;
            }
            ir::term_remap_blocks(&mut blk.term, &map);
            blocks.push(blk);
        }
        b += 1;
    }
    if !ctx_params.is_empty() {
        blocks.push(SsaBlock {
            id: BlockId(unreach),
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::Unreachable,
        });
    }
    let nf = SsaFunction {
        id: FuncId(gid as u32),
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: params.len() as u16,
        conv: CallConv::UnboxedWorker,
        param_types: ptypes,
        ret_types: f.ret_types.clone(),
        blocks,
        val_types,
    };
    let rets = fx.rets[fi].clone();
    p.functions.push(nf);
    fx.vals.push(vals);
    fx.rets.push(rets);
    fx.exec.push(BitSet::new(0));
    fx.reset_exec_one(p, gid);
    gid
}
