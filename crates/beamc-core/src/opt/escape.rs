//! Verified escape / uniqueness flags.
//!
//! * `StackAlloc`: a `MakeTuple` whose value is only *read* (`TupleGet`, comparisons) or
//!   passed to a verified non-escaping parameter of a direct, non-tail call.
//! * `MoveOnSend`: a `Send` whose message is a fresh tuple/cons tree used exactly once
//!   (by that `Send`), each inner node used exactly once (by its parent), all leaves
//!   immediates. Nothing else can reference the tree, so the runtime may move it.
//! * `InPlaceReuse { dead_src }`: verified (fresh, same arity, every other use of the
//!   source precedes the reuse in the same block); the IR has no reuse instruction yet,
//!   so accepted reuse sites are only counted (see PR notes for the proposed variant).
//! * `NoEscapeParam` summaries are checked as an inductive set (greatest fixpoint).

use super::cfg::{self, DefSite};
use super::facts::Facts;
use super::ir;
use crate::ssa::{SsaFunction, SsaInstr, SsaProgram, ValId};
use crate::witness::{EscapeKind, EscapeWitness, NoEscapeParam, ValFact};
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EscapeStats {
    pub stack_alloc: u32,
    pub move_on_send: u32,
    pub inplace_reuse_verified: u32,
    pub rejected: u32,
}

fn claim_holds(claims: &[NoEscapeParam], live: &[bool], f: u32, k: u32) -> bool {
    let mut found = false;
    let mut c = 0;
    while c < claims.len() {
        if live[c] && claims[c].func.0 == f && claims[c].param == k {
            found = true;
        }
        c += 1;
    }
    found
}

/// Per-function index of claim entries: `by_func[f] = [(param, claim_idx), …]`.
///
/// `verify_noescape` builds this once and threads it through the inductive fixpoint so
/// `claim_holds_idx` runs in O(claims per f) instead of O(claims). Flagged by Neon as the
/// top `O(F^3)` hotspot in `opt/escape.rs:27-36, 94-120`.
pub type ClaimIndex = alloc::vec::Vec<alloc::vec::Vec<(u32, u32)>>;

/// Claim index covering every claim (`nf` at least the program's function count and past
/// every claimed function), so `claim_holds_idx` agrees with `claim_holds` for any callee.
pub fn full_claim_index(claims: &[NoEscapeParam], nf: usize) -> ClaimIndex {
    let mut n = nf;
    let mut c = 0;
    while c < claims.len() {
        let fi = claims[c].func.0 as usize;
        if fi >= n {
            n = fi + 1;
        }
        c += 1;
    }
    build_claim_index(claims, n)
}

/// Build the per-function claim index. `claim_at(claims, nf)[f][i] = (param, claim_idx)`.
pub fn build_claim_index(claims: &[NoEscapeParam], nf: usize) -> ClaimIndex {
    let mut idx: ClaimIndex = alloc::vec::Vec::new();
    idx.resize(nf, alloc::vec::Vec::new());
    let mut c = 0;
    while c < claims.len() {
        let fi = claims[c].func.0 as usize;
        if fi < nf {
            idx[fi].push((claims[c].param, c as u32));
        }
        c += 1;
    }
    idx
}

fn claim_holds_idx(idx: &ClaimIndex, live: &[bool], f: u32, k: u32) -> bool {
    let fi = f as usize;
    if fi >= idx.len() {
        return false;
    }
    let bucket = &idx[fi];
    let mut j = 0;
    let mut found = false;
    while j < bucket.len() {
        let (param, cid) = bucket[j];
        if param == k && live[cid as usize] {
            found = true;
        }
        j += 1;
    }
    found
}

/// Are all uses of `v` in `f` read-only (or passes into verified no-escape params)?
///
/// Slow public shim: builds a one-off claim index per call. Hot paths (`verify_noescape`
/// and `apply`) must call `read_only_uses_idx` with a pre-built index.
pub fn read_only_uses(f: &SsaFunction, v: ValId, claims: &[NoEscapeParam], live: &[bool]) -> bool {
    // The claim index we need is sized by the program's function count; here we only
    // know the current function, so use the slow O(claims) `claim_holds` directly.
    read_only_uses_slow(f, v, claims, live)
}

fn read_only_uses_slow(
    f: &SsaFunction,
    v: ValId,
    claims: &[NoEscapeParam],
    live: &[bool],
) -> bool {
    let mut ok = true;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            match &blk.instrs[i] {
                SsaInstr::TupleGet { .. } | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. } => {}
                SsaInstr::CallDirect { callee, args, .. } => {
                    let mut k = 0;
                    while k < args.len() {
                        if args[k] == v && !claim_holds(claims, live, callee.0, k as u32) {
                            ok = false;
                        }
                        k += 1;
                    }
                }
                other => {
                    uses.clear();
                    ir::instr_uses(other, &mut uses);
                    if has(&uses, v) {
                        ok = false;
                    }
                }
            }
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        if has(&uses, v) {
            ok = false;
        }
        b += 1;
    }
    ok
}

/// `read_only_uses` with a pre-built per-function claim index; `claim_holds_idx` is O(1)
/// amortized (bucket size = claims on one function, typically 2-3).
pub fn read_only_uses_idx(
    f: &SsaFunction,
    v: ValId,
    idx: &ClaimIndex,
    live: &[bool],
) -> bool {
    let mut ok = true;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            match &blk.instrs[i] {
                SsaInstr::TupleGet { .. } | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. } => {}
                SsaInstr::CallDirect { callee, args, .. } => {
                    let mut k = 0;
                    while k < args.len() {
                        if args[k] == v && !claim_holds_idx(idx, live, callee.0, k as u32) {
                            ok = false;
                        }
                        k += 1;
                    }
                }
                other => {
                    uses.clear();
                    ir::instr_uses(other, &mut uses);
                    if has(&uses, v) {
                        ok = false;
                    }
                }
            }
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        if has(&uses, v) {
            ok = false;
        }
        b += 1;
    }
    ok
}

fn has(v: &[ValId], x: ValId) -> bool {
    let mut k = 0;
    let mut f = false;
    while k < v.len() {
        if v[k] == x {
            f = true;
        }
        k += 1;
    }
    f
}

/// Greatest fixpoint of the claimed no-escape parameter set.
pub fn verify_noescape(p: &SsaProgram, claims: &[NoEscapeParam]) -> Vec<bool> {
    NoescapeRun::new(p, claims).finish(p, claims)
}

/// `verify_noescape` as a worklist a driver can feed (Track 11B-2): the check of a claim
/// (`read_only_uses_idx` of its parameter) reads only the liveness of the claims on the
/// direct callees of its function, so a driver may check every claim concurrently against
/// the initial liveness (`check`) and hand the results to `step`, which uses one only while
/// no claim on a direct callee of that function has been dropped since (else it checks the
/// claim itself). The result is that of the sequential worklist whatever is handed in.
pub struct NoescapeRun {
    live: Vec<bool>,
    idx: ClaimIndex,
    callers_of_fn: Vec<Vec<u32>>,
    queued: Vec<bool>,
    work: Vec<u32>,
    head: usize,
    tail: usize,
    /// Functions some claim of whose direct callees was dropped.
    dirty: Vec<bool>,
}

/// The result of checking one claim under the initial liveness (only `NoescapeRun::check`
/// makes them).
pub struct ClaimCheck {
    cid: u32,
    ok: bool,
}

/// The `CallDirect` callees of one function, in code order (only `call_targets` makes
/// them).
pub struct CallTargets {
    fi: u32,
    list: Vec<u32>,
}

/// `CallTargets` of function `fi` (reads that function only).
pub fn call_targets(p: &SsaProgram, fi: usize) -> CallTargets {
    let g = &p.functions[fi];
    let mut list: Vec<u32> = Vec::new();
    let mut b = 0;
    while b < g.blocks.len() {
        let blk = &g.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            if let SsaInstr::CallDirect { callee, .. } = &blk.instrs[i] {
                list.push(callee.0);
            }
            i += 1;
        }
        b += 1;
    }
    CallTargets {
        fi: fi as u32,
        list,
    }
}

impl NoescapeRun {
    pub fn new(p: &SsaProgram, claims: &[NoEscapeParam]) -> NoescapeRun {
        let nf = p.functions.len();
        let mut calls: Vec<CallTargets> = Vec::with_capacity(nf);
        let mut fi = 0;
        while fi < nf {
            calls.push(call_targets(p, fi));
            fi += 1;
        }
        NoescapeRun::with_calls(p, claims, calls)
    }

    /// `new` given `calls[i] = call_targets(p, i)` (an entry for another function is
    /// recomputed).
    pub fn with_calls(p: &SsaProgram, claims: &[NoEscapeParam], calls: Vec<CallTargets>) -> NoescapeRun {
        let mut live: Vec<bool> = Vec::new();
        let mut c = 0;
        while c < claims.len() {
            let fi = claims[c].func.0 as usize;
            live.push(
                fi < p.functions.len()
                    && !p.functions[fi].blocks.is_empty()
                    && (claims[c].param as usize) < p.functions[fi].blocks[0].params.len(),
            );
            c += 1;
        }
        // Index + reverse index drive the inductive fixpoint in near-linear time:
        //   * `idx[fi]`: the claims attached to each function `fi` (O(1) `claim_holds_idx`);
        //   * `callers_of[fi]`: every claim whose owner function directly `CallDirect`s `fi`,
        //     i.e. every claim whose liveness must be re-checked when `fi` drops a claim.
        // The outer worklist only re-checks claims whose callee set shrank, replacing the
        // O(claims^2 × func_size) all-rounds sweep Neon flagged (`opt/escape.rs:27-36,94-120`).
        let nf = p.functions.len();
        let idx = build_claim_index(claims, nf);
        let callers_of_fn = callers_from_targets(p, calls);
        let mut queued: Vec<bool> = Vec::new();
        queued.resize(claims.len(), true);
        let mut work: Vec<u32> = Vec::new();
        work.resize(claims.len(), 0);
        let mut tail: usize = 0;
        c = 0;
        while c < claims.len() {
            work[tail] = c as u32;
            tail += 1;
            c += 1;
        }
        let mut dirty: Vec<bool> = Vec::new();
        dirty.resize(nf, false);
        NoescapeRun {
            live,
            idx,
            callers_of_fn,
            queued,
            work,
            head: 0,
            tail,
            dirty,
        }
    }

    /// Check claim `cid` under the initial liveness (reads the run only).
    pub fn check(&self, p: &SsaProgram, claims: &[NoEscapeParam], cid: usize) -> ClaimCheck {
        let mut ok = false;
        if cid < claims.len() && cid < self.live.len() && self.live[cid] {
            let fi = claims[cid].func.0 as usize;
            if fi < p.functions.len() {
                let f = &p.functions[fi];
                let pv = f.blocks[0].params[claims[cid].param as usize];
                ok = read_only_uses_idx(f, pv, &self.idx, &self.live);
            }
        }
        ClaimCheck { cid: cid as u32, ok }
    }

    /// One worklist step (with `pre` when it is the check of that claim and still valid).
    /// `false` once the worklist is empty.
    pub fn step(&mut self, p: &SsaProgram, claims: &[NoEscapeParam], pre: Option<ClaimCheck>) -> bool {
        if self.head >= self.tail {
            return false;
        }
        let cid = self.work[self.head] as usize;
        self.head += 1;
        self.queued[cid] = false;
        if !self.live[cid] {
            return true;
        }
        let fi = claims[cid].func.0 as usize;
        if fi >= p.functions.len() {
            self.live[cid] = false;
            return true;
        }
        let ok = match pre {
            Some(c) if c.cid as usize == cid && !self.dirty[fi] => c.ok,
            _ => {
                let f = &p.functions[fi];
                let pv = f.blocks[0].params[claims[cid].param as usize];
                read_only_uses_idx(f, pv, &self.idx, &self.live)
            }
        };
        if !ok {
            self.live[cid] = false;
            // Re-enqueue every claim owned by a function that calls `fi` directly: the
            // claim at that caller may have relied on `fi` holding its own parameters
            // non-escaping, so we must re-check it under the shrunken `live`.
            let cs: &[u32] = if fi < self.callers_of_fn.len() {
                &self.callers_of_fn[fi]
            } else {
                &[]
            };
            let mut j = 0;
            while j < cs.len() {
                let caller_fi = cs[j] as usize;
                if caller_fi < self.dirty.len() {
                    self.dirty[caller_fi] = true;
                }
                if caller_fi < self.idx.len() {
                    let b = &self.idx[caller_fi];
                    let mut m = 0;
                    while m < b.len() {
                        let (_, oth) = b[m];
                        let o = oth as usize;
                        if self.live[o] && !self.queued[o] {
                            self.queued[o] = true;
                            if self.tail < self.work.len() {
                                self.work[self.tail] = oth;
                                self.tail += 1;
                            } else {
                                self.work.push(oth);
                                self.tail += 1;
                            }
                        }
                        m += 1;
                    }
                }
                j += 1;
            }
        }
        true
    }

    /// Run the worklist to the end: the live claims.
    pub fn finish(mut self, p: &SsaProgram, claims: &[NoEscapeParam]) -> Vec<bool> {
        let mut more = true;
        while more {
            more = self.step(p, claims, None);
        }
        self.live
    }
}

/// `callers_of_fn[fi]` = functions that CallDirect `fi` (deduplicated, in increasing
/// order). Drives the `verify_noescape` worklist: dropping a claim on `fi` only requires
/// re-checking claims whose owning function actually calls `fi`.
fn callers_from_targets(p: &SsaProgram, calls: Vec<CallTargets>) -> Vec<Vec<u32>> {
    let nf = p.functions.len();
    let mut out: Vec<Vec<u32>> = Vec::new();
    out.resize(nf, Vec::new());
    let mut gi = 0;
    while gi < nf {
        let own;
        let list: &[u32] = if gi < calls.len() && calls[gi].fi as usize == gi {
            &calls[gi].list
        } else {
            own = call_targets(p, gi);
            &own.list
        };
        let mut k = 0;
        while k < list.len() {
            let c = list[k] as usize;
            if c < nf {
                let last = out[c].last().copied();
                if last != Some(gi as u32) {
                    out[c].push(gi as u32);
                }
            }
            k += 1;
        }
        gi += 1;
    }
    out
}

fn use_count(f: &SsaFunction, v: ValId) -> u32 {
    let mut n: u32 = 0;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            uses.clear();
            ir::instr_uses(&blk.instrs[i], &mut uses);
            let mut k = 0;
            while k < uses.len() {
                if uses[k] == v {
                    n += 1;
                }
                k += 1;
            }
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        let mut k = 0;
        while k < uses.len() {
            if uses[k] == v {
                n += 1;
            }
            k += 1;
        }
        b += 1;
    }
    n
}

fn is_immediate(f: &SsaFunction, defs: &[DefSite], fx: &Facts, fi: usize, v: ValId) -> bool {
    match fx.val(fi, v) {
        ValFact::SmallInt { .. } | ValFact::Atom { .. } | ValFact::Boolean | ValFact::Nil => true,
        _ => match defs[v.0 as usize] {
            DefSite::Instr { block, idx } => matches!(
                f.blocks[block as usize].instrs[idx as usize],
                SsaInstr::ConstSmall { .. }
                    | SsaInstr::ConstAtom { .. }
                    | SsaInstr::ConstNil { .. }
            ),
            _ => false,
        },
    }
}

/// Is `msg` the root of a unique, fresh, immediates-only tree (used once by its Send)?
pub fn unique_tree(f: &SsaFunction, defs: &[DefSite], fx: &Facts, fi: usize, msg: ValId) -> bool {
    let mut work: Vec<ValId> = alloc::vec![msg];
    let mut cur = 0;
    let mut ok = true;
    while ok && cur < work.len() && cur <= f.val_types.len() {
        let v = work[cur];
        cur += 1;
        if use_count(f, v) != 1 {
            ok = false;
        } else {
            match defs[v.0 as usize] {
                DefSite::Instr { block, idx } => {
                    match &f.blocks[block as usize].instrs[idx as usize] {
                        SsaInstr::MakeTuple {
                            elems,
                            stack_alloc: false,
                            ..
                        } => {
                            let mut k = 0;
                            while k < elems.len() {
                                if !is_immediate(f, defs, fx, fi, elems[k]) {
                                    work.push(elems[k]);
                                }
                                k += 1;
                            }
                        }
                        SsaInstr::MakeCons { head, tail, .. } => {
                            if !is_immediate(f, defs, fx, fi, *head) {
                                work.push(*head);
                            }
                            if !is_immediate(f, defs, fx, fi, *tail) {
                                work.push(*tail);
                            }
                        }
                        _ => ok = false,
                    }
                }
                _ => ok = false,
            }
        }
    }
    ok && cur == work.len()
}

/// Verify the in-place reuse of `dead_src` by the `MakeTuple` defining `val`.
pub fn reuse_ok(f: &SsaFunction, defs: &[DefSite], val: ValId, dead_src: ValId) -> bool {
    if val == dead_src || val.0 as usize >= defs.len() || dead_src.0 as usize >= defs.len() {
        return false;
    }
    let (rb, ri, arity) = match defs[val.0 as usize] {
        DefSite::Instr { block, idx } => match &f.blocks[block as usize].instrs[idx as usize] {
            SsaInstr::MakeTuple {
                elems,
                stack_alloc: false,
                ..
            } => {
                if has(elems, dead_src) {
                    return false;
                }
                (block, idx, elems.len())
            }
            _ => return false,
        },
        _ => return false,
    };
    let src_ok = match defs[dead_src.0 as usize] {
        DefSite::Instr { block, idx } => match &f.blocks[block as usize].instrs[idx as usize] {
            SsaInstr::MakeTuple {
                elems,
                stack_alloc: false,
                ..
            } => elems.len() == arity && block == rb && idx < ri,
            _ => false,
        },
        _ => false,
    };
    if !src_ok {
        return false;
    }
    // Every use of dead_src: a read in block rb strictly before the reuse.
    let mut ok = true;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            uses.clear();
            ir::instr_uses(&blk.instrs[i], &mut uses);
            if has(&uses, dead_src) {
                let read = matches!(
                    blk.instrs[i],
                    SsaInstr::TupleGet { .. } | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. }
                );
                if !(read && b as u32 == rb && (i as u32) < ri) {
                    ok = false;
                }
            }
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        if has(&uses, dead_src) {
            ok = false;
        }
        b += 1;
    }
    ok
}

/// Validate and apply escape witnesses on the (input-numbered) program.
pub fn apply(
    p: &mut SsaProgram,
    fx: &Facts,
    hints: &[EscapeWitness],
    claims: &[NoEscapeParam],
) -> EscapeStats {
    let live = verify_noescape(p, claims);
    apply_with_live(p, fx, hints, claims, &live)
}

/// `apply` given `live = verify_noescape(p, claims)`.
pub fn apply_with_live(
    p: &mut SsaProgram,
    fx: &Facts,
    hints: &[EscapeWitness],
    claims: &[NoEscapeParam],
    live: &[bool],
) -> EscapeStats {
    let cidx = full_claim_index(claims, p.functions.len());
    let mut st = EscapeStats::default();
    let mut h = 0;
    while h < hints.len() {
        let w = &hints[h];
        let fi = w.func.0 as usize;
        let mut applied = false;
        if fi < p.functions.len() && (w.val.0 as usize) < p.functions[fi].val_types.len() {
            let defs = cfg::def_sites(&p.functions[fi]);
            match w.kind {
                EscapeKind::StackAlloc => {
                    if let DefSite::Instr { block, idx } = defs[w.val.0 as usize] {
                        let is_tuple = matches!(
                            p.functions[fi].blocks[block as usize].instrs[idx as usize],
                            SsaInstr::MakeTuple { .. }
                        );
                        if is_tuple && read_only_uses_idx(&p.functions[fi], w.val, &cidx, live) {
                            if let SsaInstr::MakeTuple { stack_alloc, .. } =
                                &mut p.functions[fi].blocks[block as usize].instrs[idx as usize]
                            {
                                *stack_alloc = true;
                            }
                            st.stack_alloc += 1;
                            applied = true;
                        }
                    }
                }
                EscapeKind::MoveOnSend => {
                    // `val` is the message; find its unique Send.
                    let f = &p.functions[fi];
                    let mut site: Option<(usize, usize)> = None;
                    let mut b = 0;
                    while b < f.blocks.len() {
                        let mut i = 0;
                        while i < f.blocks[b].instrs.len() {
                            if let SsaInstr::Send { pid, msg, .. } = &f.blocks[b].instrs[i] {
                                if *msg == w.val && *pid != w.val {
                                    site = Some((b, i));
                                }
                            }
                            i += 1;
                        }
                        b += 1;
                    }
                    if let Some((b, i)) = site {
                        if unique_tree(f, &defs, fx, fi, w.val) {
                            if let SsaInstr::Send { move_unique, .. } =
                                &mut p.functions[fi].blocks[b].instrs[i]
                            {
                                *move_unique = true;
                            }
                            st.move_on_send += 1;
                            applied = true;
                        }
                    }
                }
                EscapeKind::InPlaceReuse { dead_src } => {
                    if reuse_ok(&p.functions[fi], &defs, w.val, dead_src) {
                        st.inplace_reuse_verified += 1;
                        applied = true;
                    }
                }
            }
        }
        if !applied {
            st.rejected += 1;
        }
        h += 1;
    }
    st
}

/// Post-condition enforced after the whole pipeline: every `stack_alloc` tuple is still
/// only read and every `move_unique` send still sends a unique tree. Any flag a later
/// pass invalidated is cleared (clearing a flag is always semantics-preserving).
/// Returns the number of cleared flags.
pub fn sanitize_flags(p: &mut SsaProgram, fx: &Facts, claims: &[NoEscapeParam]) -> u32 {
    let live = verify_noescape(p, claims);
    let cidx = full_claim_index(claims, p.functions.len());
    let mut cleared: u32 = 0;
    let mut fi = 0;
    while fi < p.functions.len() {
        cleared += sanitize_function_flags(&mut p.functions[fi], fi, fx, &cidx, &live);
        fi += 1;
    }
    cleared
}

/// `sanitize_flags` for function `fi` alone, given `live = verify_noescape(p, claims)` and
/// `cidx = full_claim_index(claims, p.functions.len())` of the whole program
/// (function-local: the driver runs it on all cores, Track 9B).
pub fn sanitize_function_flags(
    f: &mut SsaFunction,
    fi: usize,
    fx: &Facts,
    cidx: &ClaimIndex,
    live: &[bool],
) -> u32 {
    let mut cleared: u32 = 0;
    let defs = cfg::def_sites(f);
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            let bad = match &f.blocks[b].instrs[i] {
                SsaInstr::MakeTuple {
                    dst,
                    stack_alloc: true,
                    ..
                } => !read_only_uses_idx(f, *dst, cidx, live),
                SsaInstr::Send {
                    pid,
                    msg,
                    move_unique: true,
                    ..
                } => *pid == *msg || !unique_tree(f, &defs, fx, fi, *msg),
                _ => false,
            };
            if bad {
                match &mut f.blocks[b].instrs[i] {
                    SsaInstr::MakeTuple { stack_alloc, .. } => *stack_alloc = false,
                    SsaInstr::Send { move_unique, .. } => *move_unique = false,
                    _ => {}
                }
                cleared += 1;
            }
            i += 1;
        }
        b += 1;
    }
    cleared
}
