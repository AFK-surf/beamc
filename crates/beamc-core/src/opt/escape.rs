//! Verified escape / uniqueness flags.
//!
//! * `StackAlloc`: a `MakeTuple` whose value is only *read* (`TupleGet`, comparisons) or
//!   passed to a verified non-escaping parameter of a direct, non-tail call.
//! * `MoveOnSend`: a `Send` whose message is a fresh tuple/cons tree used exactly once
//!   (by that `Send`), each inner node used exactly once (by its parent), all leaves
//!   immediates, and the message returned by `Send` is unused.
//! * `InPlaceReuse { dead_src }`: verified (fresh, same arity, every other use of the
//!   source precedes the reuse in the same block); the IR has no reuse instruction yet,
//!   so accepted reuse sites are only counted (see PR notes for the proposed variant).
//! * `NoEscapeParam` summaries are checked as an inductive set (greatest fixpoint).

use super::cfg::{self, DefSite};
use super::facts::Facts;
use super::ir;
use crate::ssa::{SsaBlock, SsaFunction, SsaInstr, SsaProgram, ValId};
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
    while idx.len() < nf {
        idx.push(Vec::new());
    }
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

fn direct_args_read_only(
    args: &[ValId],
    v: ValId,
    callee: u32,
    claims: &[NoEscapeParam],
    idx: &ClaimIndex,
    indexed: bool,
    live: &[bool],
) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < args.len() {
        if args[k] == v {
            let holds = if indexed {
                claim_holds_idx(idx, live, callee, k as u32)
            } else {
                claim_holds(claims, live, callee, k as u32)
            };
            ok &= holds;
        }
        k += 1;
    }
    ok
}

fn read_only_instr(
    ins: &SsaInstr,
    v: ValId,
    claims: &[NoEscapeParam],
    idx: &ClaimIndex,
    indexed: bool,
    live: &[bool],
    mut uses: Vec<ValId>,
) -> (bool, Vec<ValId>) {
    match ins {
        SsaInstr::TupleGet { .. } | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. } => (true, uses),
        SsaInstr::CallDirect { callee, args, .. } => {
            (direct_args_read_only(args, v, callee.0, claims, idx, indexed, live), uses)
        }
        other => {
            uses.resize(0, ValId(0));
            ir::instr_uses(other, &mut uses);
            (!has(&uses, v), uses)
        }
    }
}

fn read_only_block(
    blk: &SsaBlock,
    v: ValId,
    claims: &[NoEscapeParam],
    idx: &ClaimIndex,
    indexed: bool,
    live: &[bool],
    mut uses: Vec<ValId>,
) -> (bool, Vec<ValId>) {
    let mut ok = true;
    let mut i = 0;
    while i < blk.instrs.len() {
        let (allowed, buffer) = read_only_instr(&blk.instrs[i], v, claims, idx, indexed, live, uses);
        ok &= allowed;
        uses = buffer;
        i += 1;
    }
    uses.resize(0, ValId(0));
    ir::term_uses(&blk.term, &mut uses);
    (ok & !has(&uses, v), uses)
}

fn read_only_uses_with(
    f: &SsaFunction,
    v: ValId,
    claims: &[NoEscapeParam],
    idx: &ClaimIndex,
    indexed: bool,
    live: &[bool],
) -> bool {
    let mut ok = true;
    let mut uses = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let (allowed, buffer) = read_only_block(&f.blocks[b], v, claims, idx, indexed, live, uses);
        ok &= allowed;
        uses = buffer;
        b += 1;
    }
    ok
}

/// Are all uses of `v` in `f` read-only (or passes into verified no-escape params)?
pub fn read_only_uses(f: &SsaFunction, v: ValId, claims: &[NoEscapeParam], live: &[bool]) -> bool {
    read_only_uses_with(f, v, claims, &Vec::new(), false, live)
}

/// `read_only_uses` with a pre-built per-function claim index.
pub fn read_only_uses_idx(
    f: &SsaFunction,
    v: ValId,
    idx: &ClaimIndex,
    live: &[bool],
) -> bool {
    read_only_uses_with(f, v, &[], idx, true, live)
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
        list = block_call_targets(&g.blocks[b], list);
        b += 1;
    }
    CallTargets {
        fi: fi as u32,
        list,
    }
}

fn block_call_targets(blk: &SsaBlock, mut list: Vec<u32>) -> Vec<u32> {
    let mut i = 0;
    while i < blk.instrs.len() {
        list = add_call_target(&blk.instrs[i], list);
        i += 1;
    }
    list
}

fn add_call_target(ins: &SsaInstr, mut list: Vec<u32>) -> Vec<u32> {
    if let SsaInstr::CallDirect { callee, .. } = ins {
        list.push(callee.0);
    }
    list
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
            self.recheck_callers(fi);
        }
        true
    }

    fn recheck_callers(&mut self, fi: usize) {
        if fi >= self.callers_of_fn.len() {
            return;
        }
        let mut j = 0;
        while j < self.callers_of_fn[fi].len() {
            let caller = self.callers_of_fn[fi][j] as usize;
            self.recheck_caller(caller);
            j += 1;
        }
    }

    fn recheck_caller(&mut self, caller: usize) {
        if caller < self.dirty.len() {
            self.dirty[caller] = true;
        }
        if caller >= self.idx.len() {
            return;
        }
        let mut k = 0;
        while k < self.idx[caller].len() {
            let (_, claim) = self.idx[caller][k];
            self.enqueue_live_claim(claim);
            k += 1;
        }
    }

    fn enqueue_live_claim(&mut self, claim: u32) {
        let cid = claim as usize;
        if !self.live[cid] || self.queued[cid] {
            return;
        }
        self.queued[cid] = true;
        if self.tail < self.work.len() {
            self.work[self.tail] = claim;
        } else {
            self.work.push(claim);
        }
        self.tail += 1;
    }

    /// Run the worklist to the end: the live claims.
    pub fn finish(mut self, p: &SsaProgram, claims: &[NoEscapeParam]) -> Vec<bool> {
        let mut more = true;
        while more {
            more = self.step(p, claims, None);
        }
        close_live_claims(p, claims, &self.idx, self.live)
    }
}

/// Recheck a surviving claim against the current set, clearing it if it no longer holds.
fn prune_live_claim(
    p: &SsaProgram,
    claims: &[NoEscapeParam],
    idx: &ClaimIndex,
    live: &mut [bool],
    c: usize,
) -> bool {
    if !live[c] {
        return false;
    }
    let claim = &claims[c];
    let fi = claim.func.0 as usize;
    let param = claim.param as usize;
    if fi < p.functions.len() {
        let f = &p.functions[fi];
        if !f.blocks.is_empty()
            && param < f.blocks[0].params.len()
            && read_only_uses_idx(f, f.blocks[0].params[param], idx, live)
        {
            return false;
        }
    }
    live[c] = false;
    true
}

fn prune_live_round(
    p: &SsaProgram,
    claims: &[NoEscapeParam],
    idx: &ClaimIndex,
    mut live: Vec<bool>,
) -> (bool, Vec<bool>) {
    let mut changed = false;
    let mut c = 0;
    while c < live.len() {
        changed |= prune_live_claim(p, claims, idx, &mut live, c);
        c += 1;
    }
    (changed, live)
}

/// Confirm the worklist result against itself. A correct worklist needs one scan.
/// A failed scan removes at least one live bit, so the fallback converges.
fn close_live_claims(
    p: &SsaProgram,
    claims: &[NoEscapeParam],
    idx: &ClaimIndex,
    mut live: Vec<bool>,
) -> Vec<bool> {
    let mut changed = true;
    while changed {
        (changed, live) = prune_live_round(p, claims, idx, live);
    }
    live
}

/// `callers_of_fn[fi]` = functions that CallDirect `fi` (deduplicated, in increasing
/// order). Drives the `verify_noescape` worklist: dropping a claim on `fi` only requires
/// re-checking claims whose owning function actually calls `fi`.
fn callers_from_targets(p: &SsaProgram, calls: Vec<CallTargets>) -> Vec<Vec<u32>> {
    let nf = p.functions.len();
    let mut out: Vec<Vec<u32>> = Vec::new();
    while out.len() < nf {
        out.push(Vec::new());
    }
    let mut gi = 0;
    while gi < nf {
        if gi < calls.len() && calls[gi].fi as usize == gi {
            add_callers(&mut out, &calls[gi].list, gi);
        } else {
            let own = call_targets(p, gi);
            add_callers(&mut out, &own.list, gi);
        }
        gi += 1;
    }
    out
}

fn add_callers(out: &mut [Vec<u32>], callees: &[u32], caller: usize) {
    let mut k = 0;
    while k < callees.len() {
        let callee = callees[k] as usize;
        if callee < out.len() {
            let n = out[callee].len();
            if n == 0 || out[callee][n - 1] != caller as u32 {
                out[callee].push(caller as u32);
            }
        }
        k += 1;
    }
}

fn count_uses(uses: &[ValId], v: ValId, mut n: u32) -> u32 {
    let mut k = 0;
    while k < uses.len() {
        if uses[k] == v {
            n += 1;
        }
        k += 1;
    }
    n
}

fn block_use_count(blk: &SsaBlock, v: ValId, mut n: u32, mut uses: Vec<ValId>) -> (u32, Vec<ValId>) {
    let mut i = 0;
    while i < blk.instrs.len() {
        uses.resize(0, ValId(0));
        ir::instr_uses(&blk.instrs[i], &mut uses);
        n = count_uses(&uses, v, n);
        i += 1;
    }
    uses.resize(0, ValId(0));
    ir::term_uses(&blk.term, &mut uses);
    (count_uses(&uses, v, n), uses)
}

fn use_count(f: &SsaFunction, v: ValId) -> u32 {
    let mut n = 0;
    let mut uses = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        (n, uses) = block_use_count(&f.blocks[b], v, n, uses);
        b += 1;
    }
    n
}

fn is_immediate(f: &SsaFunction, defs: &[DefSite], fx: &Facts, fi: usize, v: ValId) -> bool {
    match fx.val(fi, v) {
        ValFact::SmallInt { .. } | ValFact::Atom { .. } | ValFact::Boolean | ValFact::Nil => true,
        _ => match &defs[v.0 as usize] {
            DefSite::Instr { block, idx } => matches!(
                f.blocks[*block as usize].instrs[*idx as usize],
                SsaInstr::ConstSmall { .. }
                    | SsaInstr::ConstAtom { .. }
                    | SsaInstr::ConstNil { .. }
            ),
            _ => false,
        },
    }
}

fn send_result(ins: &SsaInstr, msg: ValId, previous: Option<ValId>) -> Option<ValId> {
    match ins {
        SsaInstr::Send { dst, msg: sent, .. } if *sent == msg => Some(*dst),
        _ => previous,
    }
}

fn block_send_result(blk: &SsaBlock, msg: ValId, mut result: Option<ValId>) -> Option<ValId> {
    let mut i = 0;
    while i < blk.instrs.len() {
        result = send_result(&blk.instrs[i], msg, result);
        i += 1;
    }
    result
}

/// A send returns its message, so its result must also be unused to transfer ownership.
fn unused_send_result(f: &SsaFunction, msg: ValId) -> bool {
    let mut result = None;
    let mut b = 0;
    while b < f.blocks.len() {
        result = block_send_result(&f.blocks[b], msg, result);
        b += 1;
    }
    match result {
        Some(dst) => use_count(f, dst) == 0,
        None => false,
    }
}

fn add_tree_child(
    f: &SsaFunction,
    defs: &[DefSite],
    fx: &Facts,
    fi: usize,
    child: ValId,
    work: &mut Vec<ValId>,
) {
    if !is_immediate(f, defs, fx, fi, child) {
        work.push(child);
    }
}

fn add_tree_children(
    f: &SsaFunction,
    defs: &[DefSite],
    fx: &Facts,
    fi: usize,
    v: ValId,
    work: &mut Vec<ValId>,
) -> bool {
    let DefSite::Instr { block, idx } = &defs[v.0 as usize] else {
        return false;
    };
    match &f.blocks[*block as usize].instrs[*idx as usize] {
        SsaInstr::MakeTuple { elems, stack_alloc: false, .. } => {
            let mut k = 0;
            while k < elems.len() {
                add_tree_child(f, defs, fx, fi, elems[k], work);
                k += 1;
            }
            true
        }
        SsaInstr::MakeCons { head, tail, .. } => {
            add_tree_child(f, defs, fx, fi, *head, work);
            add_tree_child(f, defs, fx, fi, *tail, work);
            true
        }
        _ => false,
    }
}

/// Is `msg` the root of a fresh, immediates-only tree consumed by a single send?
pub fn unique_tree(f: &SsaFunction, defs: &[DefSite], fx: &Facts, fi: usize, msg: ValId) -> bool {
    let mut work = Vec::new();
    work.push(msg);
    let mut cur = 0;
    let mut ok = true;
    while ok && cur < work.len() && cur <= f.val_types.len() {
        let v = work[cur];
        cur += 1;
        if use_count(f, v) != 1 {
            ok = false;
        } else {
            ok = add_tree_children(f, defs, fx, fi, v, &mut work);
        }
    }
    ok && cur == work.len() && unused_send_result(f, msg)
}

fn heap_tuple(
    f: &SsaFunction,
    site: &DefSite,
    forbidden_elem: Option<ValId>,
) -> Option<(u32, u32, usize)> {
    let DefSite::Instr { block, idx } = site else {
        return None;
    };
    match &f.blocks[*block as usize].instrs[*idx as usize] {
        SsaInstr::MakeTuple { elems, stack_alloc: false, .. } => {
            if let Some(v) = forbidden_elem {
                if has(elems, v) {
                    return None;
                }
            }
            Some((*block, *idx, elems.len()))
        }
        _ => None,
    }
}

fn reuse_use_allowed(
    ins: &SsaInstr,
    dead_src: ValId,
    b: usize,
    i: usize,
    rb: u32,
    ri: u32,
    mut uses: Vec<ValId>,
) -> (bool, Vec<ValId>) {
    uses.resize(0, ValId(0));
    ir::instr_uses(ins, &mut uses);
    if !has(&uses, dead_src) {
        return (true, uses);
    }
    if b as u32 != rb || i as u32 >= ri {
        return (false, uses);
    }
    let read = matches!(ins, SsaInstr::TupleGet { .. } | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. });
    (read, uses)
}

fn reuse_block(
    blk: &SsaBlock,
    dead_src: ValId,
    b: usize,
    rb: u32,
    ri: u32,
    mut uses: Vec<ValId>,
) -> (bool, Vec<ValId>) {
    let mut ok = true;
    let mut i = 0;
    while i < blk.instrs.len() {
        let (allowed, buffer) = reuse_use_allowed(&blk.instrs[i], dead_src, b, i, rb, ri, uses);
        ok &= allowed;
        uses = buffer;
        i += 1;
    }
    uses.resize(0, ValId(0));
    ir::term_uses(&blk.term, &mut uses);
    (ok & !has(&uses, dead_src), uses)
}

fn reuse_reads(f: &SsaFunction, dead_src: ValId, rb: u32, ri: u32) -> bool {
    // Every use of dead_src: a read in block rb strictly before the reuse.
    let mut ok = true;
    let mut uses = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let (allowed, buffer) = reuse_block(&f.blocks[b], dead_src, b, rb, ri, uses);
        ok &= allowed;
        uses = buffer;
        b += 1;
    }
    ok
}

/// Verify the in-place reuse of `dead_src` by the `MakeTuple` defining `val`.
pub fn reuse_ok(f: &SsaFunction, defs: &[DefSite], val: ValId, dead_src: ValId) -> bool {
    if val == dead_src || val.0 as usize >= defs.len() || dead_src.0 as usize >= defs.len() {
        return false;
    }
    let Some((rb, ri, arity)) = heap_tuple(f, &defs[val.0 as usize], Some(dead_src)) else {
        return false;
    };
    let Some((sb, si, src_arity)) = heap_tuple(f, &defs[dead_src.0 as usize], None) else {
        return false;
    };
    if src_arity != arity || sb != rb || si >= ri {
        return false;
    }
    reuse_reads(f, dead_src, rb, ri)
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

fn sends_message(ins: &SsaInstr, val: ValId) -> bool {
    match ins {
        SsaInstr::Send { pid, msg, .. } => *msg == val && *pid != val,
        _ => false,
    }
}

fn last_send_in_block(blk: &crate::ssa::SsaBlock, val: ValId) -> Option<usize> {
    let mut i = blk.instrs.len();
    while i > 0 {
        i -= 1;
        if sends_message(&blk.instrs[i], val) {
            return Some(i);
        }
    }
    None
}

fn last_send(f: &SsaFunction, val: ValId) -> Option<(usize, usize)> {
    let mut b = f.blocks.len();
    while b > 0 {
        b -= 1;
        if let Some(i) = last_send_in_block(&f.blocks[b], val) {
            return Some((b, i));
        }
    }
    None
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
                    if let Some((b, i)) = last_send(f, w.val) {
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

fn invalid_escape_flag(
    f: &SsaFunction,
    ins: &SsaInstr,
    defs: &[DefSite],
    fi: usize,
    fx: &Facts,
    cidx: &ClaimIndex,
    live: &[bool],
) -> bool {
    match ins {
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
        } => *pid == *msg || !unique_tree(f, defs, fx, fi, *msg),
        _ => false,
    }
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
            if invalid_escape_flag(f, &f.blocks[b].instrs[i], &defs, fi, fx, cidx, live) {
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
