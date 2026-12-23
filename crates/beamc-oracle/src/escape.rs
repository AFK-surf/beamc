//! Process-local escape & FBIP uniqueness analysis (planner). Every hint is re-checked
//! by `beamc_core::opt::escape`.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use beamc_core::opt::cfg;
use beamc_core::opt::escape as core_escape;
use beamc_core::opt::facts::Facts;
use beamc_core::opt::ir;
use beamc_core::ssa::{SsaFunction, SsaInstr, SsaProgram};
use beamc_core::witness::{EscapeKind, EscapeWitness, NoEscapeParam, ValFact};

const NONE: u32 = u32::MAX;
const FLAG_RO_BAD: u8 = 1;
const FLAG_REUSE_BAD: u8 = 2;

/// Greatest fixpoint of non-escaping parameters (optimistic start, remove violators).
/// Runs single-threaded so the driver can overlap it with pool-parallel `infer_values` /
/// `sroa_returns` / `wf_check_par` / `begin_prepare` without contending for the worker pool.
pub fn noescape_params(p: &SsaProgram) -> Vec<NoEscapeParam> {
    let mut claims = Vec::new();
    for f in &p.functions {
        if let Some(b0) = f.blocks.first() {
            for k in 0..b0.params.len() {
                if f.val_types[b0.params[k].0 as usize] == beamc_core::ssa::ValType::Term {
                    claims.push(NoEscapeParam { func: f.id, param: k as u32 });
                }
            }
        }
    }
    let live = core_escape::verify_noescape(p, &claims);
    claims.into_iter().zip(live).filter(|(_, l)| *l).map(|(c, _)| c).collect()
}

pub fn escape_hints(p: &SsaProgram, fx: &Facts, claims: &[NoEscapeParam]) -> Vec<EscapeWitness> {
    let all = vec![true; claims.len()];
    let cidx = core_escape::full_claim_index(claims, p.functions.len());
    // Function-local (Track 9B: on all cores, concatenated in function order).
    crate::parallel::par_map_n(p.functions.len(), |fi| function_hints(p, fx, &cidx, &all, fi))
        .into_iter()
        .flatten()
        .collect()
}

fn claim_holds_idx(idx: &core_escape::ClaimIndex, live: &[bool], f: u32, k: u32) -> bool {
    let Some(bucket) = idx.get(f as usize) else {
        return false;
    };
    bucket
        .iter()
        .any(|&(param, cid)| param == k && live[cid as usize])
}

/// Single-pass per-function summary answering `read_only_uses_idx`, `reuse_ok` read checks,
/// `use_count`, and `unused_send_result` in O(1) per query (replacing the former O(M^2 * S)
/// whole-function scans inside `function_hints`).
struct FuncUseSummary {
    /// Per-value bitflags (`FLAG_RO_BAD`, `FLAG_REUSE_BAD`), populated when `track_tuples`.
    flags: Vec<u8>,
    /// Block containing all read uses so far, or `NONE` if unread; valid when `FLAG_REUSE_BAD` is clear.
    use_block: Vec<u32>,
    /// Maximum instruction index of any read use within `use_block`.
    last_read_idx: Vec<u32>,
    /// Total operand uses (instructions + terminators), saturating, populated when `track_sends`.
    use_count: Vec<u32>,
    /// Destination of the last `Send` instruction sending each `msg`, or `NONE`, when `track_sends`.
    last_send_dst: Vec<u32>,
}

impl FuncUseSummary {
    fn build(
        f: &SsaFunction,
        cidx: &core_escape::ClaimIndex,
        all: &[bool],
        track_tuples: bool,
        track_reuse: bool,
        track_sends: bool,
    ) -> Self {
        let n = f.val_types.len();
        let mut flags = if track_tuples { vec![0u8; n] } else { Vec::new() };
        let mut use_block = if track_reuse { vec![NONE; n] } else { Vec::new() };
        let mut last_read_idx = if track_reuse { vec![0u32; n] } else { Vec::new() };
        let mut use_count = if track_sends { vec![0u32; n] } else { Vec::new() };
        let mut last_send_dst = if track_sends { vec![NONE; n] } else { Vec::new() };
        let mut uses = Vec::new();
        for (b, blk) in f.blocks.iter().enumerate() {
            let b32 = b as u32;
            for (i, ins) in blk.instrs.iter().enumerate() {
                let i32_idx = i as u32;
                if track_sends {
                    uses.clear();
                    ir::instr_uses(ins, &mut uses);
                    for &u in &uses {
                        if let Some(cnt) = use_count.get_mut(u.0 as usize) {
                            *cnt = cnt.saturating_add(1);
                        }
                    }
                    if let SsaInstr::Send { dst, msg, .. } = ins {
                        if let Some(slot) = last_send_dst.get_mut(msg.0 as usize) {
                            *slot = dst.0;
                        }
                    }
                }
                if !track_tuples {
                    continue;
                }
                match ins {
                    SsaInstr::TupleGet { .. }
                    | SsaInstr::CmpEq { .. }
                    | SsaInstr::CmpLt { .. } => {
                        if track_reuse {
                            if !track_sends {
                                uses.clear();
                                ir::instr_uses(ins, &mut uses);
                            }
                            for &u in &uses {
                                record_read(
                                    &mut flags,
                                    &mut use_block,
                                    &mut last_read_idx,
                                    u,
                                    b32,
                                    i32_idx,
                                );
                            }
                        }
                    }
                    SsaInstr::CallDirect { callee, args, .. } => {
                        for (k, &arg) in args.iter().enumerate() {
                            if let Some(fl) = flags.get_mut(arg.0 as usize) {
                                *fl |= FLAG_REUSE_BAD;
                                if !claim_holds_idx(cidx, all, callee.0, k as u32) {
                                    *fl |= FLAG_RO_BAD;
                                }
                            }
                        }
                    }
                    other => {
                        if !track_sends {
                            uses.clear();
                            ir::instr_uses(other, &mut uses);
                        }
                        for &u in &uses {
                            if let Some(fl) = flags.get_mut(u.0 as usize) {
                                *fl |= FLAG_RO_BAD | FLAG_REUSE_BAD;
                            }
                        }
                    }
                }
            }
            uses.clear();
            ir::term_uses(&blk.term, &mut uses);
            for &u in &uses {
                let ui = u.0 as usize;
                if track_sends {
                    if let Some(cnt) = use_count.get_mut(ui) {
                        *cnt = cnt.saturating_add(1);
                    }
                }
                if track_tuples {
                    if let Some(fl) = flags.get_mut(ui) {
                        *fl |= FLAG_RO_BAD | FLAG_REUSE_BAD;
                    }
                }
            }
        }
        Self {
            flags,
            use_block,
            last_read_idx,
            use_count,
            last_send_dst,
        }
    }

    fn read_only_uses(
        &self,
        f: &SsaFunction,
        v: beamc_core::ssa::ValId,
        cidx: &core_escape::ClaimIndex,
        all: &[bool],
    ) -> bool {
        match self.flags.get(v.0 as usize) {
            Some(&fl) => (fl & FLAG_RO_BAD) == 0,
            None => core_escape::read_only_uses_idx(f, v, cidx, all),
        }
    }

    /// Instruction index at which `src` becomes dead for in-place reuse inside block `b`,
    /// or `None` if `src` has any non-read use, terminator use, or use in another block.
    fn reuse_ready_at(&self, src: beamc_core::ssa::ValId, b: u32) -> Option<u64> {
        let vi = src.0 as usize;
        if vi >= self.flags.len() || (self.flags[vi] & FLAG_REUSE_BAD) != 0 {
            return None;
        }
        let ub = self.use_block[vi];
        if ub == NONE {
            Some(0)
        } else if ub == b {
            Some((self.last_read_idx[vi] as u64) + 1)
        } else {
            None
        }
    }

    fn unique_tree(
        &self,
        f: &SsaFunction,
        defs: &[cfg::DefSite],
        fx: &Facts,
        fi: usize,
        msg: beamc_core::ssa::ValId,
    ) -> bool {
        let n = self.use_count.len();
        let mut work = vec![msg];
        let mut cur = 0;
        while cur < work.len() && cur <= n {
            let v = work[cur];
            cur += 1;
            let vi = v.0 as usize;
            if vi >= n || vi >= defs.len() {
                return core_escape::unique_tree(f, defs, fx, fi, msg);
            }
            if self.use_count[vi] != 1 {
                return false;
            }
            let cfg::DefSite::Instr { block, idx } = defs[vi] else {
                return false;
            };
            match &f.blocks[block as usize].instrs[idx as usize] {
                SsaInstr::MakeTuple { elems, stack_alloc: false, .. } => {
                    for &child in elems {
                        if child.0 as usize >= defs.len() {
                            return core_escape::unique_tree(f, defs, fx, fi, msg);
                        }
                        if !is_immediate(f, defs, fx, fi, child) {
                            work.push(child);
                        }
                    }
                }
                SsaInstr::MakeCons { head, tail, .. } => {
                    for child in [*head, *tail] {
                        if child.0 as usize >= defs.len() {
                            return core_escape::unique_tree(f, defs, fx, fi, msg);
                        }
                        if !is_immediate(f, defs, fx, fi, child) {
                            work.push(child);
                        }
                    }
                }
                _ => return false,
            }
        }
        if cur != work.len() {
            return false;
        }
        let mi = msg.0 as usize;
        if mi >= self.last_send_dst.len() {
            return core_escape::unique_tree(f, defs, fx, fi, msg);
        }
        let dst = self.last_send_dst[mi];
        if dst == NONE {
            return false;
        }
        match self.use_count.get(dst as usize) {
            Some(&cnt) => cnt == 0,
            None => core_escape::unique_tree(f, defs, fx, fi, msg),
        }
    }
}

fn record_read(
    flags: &mut [u8],
    use_block: &mut [u32],
    last_read_idx: &mut [u32],
    v: beamc_core::ssa::ValId,
    b: u32,
    i: u32,
) {
    let vi = v.0 as usize;
    if vi >= flags.len() || (flags[vi] & FLAG_REUSE_BAD) != 0 {
        return;
    }
    if use_block[vi] == NONE {
        use_block[vi] = b;
        last_read_idx[vi] = i;
    } else if use_block[vi] != b {
        flags[vi] |= FLAG_REUSE_BAD;
    } else if i > last_read_idx[vi] {
        last_read_idx[vi] = i;
    }
}

fn is_immediate(
    f: &SsaFunction,
    defs: &[cfg::DefSite],
    fx: &Facts,
    fi: usize,
    v: beamc_core::ssa::ValId,
) -> bool {
    match fx.val(fi, v) {
        ValFact::SmallInt { .. } | ValFact::Atom { .. } | ValFact::Boolean | ValFact::Nil => true,
        _ => match &defs[v.0 as usize] {
            cfg::DefSite::Instr { block, idx } => matches!(
                f.blocks[*block as usize].instrs[*idx as usize],
                SsaInstr::ConstSmall { .. }
                    | SsaInstr::ConstAtom { .. }
                    | SsaInstr::ConstNil { .. }
            ),
            _ => false,
        },
    }
}

fn is_def_at(defs: &[cfg::DefSite], v: beamc_core::ssa::ValId, b: u32, i: u32) -> bool {
    matches!(
        defs.get(v.0 as usize),
        Some(cfg::DefSite::Instr { block, idx }) if *block == b && *idx == i
    )
}

/// Tracks earlier eligible heap `MakeTuple`s of one arity within a single block so the most
/// recently defined dead tuple (matching `fresh.iter().rev()`) is found in amortized O(log M).
#[derive(Default)]
struct ArityFresh {
    /// Min-heap of `(ready_at, def_idx, val_raw)` for eligible tuples not yet dead at `ri`.
    waiting: BinaryHeap<Reverse<(u64, u32, u32)>>,
    /// Max-heap of `(def_idx, val_raw)` for eligible tuples already dead at `ri`.
    ready: BinaryHeap<(u32, u32)>,
}

impl ArityFresh {
    fn best_dead(&mut self, ri: u32) -> Option<beamc_core::ssa::ValId> {
        let r = ri as u64;
        while let Some(&Reverse((ready_at, si, src_raw))) = self.waiting.peek() {
            if ready_at > r {
                break;
            }
            self.waiting.pop();
            self.ready.push((si, src_raw));
        }
        self.ready.peek().map(|&(_, src_raw)| beamc_core::ssa::ValId(src_raw))
    }

    fn push(&mut self, ready_at: u64, si: u32, src: beamc_core::ssa::ValId) {
        if ready_at <= si as u64 {
            self.ready.push((si, src.0));
        } else {
            self.waiting.push(Reverse((ready_at, si, src.0)));
        }
    }
}

fn function_hints(
    p: &SsaProgram,
    fx: &Facts,
    cidx: &core_escape::ClaimIndex,
    all: &[bool],
    fi: usize,
) -> Vec<EscapeWitness> {
    let f = &p.functions[fi];
    let mut make_tuple_count: usize = 0;
    let mut has_heap_make_tuple = false;
    let mut has_send = false;
    for blk in &f.blocks {
        for ins in &blk.instrs {
            match ins {
                SsaInstr::MakeTuple { stack_alloc, .. } => {
                    make_tuple_count += 1;
                    if !*stack_alloc {
                        has_heap_make_tuple = true;
                    }
                }
                SsaInstr::Send { pid, msg, .. } if pid != msg => {
                    has_send = true;
                }
                _ => {}
            }
        }
    }
    if make_tuple_count == 0 && !has_send {
        return Vec::new();
    }
    if make_tuple_count == 1 && !has_send {
        let mut out = Vec::new();
        for blk in &f.blocks {
            for ins in &blk.instrs {
                if let SsaInstr::MakeTuple { dst, .. } = ins {
                    if core_escape::read_only_uses_idx(f, *dst, cidx, all) {
                        out.push(EscapeWitness {
                            func: f.id,
                            val: *dst,
                            kind: EscapeKind::StackAlloc,
                        });
                    }
                    return out;
                }
            }
        }
        return out;
    }
    let track_tuples = make_tuple_count > 0;
    let track_reuse = make_tuple_count >= 2 && has_heap_make_tuple;
    let summary = FuncUseSummary::build(f, cidx, all, track_tuples, track_reuse, has_send);
    let mut out = Vec::new();
    let mut defs: Option<Vec<cfg::DefSite>> = None;
    let mut fresh_by_arity: HashMap<usize, ArityFresh> = HashMap::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        let b32 = b as u32;
        fresh_by_arity.clear();
        for (i, ins) in blk.instrs.iter().enumerate() {
            let i32_idx = i as u32;
            match ins {
                SsaInstr::MakeTuple { dst, elems, stack_alloc } => {
                    let reuse_def = track_reuse && !*stack_alloc && {
                        let d = defs.get_or_insert_with(|| cfg::def_sites(f));
                        is_def_at(d, *dst, b32, i32_idx)
                    };
                    if summary.read_only_uses(f, *dst, cidx, all) {
                        out.push(EscapeWitness {
                            func: f.id,
                            val: *dst,
                            kind: EscapeKind::StackAlloc,
                        });
                    } else if reuse_def {
                        if let Some(src) = fresh_by_arity
                            .get_mut(&elems.len())
                            .and_then(|entry| entry.best_dead(i32_idx))
                        {
                            debug_assert!(!elems.contains(&src));
                            out.push(EscapeWitness {
                                func: f.id,
                                val: *dst,
                                kind: EscapeKind::InPlaceReuse { dead_src: src },
                            });
                        }
                    }
                    if reuse_def {
                        if let Some(ready_at) = summary.reuse_ready_at(*dst, b32) {
                            fresh_by_arity
                                .entry(elems.len())
                                .or_default()
                                .push(ready_at, i32_idx, *dst);
                        }
                    }
                }
                SsaInstr::Send { pid, msg, .. } if pid != msg => {
                    let d = defs.get_or_insert_with(|| cfg::def_sites(f));
                    if summary.unique_tree(f, d, fx, fi, *msg) {
                        out.push(EscapeWitness {
                            func: f.id,
                            val: *msg,
                            kind: EscapeKind::MoveOnSend,
                        });
                    }
                }
                _ => {}
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::opt::facts;
    use beamc_core::ssa::{BlockId, CallConv, FuncId, SsaBlock, SsaTerm, ValId, ValType};

    /// Reference implementation calling the core validators per site (the former oracle logic).
    fn escape_hints_ref(
        p: &SsaProgram,
        fx: &Facts,
        claims: &[NoEscapeParam],
    ) -> Vec<EscapeWitness> {
        let all = vec![true; claims.len()];
        let cidx = core_escape::full_claim_index(claims, p.functions.len());
        let mut out = Vec::new();
        for (fi, f) in p.functions.iter().enumerate() {
            let mut defs: Option<Vec<cfg::DefSite>> = None;
            for blk in &f.blocks {
                let mut fresh: Vec<(ValId, usize)> = Vec::new();
                for ins in &blk.instrs {
                    match ins {
                        SsaInstr::MakeTuple { dst, elems, .. } => {
                            if core_escape::read_only_uses_idx(f, *dst, &cidx, &all) {
                                out.push(EscapeWitness {
                                    func: f.id,
                                    val: *dst,
                                    kind: EscapeKind::StackAlloc,
                                });
                            } else if !fresh.is_empty() {
                                let d = defs.get_or_insert_with(|| cfg::def_sites(f));
                                for (src, ar) in fresh.iter().rev() {
                                    if *ar == elems.len()
                                        && core_escape::reuse_ok(f, d, *dst, *src)
                                    {
                                        out.push(EscapeWitness {
                                            func: f.id,
                                            val: *dst,
                                            kind: EscapeKind::InPlaceReuse { dead_src: *src },
                                        });
                                        break;
                                    }
                                }
                            }
                            fresh.push((*dst, elems.len()));
                        }
                        SsaInstr::Send { pid, msg, .. } if pid != msg => {
                            let d = defs.get_or_insert_with(|| cfg::def_sites(f));
                            if core_escape::unique_tree(f, d, fx, fi, *msg) {
                                out.push(EscapeWitness {
                                    func: f.id,
                                    val: *msg,
                                    kind: EscapeKind::MoveOnSend,
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        out
    }

    #[test]
    fn reuse_waiting_order_and_stack_alloc_and_duplicate_call_match_reference() {
        // Func 1: param 0 is non-escaping; param 1 escapes (returned).
        let callee = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 2,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0), ValId(1)],
                instrs: vec![],
                term: SsaTerm::Return(vec![ValId(1)]),
            }],
        };
        // Func 0 exercises:
        // - t_early (v1): read at i=6 (so ready_at=7), StackAlloc + later reuse source;
        // - t_late (v2): read at i=8 (so ready_at=9), must lose to t_early at i=7, win at i=9;
        // - t_zero (v3): 0 uses, stack_alloc=true (must never supply reuse);
        // - t_self_use (v4): read in elems of t_esc1 (must never supply reuse);
        // - t_esc0 (v6): escaping via CallDirect(callee, v6, v6) (duplicate arg, one escaping);
        // - t_esc1 (v8): escaping, sees t_early at i=7 (before t_late finishes at i=8);
        // - t_esc2 (v9): escaping, sees t_late at i=9 (newer than t_early);
        // - t_esc3 (v10): escaping, reuses t_late a second time (no consumption).
        let v = |x| ValId(x);
        let caller = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 19],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![v(0)],
                    instrs: vec![
                        // i=0: t_early (arity 2, read at i=6)
                        SsaInstr::MakeTuple { dst: v(1), elems: vec![v(0), v(0)], stack_alloc: false },
                        // i=1: t_late (arity 2, read at i=8)
                        SsaInstr::MakeTuple { dst: v(2), elems: vec![v(0), v(0)], stack_alloc: false },
                        // i=2: t_zero (arity 2, 0 uses, stack_alloc: true)
                        SsaInstr::MakeTuple { dst: v(3), elems: vec![v(0), v(0)], stack_alloc: true },
                        // i=3: t_self_use (arity 2, used in t_esc1 elems)
                        SsaInstr::MakeTuple { dst: v(4), elems: vec![v(0), v(0)], stack_alloc: false },
                        // i=4: t_cross (arity 2, read in block 1 -> ineligible)
                        SsaInstr::MakeTuple { dst: v(5), elems: vec![v(0), v(0)], stack_alloc: false },
                        // i=5: t_esc0 (arity 2, stack_alloc: true -> escapes via CallDirect)
                        SsaInstr::MakeTuple { dst: v(6), elems: vec![v(0), v(0)], stack_alloc: true },
                        // i=6: read t_early
                        SsaInstr::TupleGet { dst: v(7), tuple: v(1), idx: 0 },
                        // i=7: t_esc1 (escaping, uses t_self_use; t_early ready, t_late NOT ready)
                        SsaInstr::MakeTuple { dst: v(8), elems: vec![v(4), v(0)], stack_alloc: false },
                        // i=8: read t_late
                        SsaInstr::TupleGet { dst: v(11), tuple: v(2), idx: 0 },
                        // i=9: t_esc2 (escaping; both t_early and t_late ready -> picks t_late)
                        SsaInstr::MakeTuple { dst: v(9), elems: vec![v(0), v(0)], stack_alloc: false },
                        // i=10: t_esc3 (escaping; picks t_late again)
                        SsaInstr::MakeTuple { dst: v(10), elems: vec![v(0), v(0)], stack_alloc: false },
                        // i=11: duplicate CallDirect arg (param 0 no-escape, param 1 escapes)
                        SsaInstr::CallDirect { dsts: vec![v(12)], callee: FuncId(1), args: vec![v(6), v(6)], exc: None },
                    ],
                    term: SsaTerm::Jump { target: BlockId(1), args: vec![v(8), v(9), v(10), v(12)] },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![v(14), v(15), v(16), v(17)],
                    instrs: vec![
                        SsaInstr::TupleGet { dst: v(13), tuple: v(5), idx: 0 },
                    ],
                    term: SsaTerm::Return(vec![v(13)]),
                },
            ],
        };
        let prog = SsaProgram {
            atom_table: vec!["m".into(), "caller".into(), "callee".into()],
            functions: vec![caller, callee],
            ..Default::default()
        };
        let fx = facts::check(&prog, &[]);
        let claims = noescape_params(&prog);
        let got = escape_hints(&prog, &fx, &claims);
        let want = escape_hints_ref(&prog, &fx, &claims);
        assert_eq!(got, want);
        assert!(got.contains(&EscapeWitness {
            func: FuncId(0),
            val: v(8),
            kind: EscapeKind::InPlaceReuse { dead_src: v(1) },
        }));
        assert!(got.contains(&EscapeWitness {
            func: FuncId(0),
            val: v(9),
            kind: EscapeKind::InPlaceReuse { dead_src: v(2) },
        }));
        assert!(got.contains(&EscapeWitness {
            func: FuncId(0),
            val: v(10),
            kind: EscapeKind::InPlaceReuse { dead_src: v(2) },
        }));
        assert!(!got.iter().any(|w| w.val == v(6) && w.kind == EscapeKind::StackAlloc));
    }

    #[test]
    fn duplicate_send_and_unique_tree_match_reference() {
        let v = |x| ValId(x);
        // Exercises:
        // - m_ok (v14): unique MakeCons tree of immediates, sent once with unused dst -> accepted;
        // - m_used (v16): unique tuple, sent once with USED dst -> rejected;
        // - m1 (v2): sent twice (use_count == 2) -> rejected;
        // - m2 (v5): sent with pid != msg and pid == msg (use_count == 3) -> rejected;
        // - m3 (v9): tuple containing shared node v8 (use_count == 2) -> rejected;
        // - m4 (v12): stack_alloc=true tuple -> rejected.
        let func = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 18],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![v(0)],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: v(1), val: 42 },
                    SsaInstr::MakeTuple { dst: v(2), elems: vec![v(1)], stack_alloc: false },
                    SsaInstr::Send { dst: v(3), pid: v(0), msg: v(2), move_unique: false },
                    SsaInstr::Send { dst: v(4), pid: v(0), msg: v(2), move_unique: false },
                    SsaInstr::MakeCons { dst: v(5), head: v(1), tail: v(1) },
                    SsaInstr::Send { dst: v(6), pid: v(0), msg: v(5), move_unique: false },
                    SsaInstr::Send { dst: v(7), pid: v(5), msg: v(5), move_unique: false },
                    SsaInstr::MakeTuple { dst: v(8), elems: vec![v(1)], stack_alloc: false },
                    SsaInstr::MakeTuple { dst: v(9), elems: vec![v(8), v(8)], stack_alloc: false },
                    SsaInstr::Send { dst: v(10), pid: v(0), msg: v(9), move_unique: false },
                    SsaInstr::MakeTuple { dst: v(12), elems: vec![v(1)], stack_alloc: true },
                    SsaInstr::Send { dst: v(13), pid: v(0), msg: v(12), move_unique: false },
                    SsaInstr::MakeCons { dst: v(14), head: v(1), tail: v(1) },
                    SsaInstr::Send { dst: v(15), pid: v(0), msg: v(14), move_unique: false },
                    SsaInstr::MakeTuple { dst: v(16), elems: vec![v(1)], stack_alloc: false },
                    SsaInstr::Send { dst: v(17), pid: v(0), msg: v(16), move_unique: false },
                ],
                term: SsaTerm::Return(vec![v(17)]),
            }],
        };
        let prog = SsaProgram {
            atom_table: vec!["m".into(), "f".into()],
            functions: vec![func],
            ..Default::default()
        };
        let fx = facts::check(&prog, &[]);
        let claims = noescape_params(&prog);
        let got = escape_hints(&prog, &fx, &claims);
        let want = escape_hints_ref(&prog, &fx, &claims);
        assert_eq!(got, want);
        assert!(got.contains(&EscapeWitness {
            func: FuncId(0),
            val: v(14),
            kind: EscapeKind::MoveOnSend,
        }));
        assert!(!got.iter().any(|w| w.val == v(16) && w.kind == EscapeKind::MoveOnSend));
        assert!(!got.iter().any(|w| w.val == v(2) && w.kind == EscapeKind::MoveOnSend));
        assert!(!got.iter().any(|w| w.val == v(5) && w.kind == EscapeKind::MoveOnSend));
        assert!(!got.iter().any(|w| w.val == v(9) && w.kind == EscapeKind::MoveOnSend));
        assert!(!got.iter().any(|w| w.val == v(12) && w.kind == EscapeKind::MoveOnSend));
    }
}
