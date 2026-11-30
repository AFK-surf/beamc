//! Whole-program interprocedural range / shape inference (conditional constant
//! propagation over the closed-world call graph). Uses the *same* transfer functions as
//! the `beamc-core` checker, so a converged fixpoint is accepted by `facts::check`;
//! widening jumps to thresholds collected from compare constants and `Type` chunk bounds.

use std::collections::{BTreeSet, VecDeque};

use beamc_core::opt::cfg::{self, DefSite};
use beamc_core::opt::{facts, ir};
use std::collections::HashMap;

use beamc_core::ssa::{SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use beamc_core::witness::{FuncFactsWitness, ValFact};

/// Number of plain joins on a value before widening kicks in.
const WIDEN_AFTER: u32 = 2;

pub struct Inference {
    pub vals: Vec<Vec<ValFact>>,
    pub known: Vec<Vec<bool>>,
    pub rets: Vec<Vec<ValFact>>,
    pub rets_known: Vec<Vec<bool>>,
    pub exec: Vec<Vec<bool>>,
    pub live: Vec<bool>,
}

impl Inference {
    pub fn witnesses(&self, p: &SsaProgram) -> Vec<FuncFactsWitness> {
        // Per function, on all cores (Track 9B), in function order.
        crate::parallel::par_map_n(p.functions.len(), |fi| {
            let f = &p.functions[fi];
            let mut vals = self.vals[fi].clone();
            for (v, k) in self.known[fi].iter().enumerate() {
                if !*k {
                    vals[v] = ValFact::Any;
                }
            }
            let mut rets = self.rets[fi].clone();
            for (r, k) in self.rets_known[fi].iter().enumerate() {
                if !*k {
                    rets[r] = ValFact::Any;
                }
            }
            // Exported / address-taken params must be `Any`.
            debug_assert_eq!(vals.len(), f.val_types.len());
            FuncFactsWitness { func: f.id, vals, rets }
        })
    }

    pub fn fact(&self, fi: usize, v: ValId) -> ValFact {
        if self.known[fi][v.0 as usize] {
            self.vals[fi][v.0 as usize]
        } else {
            ValFact::Any
        }
    }
}

/// Widening thresholds: fixnum bounds, 0/±1, every compared constant and its ±1, plus
/// untrusted seeds (e.g. `Type` chunk integer bounds). Whole-program union (kept for
/// callers that want one global set; the solver itself uses `function_thresholds`).
pub fn thresholds(p: &SsaProgram, seeds: &[i64]) -> Vec<i64> {
    let mut s: BTreeSet<i64> = [facts::FIX_MIN, -1, 0, 1, facts::FIX_MAX].into_iter().collect();
    for f in &p.functions {
        add_function_constants(f, &mut s);
    }
    add_seeds(seeds, &mut s);
    s.into_iter().collect()
}

fn add_function_constants(f: &SsaFunction, s: &mut BTreeSet<i64>) {
    for b in &f.blocks {
        for i in &b.instrs {
            if let SsaInstr::ConstSmall { val, .. } = i {
                for d in [-1i64, 0, 1] {
                    if let Some(x) = val.checked_add(d) {
                        if (facts::FIX_MIN..=facts::FIX_MAX).contains(&x) {
                            s.insert(x);
                        }
                    }
                }
            }
        }
    }
}

fn add_seeds(seeds: &[i64], s: &mut BTreeSet<i64>) {
    for &x in seeds {
        if (facts::FIX_MIN..=facts::FIX_MAX).contains(&x) {
            s.insert(x);
        }
    }
}

/// Per-function widening thresholds (Track 7C): fixnum bounds, 0/±1, the function's own
/// `ConstSmall`s ±1, the global `seeds` and the seeds of the function's module.
///
/// The former whole-program union made every widening step walk thousands of unrelated
/// constants (and a value could climb through all of them), `O(T^2)` per loop-carried
/// value with `T ~ program size`; a per-function set keeps `T` proportional to the
/// function itself, so inference stays linear in the program.
pub fn function_thresholds(f: &SsaFunction, seeds: &[i64], module_seeds: &[i64]) -> Vec<i64> {
    let mut s: BTreeSet<i64> = [facts::FIX_MIN, -1, 0, 1, facts::FIX_MAX].into_iter().collect();
    add_function_constants(f, &mut s);
    add_seeds(seeds, &mut s);
    add_seeds(module_seeds, &mut s);
    s.into_iter().collect()
}

/// What processing each instruction and each block terminator reads (Track 10B): the
/// values whose fact or known-ness it reads (its uses; for a `Branch`, also the operands
/// of the condition's compare that `facts::refine_arm` inspects) and the function whose
/// return facts it reads (`CallDirect` / `TailCallDirect` callee, `NONE` otherwise).
/// Flat per function: instruction `i` of block `b` is `n = ins_base[b] + i`, reading
/// `vals[ins_vals[n]..ins_vals[n + 1]]` and `ins_callee[n]`; the terminator of `b` reads
/// `tvals[term_vals[b]..term_vals[b + 1]]` and `term_callee[b]`.
struct Inputs {
    ins_base: Vec<u32>,
    ins_vals: Vec<u32>,
    ins_callee: Vec<u32>,
    vals: Vec<u32>,
    term_vals: Vec<u32>,
    term_callee: Vec<u32>,
    tvals: Vec<u32>,
    /// Reverse index: the RPO positions of the blocks reading value `v` are
    /// `users[users_start[v]..users_start[v + 1]]` (blocks outside the RPO are never run).
    users_start: Vec<u32>,
    users: Vec<u32>,
}

const NONE: u32 = u32::MAX;

/// Flat adjacency lists: list `k` is `items[start[k]..start[k + 1]]`.
struct Csr<T> {
    start: Vec<u32>,
    items: Vec<T>,
}

impl<T: Copy + Default> Csr<T> {
    /// Group `(key, item)` pairs (keys `< n`) by key, keeping their order within a key.
    fn build<'x>(n: usize, lists: impl Iterator<Item = &'x [(u32, T)]> + Clone) -> Csr<T>
    where
        T: 'x,
    {
        let mut start = vec![0u32; n + 1];
        for l in lists.clone() {
            for &(k, _) in l {
                start[k as usize + 1] += 1;
            }
        }
        for k in 0..n {
            start[k + 1] += start[k];
        }
        let mut fill = start.clone();
        let mut items = vec![T::default(); start[n] as usize];
        for l in lists {
            for &(k, x) in l {
                items[fill[k as usize] as usize] = x;
                fill[k as usize] += 1;
            }
        }
        Csr { start, items }
    }

    fn get(&self, k: usize) -> &[T] {
        &self.items[self.start[k] as usize..self.start[k + 1] as usize]
    }
}

fn inputs_of(f: &SsaFunction, defs: &[DefSite]) -> Inputs {
    let nb = f.blocks.len();
    let mut bi = Inputs {
        ins_base: Vec::with_capacity(nb),
        ins_vals: Vec::new(),
        ins_callee: Vec::new(),
        vals: Vec::new(),
        term_vals: Vec::with_capacity(nb + 1),
        term_callee: Vec::with_capacity(nb),
        tvals: Vec::new(),
        users_start: Vec::new(),
        users: Vec::new(),
    };
    let mut uses = Vec::new();
    for blk in &f.blocks {
        bi.ins_base.push(bi.ins_callee.len() as u32);
        for ins in &blk.instrs {
            bi.ins_vals.push(bi.vals.len() as u32);
            uses.clear();
            ir::instr_uses(ins, &mut uses);
            for u in &uses {
                bi.vals.push(u.0);
            }
            bi.ins_callee.push(match ins {
                SsaInstr::CallDirect { callee, .. } => callee.0,
                _ => NONE,
            });
        }
        bi.term_vals.push(bi.tvals.len() as u32);
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        if let SsaTerm::Branch { cond, .. } = &blk.term {
            if let Some(DefSite::Instr { block, idx }) = defs.get(cond.0 as usize) {
                ir::instr_uses(&f.blocks[*block as usize].instrs[*idx as usize], &mut uses);
            }
        }
        for u in &uses {
            bi.tvals.push(u.0);
        }
        bi.term_callee.push(match &blk.term {
            SsaTerm::TailCallDirect { callee, .. } => callee.0,
            _ => NONE,
        });
    }
    bi.ins_vals.push(bi.vals.len() as u32);
    bi.term_vals.push(bi.tvals.len() as u32);
    bi
}

/// Fill `bi.users` (see `Inputs`) given the RPO positions of the blocks.
fn index_users(bi: &mut Inputs, nv: usize, pos: &[u32]) {
    let nb = pos.len();
    let mut seen = vec![NONE; nv];
    let mut start = vec![0u32; nv + 1];
    // Pass 0 counts, pass 1 fills; `seen` dedupes a value read twice by one block.
    let mut users = Vec::new();
    for pass in 0..2 {
        if pass == 1 {
            let mut acc = 0u32;
            for c in start.iter_mut() {
                let n = *c;
                *c = acc;
                acc += n;
            }
            users = vec![0u32; acc as usize];
            seen.iter_mut().for_each(|x| *x = NONE);
        }
        let mut fill = start.clone();
        for b in 0..nb {
            let p = pos[b];
            if p == NONE {
                continue;
            }
            let lo = bi.ins_vals[bi.ins_base[b] as usize] as usize;
            let hi = if b + 1 < nb { bi.ins_vals[bi.ins_base[b + 1] as usize] as usize } else { bi.vals.len() };
            let tl = bi.term_vals[b] as usize;
            let th = bi.term_vals[b + 1] as usize;
            for &v in bi.vals[lo..hi].iter().chain(bi.tvals[tl..th].iter()) {
                let v = v as usize;
                if seen[v] == b as u32 {
                    continue;
                }
                seen[v] = b as u32;
                if pass == 0 {
                    start[v] += 1;
                } else {
                    users[fill[v] as usize] = p;
                    fill[v] += 1;
                }
            }
        }
    }
    start[nv] = users.len() as u32;
    bi.users_start = start;
    bi.users = users;
}

struct Solver<'a> {
    p: &'a SsaProgram,
    st: Inference,
    /// Change clock (Track 10B): bumped on every change of a value's fact / known-ness
    /// (`vstamp`) or of a function's return facts (`rstamp`). `bstamp[fi][b]` is one past
    /// the clock when block `b` was last processed (0 = never). An instruction or terminator none
    /// of whose inputs (`inputs`) changed since is skipped: re-processing it would only
    /// re-mark executable blocks and re-apply the same joins, all no-ops (`update` is
    /// idempotent for an unchanged argument, facts only grow), so the fixpoint, the
    /// widening counts and the work order are exactly those of the full scan.
    clock: u32,
    vstamp: Vec<Vec<u32>>,
    rstamp: Vec<u32>,
    bstamp: Vec<Vec<u32>>,
    inputs: Vec<Inputs>,
    /// Blocks to visit (Track 10B), a bitset over RPO positions per function: set for
    /// every block at the start and whenever one of its inputs changes (`touch_val`,
    /// `touch_ret`), cleared when the block is processed. A block whose bit is clear has no
    /// changed input, so the sweep skips it exactly as the per-input check would.
    pending: Vec<Vec<u64>>,
    /// Blocks reading the return facts of a function: `(caller, RPO position)`.
    ret_readers: Csr<(u32, u32)>,
    counts: Vec<Vec<u32>>,
    ret_counts: Vec<Vec<u32>>,
    defs: Vec<Vec<DefSite>>,
    rpo: Vec<Vec<u32>>,
    /// Callers of each function, in increasing order, without duplicates.
    callers: Csr<u32>,
    /// Per-function widening thresholds (see `function_thresholds`).
    thresholds: Vec<Vec<i64>>,
    work: VecDeque<usize>,
    queued: Vec<bool>,
}

impl<'a> Solver<'a> {
    fn tick(&mut self) -> u32 {
        self.clock += 1;
        self.clock
    }

    fn touch_val(&mut self, fi: usize, i: usize) {
        let c = self.tick();
        self.vstamp[fi][i] = c;
        let bi = &self.inputs[fi];
        let pend = &mut self.pending[fi];
        for &p in &bi.users[bi.users_start[i] as usize..bi.users_start[i + 1] as usize] {
            pend[(p >> 6) as usize] |= 1u64 << (p & 63);
        }
    }

    fn touch_ret(&mut self, fi: usize) {
        let c = self.tick();
        self.rstamp[fi] = c;
        for &(caller, p) in self.ret_readers.get(fi) {
            self.pending[caller as usize][(p >> 6) as usize] |= 1u64 << (p & 63);
        }
    }

    /// The first pending RPO position `>= r` of `fi`, or `NONE`.
    fn next_pending(&self, fi: usize, r: usize) -> u32 {
        let pend = &self.pending[fi];
        let mut w = r >> 6;
        if w >= pend.len() {
            return NONE;
        }
        let mut bits = pend[w] & (!0u64 << (r & 63));
        loop {
            if bits != 0 {
                return (w as u32) * 64 + bits.trailing_zeros();
            }
            w += 1;
            if w >= pend.len() {
                return NONE;
            }
            bits = pend[w];
        }
    }

    /// Has any of `vals` or the return facts of `callee` changed at or after `since`?
    fn changed_since(&self, fi: usize, vals: &[u32], callee: u32, since: u32) -> bool {
        let vs = &self.vstamp[fi];
        for &v in vals {
            if vs[v as usize] >= since {
                return true;
            }
        }
        callee != NONE && self.rstamp[callee as usize] >= since
    }

    fn enqueue(&mut self, f: usize) {
        if !self.queued[f] {
            self.queued[f] = true;
            self.work.push_back(f);
        }
    }

    fn enqueue_callers(&mut self, fi: usize) {
        for k in self.callers.start[fi]..self.callers.start[fi + 1] {
            let c = self.callers.items[k as usize] as usize;
            self.enqueue(c);
        }
    }

    /// Join `x` into value `v` of function `fi`; returns `true` on change.
    fn update(&mut self, fi: usize, v: ValId, x: ValFact) -> bool {
        let i = v.0 as usize;
        if !self.st.known[fi][i] {
            self.st.known[fi][i] = true;
            self.st.vals[fi][i] = x;
            self.touch_val(fi, i);
            return true;
        }
        let old = self.st.vals[fi][i];
        if facts::leq(x, old) {
            return false;
        }
        self.counts[fi][i] += 1;
        let new = if self.counts[fi][i] > WIDEN_AFTER {
            facts::widen(old, x, &self.thresholds[fi])
        } else {
            facts::join(old, x)
        };
        self.st.vals[fi][i] = new;
        if new != old {
            self.touch_val(fi, i);
        }
        new != old
    }

    fn update_ret(&mut self, fi: usize, k: usize, x: ValFact) -> bool {
        if !self.st.rets_known[fi][k] {
            self.st.rets_known[fi][k] = true;
            self.st.rets[fi][k] = x;
            self.touch_ret(fi);
            return true;
        }
        let old = self.st.rets[fi][k];
        if facts::leq(x, old) {
            return false;
        }
        self.ret_counts[fi][k] += 1;
        let new = if self.ret_counts[fi][k] > WIDEN_AFTER {
            facts::widen(old, x, &self.thresholds[fi])
        } else {
            facts::join(old, x)
        };
        self.st.rets[fi][k] = new;
        if new != old {
            self.touch_ret(fi);
        }
        new != old
    }

    fn known_all(&self, fi: usize, vs: &[ValId]) -> bool {
        vs.iter().all(|v| self.st.known[fi][v.0 as usize])
    }

    fn mark_exec(&mut self, fi: usize, b: usize) -> bool {
        if self.st.exec[fi][b] {
            false
        } else {
            self.st.exec[fi][b] = true;
            true
        }
    }

    fn call_args(&mut self, fi: usize, callee: usize, args: &[ValId]) {
        if !self.known_all(fi, args) {
            return;
        }
        let p: &'a SsaProgram = self.p;
        let ps = &p.functions[callee].blocks[0].params;
        let mut changed = !self.st.live[callee];
        self.st.live[callee] = true;
        changed |= self.mark_exec(callee, 0);
        for (k, a) in args.iter().enumerate() {
            let x = self.st.vals[fi][a.0 as usize];
            if self.update(callee, ps[k], x) {
                changed = true;
            }
        }
        if changed {
            self.enqueue(callee);
        }
    }

    fn edge(&mut self, fi: usize, target: usize, args: &[ValId], refine: Option<&facts::EdgeRefine>) -> bool {
        if !self.known_all(fi, args) {
            return self.mark_exec(fi, target);
        }
        let mut changed = self.mark_exec(fi, target);
        let p: &'a SsaProgram = self.p;
        let ps = &p.functions[fi].blocks[target].params;
        for (k, a) in args.iter().enumerate() {
            let x = match refine {
                Some(r) => facts::edge_arg_fact(r, &self.st.vals[fi], *a),
                None => self.st.vals[fi][a.0 as usize],
            };
            if self.update(fi, ps[k], x) {
                changed = true;
            }
        }
        changed
    }

    /// Process one function until locally stable.
    fn run_function(&mut self, fi: usize) {
        let p: &'a SsaProgram = self.p;
        let f = &p.functions[fi];
        let mut out = Vec::new();
        let mut ds = Vec::new();
        let mut arms = Vec::new();
        let no_args: Vec<ValId> = Vec::new();
        let mut changed = true;
        let mut guard = 0;
        while changed && guard < 10_000 {
            changed = false;
            guard += 1;
            let mut r = 0usize;
            loop {
                let np = self.next_pending(fi, r);
                if np == NONE {
                    break;
                }
                r = np as usize + 1;
                let b = self.rpo[fi][np as usize] as usize;
                if !self.st.exec[fi][b] {
                    continue;
                }
                self.pending[fi][(np >> 6) as usize] &= !(1u64 << (np & 63));
                let since = self.bstamp[fi][b];
                self.bstamp[fi][b] = self.clock + 1;
                let blk = &f.blocks[b];
                let bi = &self.inputs[fi];
                let base = bi.ins_base[b] as usize;
                for (i, ins) in blk.instrs.iter().enumerate() {
                    // The instruction's uses, precomputed (`ir::instr_uses` order).
                    let n = base + i;
                    let (ulo, uhi) = (self.inputs[fi].ins_vals[n] as usize, self.inputs[fi].ins_vals[n + 1] as usize);
                    if since != 0 {
                        let bi = &self.inputs[fi];
                        if !self.changed_since(fi, &bi.vals[ulo..uhi], bi.ins_callee[n], since) {
                            continue;
                        }
                    }
                    if let Some(t) = ir::instr_side_exit(ins) {
                        changed |= self.mark_exec(fi, t.0 as usize);
                    }
                    if let SsaInstr::CallDirect { callee, args, .. } = ins {
                        self.call_args(fi, callee.0 as usize, args);
                        if !self.st.rets_known[callee.0 as usize].iter().all(|k| *k) {
                            continue;
                        }
                    }
                    let known = &self.st.known[fi];
                    if !self.inputs[fi].vals[ulo..uhi].iter().all(|&v| known[v as usize]) {
                        continue;
                    }
                    out.clear();
                    ds.clear();
                    facts::transfer(f, &self.p.literals, ins, &self.st.vals[fi], &self.st.rets, &mut out);
                    ir::instr_defs(ins, &mut ds);
                    for k in 0..ds.len().min(out.len()) {
                        changed |= self.update(fi, ds[k], out[k]);
                    }
                }
                if since != 0 {
                    let bi = &self.inputs[fi];
                    let vs = &bi.tvals[bi.term_vals[b] as usize..bi.term_vals[b + 1] as usize];
                    if !self.changed_since(fi, vs, bi.term_callee[b], since) {
                        continue;
                    }
                }
                // Normal edges (Jump / Branch / Switch), refined like the core checker.
                let guard = match &blk.term {
                    SsaTerm::Branch { cond, .. } => self.st.known[fi][cond.0 as usize],
                    SsaTerm::Switch { val, .. } => self.st.known[fi][val.0 as usize],
                    _ => true,
                };
                if guard {
                    arms.clear();
                    ir::term_arms(&blk.term, &mut arms);
                    for &(arm, tb) in &arms {
                        let rf = facts::refine_arm(f, &self.defs[fi], &self.st.vals[fi], &blk.term, arm);
                        if rf.feasible {
                            let args = ir::arm_args(&blk.term, arm).unwrap_or(&no_args);
                            changed |= self.edge(fi, tb.0 as usize, args, Some(&rf));
                        }
                    }
                }
                match &blk.term {
                    SsaTerm::Return(vs) => {
                        if self.known_all(fi, vs) {
                            let mut rc = false;
                            for (k, v) in vs.iter().enumerate() {
                                let x = self.st.vals[fi][v.0 as usize];
                                rc |= self.update_ret(fi, k, x);
                            }
                            if rc {
                                self.enqueue_callers(fi);
                            }
                        }
                    }
                    SsaTerm::TailCallDirect { callee, args } => {
                        let c = callee.0 as usize;
                        self.call_args(fi, c, args);
                        if self.st.rets_known[c].iter().all(|k| *k) {
                            let mut rc = false;
                            for k in 0..self.st.rets[fi].len() {
                                let x = self.st.rets[c][k];
                                rc |= self.update_ret(fi, k, x);
                            }
                            if rc {
                                self.enqueue_callers(fi);
                            }
                        }
                    }
                    SsaTerm::TailCallApply { .. } | SsaTerm::TailCallFun { .. } | SsaTerm::TailCallBif { .. } => {
                        let mut rc = false;
                        for k in 0..self.st.rets[fi].len() {
                            rc |= self.update_ret(fi, k, ValFact::Any);
                        }
                        if rc {
                            self.enqueue_callers(fi);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn solve(&mut self) {
        while let Some(f) = self.work.pop_front() {
            self.queued[f] = false;
            self.run_function(f);
        }
    }

    /// Values still unknown inside executable blocks (their producers never "returned"
    /// during the optimistic phase, e.g. calls to functions that always raise) become
    /// `Any`, so the certificate stays closed under the checker's own exec rules.
    fn repair(&mut self) -> bool {
        // Each function's repair reads and writes only its own state, so the scan for
        // unknown values runs on all cores and the fixes are applied in function order
        // (Track 10B), exactly as the sequential loop did.
        let (p, st) = (self.p, &self.st);
        let found = crate::parallel::par_map_n(p.functions.len(), |fi| {
            let mut fix: Vec<ValId> = Vec::new();
            let mut ret_fix = false;
            if !st.live[fi] {
                return (fix, ret_fix);
            }
            let f = &p.functions[fi];
            let known = &st.known[fi];
            let mut ds = Vec::new();
            for (b, blk) in f.blocks.iter().enumerate() {
                if !st.exec[fi][b] {
                    continue;
                }
                for v in &blk.params {
                    if !known[v.0 as usize] {
                        fix.push(*v);
                    }
                }
                for ins in &blk.instrs {
                    ds.clear();
                    ir::instr_defs(ins, &mut ds);
                    for d in &ds {
                        if !known[d.0 as usize] {
                            fix.push(*d);
                        }
                    }
                }
            }
            if st.rets_known[fi].iter().any(|k| !*k) {
                ret_fix = has_return(f, &st.exec[fi]);
            }
            (fix, ret_fix)
        });
        let mut any = false;
        for (fi, (fix, ret_fix)) in found.into_iter().enumerate() {
            if !fix.is_empty() {
                for v in fix {
                    self.st.known[fi][v.0 as usize] = true;
                    self.st.vals[fi][v.0 as usize] = ValFact::Any;
                    self.touch_val(fi, v.0 as usize);
                }
                any = true;
                self.enqueue(fi);
            }
            if ret_fix {
                for k in 0..self.st.rets[fi].len() {
                    if !self.st.rets_known[fi][k] {
                        self.st.rets_known[fi][k] = true;
                        self.st.rets[fi][k] = ValFact::Any;
                        self.touch_ret(fi);
                        any = true;
                        self.enqueue_callers(fi);
                    }
                }
            }
        }
        any
    }
}

/// Does `f` have an executable block ending in a return (or a tail call)?
fn has_return(f: &SsaFunction, exec: &[bool]) -> bool {
    f.blocks.iter().enumerate().any(|(b, blk)| {
        exec[b] && !matches!(blk.term, SsaTerm::Raise { .. } | SsaTerm::Unreachable | SsaTerm::Jump { .. } | SsaTerm::Branch { .. } | SsaTerm::Switch { .. })
    })
}


/// Run the whole-program inference. `seeds` are extra widening thresholds.
pub fn infer(p: &SsaProgram, seeds: &[i64]) -> Inference {
    infer_seeded(p, seeds, &HashMap::new())
}

/// `infer` with per-module seeds (`mod_atom` -> `Type` chunk integer bounds of that module).
pub fn infer_seeded(
    p: &SsaProgram,
    seeds: &[i64],
    module_seeds: &HashMap<u32, Vec<i64>>,
) -> Inference {
    let nf = p.functions.len();
    // Per-function solver state, built and allocated on all cores (Track 9B / 10B),
    // gathered in function order.
    struct Per {
        defs: Vec<DefSite>,
        rpo: Vec<u32>,
        thresholds: Vec<i64>,
        inputs: Inputs,
        /// `MakeFun` targets (address-taken functions).
        made: Vec<u32>,
        vals: Vec<ValFact>,
        known: Vec<bool>,
        rets: Vec<ValFact>,
        rets_known: Vec<bool>,
        exec: Vec<bool>,
        counts: Vec<u32>,
        ret_counts: Vec<u32>,
        vstamp: Vec<u32>,
        bstamp: Vec<u32>,
        pending: Vec<u64>,
        /// `(callee, (this function, RPO position))` of every block reading a callee's
        /// return facts (callees `< nf` only).
        reads_ret: Vec<(u32, (u32, u32))>,
        /// `(callee, this function)` for each distinct direct callee `< nf`.
        callees: Vec<(u32, u32)>,
    }
    let per = crate::parallel::par_map_n(nf, |fi| {
        let f = &p.functions[fi];
        let ms = module_seeds.get(&f.mod_atom).map(|v| v.as_slice()).unwrap_or(&[]);
        let defs = cfg::def_sites(f);
        let mut inputs = inputs_of(f, &defs);
        let rpo = cfg::rpo(f);
        let mut pos = vec![NONE; f.blocks.len()];
        for (r, &b) in rpo.iter().enumerate() {
            pos[b as usize] = r as u32;
        }
        index_users(&mut inputs, f.val_types.len(), &pos);
        let mut reads_ret = Vec::new();
        for (b, &p) in pos.iter().enumerate() {
            if p == NONE {
                continue;
            }
            let lo = inputs.ins_base[b] as usize;
            let hi = if b + 1 < pos.len() { inputs.ins_base[b + 1] as usize } else { inputs.ins_callee.len() };
            let first = reads_ret.len();
            for &c in inputs.ins_callee[lo..hi].iter().chain(std::iter::once(&inputs.term_callee[b])) {
                if (c as usize) < nf && !reads_ret[first..].contains(&(c, (fi as u32, p))) {
                    reads_ret.push((c, (fi as u32, p)));
                }
            }
        }
        // Every direct callee (also from blocks outside the RPO, as `callgraph::callees`).
        let mut cs: Vec<u32> = inputs
            .ins_callee
            .iter()
            .chain(inputs.term_callee.iter())
            .copied()
            .filter(|&c| (c as usize) < nf)
            .collect();
        cs.sort_unstable();
        cs.dedup();
        let callees = cs.into_iter().map(|c| (c, fi as u32)).collect();
        let mut pending = vec![0u64; rpo.len().div_ceil(64)];
        for r in 0..rpo.len() {
            pending[r >> 6] |= 1u64 << (r & 63);
        }
        let mut made = Vec::new();
        for blk in &f.blocks {
            for ins in &blk.instrs {
                if let SsaInstr::MakeFun { callee, .. } = ins {
                    made.push(callee.0);
                }
            }
        }
        let nv = f.val_types.len();
        let nr = f.ret_types.len();
        let nb = f.blocks.len();
        Per {
            thresholds: function_thresholds(f, seeds, ms),
            rpo,
            pending,
            reads_ret,
            callees,
            defs,
            inputs,
            made,
            vals: vec![ValFact::Any; nv],
            known: vec![false; nv],
            rets: vec![ValFact::Any; nr],
            rets_known: vec![false; nr],
            exec: vec![false; nb],
            counts: vec![0u32; nv],
            ret_counts: vec![0u32; nr],
            vstamp: vec![0u32; nv],
            bstamp: vec![0u32; nb],
        }
    });
    let mut st = Inference {
        vals: Vec::with_capacity(nf),
        known: Vec::with_capacity(nf),
        rets: Vec::with_capacity(nf),
        rets_known: Vec::with_capacity(nf),
        exec: Vec::with_capacity(nf),
        live: vec![false; nf],
    };
    let mut counts = Vec::with_capacity(nf);
    let mut ret_counts = Vec::with_capacity(nf);
    let mut defs = Vec::with_capacity(nf);
    let mut rpo = Vec::with_capacity(nf);
    let mut thresholds = Vec::with_capacity(nf);
    let mut vstamp = Vec::with_capacity(nf);
    let mut bstamp = Vec::with_capacity(nf);
    let mut inputs = Vec::with_capacity(nf);
    let mut pending = Vec::with_capacity(nf);
    // Callers (from the same callee lists as `callgraph::callees`: `CallDirect` targets in
    // block / instruction order, then the block's `TailCallDirect`) and address-taken roots
    // (`callgraph::address_taken`: exports, `on_load`, `MakeFun` targets).
    let mut roots = vec![false; nf];
    for e in &p.exports {
        if (e.3 .0 as usize) < nf {
            roots[e.3 .0 as usize] = true;
        }
    }
    for o in &p.on_load {
        if (o.0 as usize) < nf {
            roots[o.0 as usize] = true;
        }
    }
    let callers = Csr::build(nf, per.iter().map(|x| x.callees.as_slice()));
    let ret_readers = Csr::build(nf, per.iter().map(|x| x.reads_ret.as_slice()));
    for x in per.into_iter() {
        for &c in &x.made {
            if (c as usize) < nf {
                roots[c as usize] = true;
            }
        }
        st.vals.push(x.vals);
        st.known.push(x.known);
        st.rets.push(x.rets);
        st.rets_known.push(x.rets_known);
        st.exec.push(x.exec);
        counts.push(x.counts);
        ret_counts.push(x.ret_counts);
        defs.push(x.defs);
        rpo.push(x.rpo);
        thresholds.push(x.thresholds);
        vstamp.push(x.vstamp);
        bstamp.push(x.bstamp);
        inputs.push(x.inputs);
        pending.push(x.pending);
        drop(x.made);
    }
    let mut s = Solver {
        p,
        st,
        counts,
        ret_counts,
        defs,
        rpo,
        callers,
        thresholds,
        work: VecDeque::new(),
        queued: vec![false; nf],
        clock: 0,
        vstamp,
        rstamp: vec![0u32; nf],
        bstamp,
        inputs,
        pending,
        ret_readers,
    };
    for fi in 0..nf {
        if roots[fi] && !p.functions[fi].blocks.is_empty() {
            s.st.live[fi] = true;
            s.st.exec[fi][0] = true;
            for v in p.functions[fi].blocks[0].params.clone() {
                s.st.known[fi][v.0 as usize] = true;
                s.st.vals[fi][v.0 as usize] = ValFact::Any;
                s.touch_val(fi, v.0 as usize);
            }
            s.enqueue(fi);
        }
    }
    s.solve();
    let mut rounds = 0;
    while s.repair() && rounds < 64 {
        s.solve();
        rounds += 1;
    }
    // Freeing the solver's ~10 per-function tables is tens of milliseconds of `free` on a
    // large program: hand it to a helper thread instead of the critical path (Track 10B).
    let Solver { st, counts, ret_counts, defs, rpo, callers, thresholds, vstamp, bstamp, inputs, pending, ret_readers, .. } = s;
    std::thread::spawn(move || drop((counts, ret_counts, defs, rpo, callers, thresholds, vstamp, bstamp, inputs, pending, ret_readers)));
    st
}
