//! Whole-program interprocedural range / shape inference (conditional constant
//! propagation over the closed-world call graph). Uses the *same* transfer functions as
//! the `beamc-core` checker, so a converged fixpoint is accepted by `facts::check`;
//! widening jumps to thresholds collected from compare constants and `Type` chunk bounds.

use std::collections::{BTreeSet, VecDeque};

use beamc_core::opt::cfg::{self, DefSite};
use beamc_core::opt::{callgraph, facts, ir};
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

struct Solver<'a> {
    p: &'a SsaProgram,
    st: Inference,
    counts: Vec<Vec<u32>>,
    ret_counts: Vec<Vec<u32>>,
    defs: Vec<Vec<DefSite>>,
    rpo: Vec<Vec<u32>>,
    callers: Vec<Vec<usize>>,
    /// Per-function widening thresholds (see `function_thresholds`).
    thresholds: Vec<Vec<i64>>,
    work: VecDeque<usize>,
    queued: Vec<bool>,
}

impl<'a> Solver<'a> {
    fn enqueue(&mut self, f: usize) {
        if !self.queued[f] {
            self.queued[f] = true;
            self.work.push_back(f);
        }
    }

    fn enqueue_callers(&mut self, fi: usize) {
        for k in 0..self.callers[fi].len() {
            let c = self.callers[fi][k];
            self.enqueue(c);
        }
    }

    /// Join `x` into value `v` of function `fi`; returns `true` on change.
    fn update(&mut self, fi: usize, v: ValId, x: ValFact) -> bool {
        let i = v.0 as usize;
        if !self.st.known[fi][i] {
            self.st.known[fi][i] = true;
            self.st.vals[fi][i] = x;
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
        new != old
    }

    fn update_ret(&mut self, fi: usize, k: usize, x: ValFact) -> bool {
        if !self.st.rets_known[fi][k] {
            self.st.rets_known[fi][k] = true;
            self.st.rets[fi][k] = x;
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
        let mut uses = Vec::new();
        let mut arms = Vec::new();
        let no_args: Vec<ValId> = Vec::new();
        let mut changed = true;
        let mut guard = 0;
        while changed && guard < 10_000 {
            changed = false;
            guard += 1;
            for r in 0..self.rpo[fi].len() {
                let b = self.rpo[fi][r] as usize;
                if !self.st.exec[fi][b] {
                    continue;
                }
                let blk = &f.blocks[b];
                for ins in &blk.instrs {
                    if let Some(t) = ir::instr_side_exit(ins) {
                        changed |= self.mark_exec(fi, t.0 as usize);
                    }
                    uses.clear();
                    ir::instr_uses(ins, &mut uses);
                    if let SsaInstr::CallDirect { callee, args, .. } = ins {
                        self.call_args(fi, callee.0 as usize, args);
                        if !self.st.rets_known[callee.0 as usize].iter().all(|k| *k) {
                            continue;
                        }
                    }
                    if !self.known_all(fi, &uses) {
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
        let mut any = false;
        for fi in 0..self.p.functions.len() {
            if !self.st.live[fi] {
                continue;
            }
            let f = &self.p.functions[fi];
            let mut fix: Vec<ValId> = Vec::new();
            for (b, blk) in f.blocks.iter().enumerate() {
                if !self.st.exec[fi][b] {
                    continue;
                }
                for v in &blk.params {
                    if !self.st.known[fi][v.0 as usize] {
                        fix.push(*v);
                    }
                }
                let mut ds = Vec::new();
                for ins in &blk.instrs {
                    ds.clear();
                    ir::instr_defs(ins, &mut ds);
                    for d in &ds {
                        if !self.st.known[fi][d.0 as usize] {
                            fix.push(*d);
                        }
                    }
                }
            }
            if !fix.is_empty() {
                for v in fix {
                    self.st.known[fi][v.0 as usize] = true;
                    self.st.vals[fi][v.0 as usize] = ValFact::Any;
                }
                any = true;
                self.enqueue(fi);
            }
            for k in 0..self.st.rets[fi].len() {
                if !self.st.rets_known[fi][k] && self.has_return(fi) {
                    self.st.rets_known[fi][k] = true;
                    self.st.rets[fi][k] = ValFact::Any;
                    any = true;
                    for c in self.callers[fi].clone() {
                        self.enqueue(c);
                    }
                }
            }
        }
        any
    }

    fn has_return(&self, fi: usize) -> bool {
        self.p.functions[fi].blocks.iter().enumerate().any(|(b, blk)| {
            self.st.exec[fi][b] && !matches!(blk.term, SsaTerm::Raise { .. } | SsaTerm::Unreachable | SsaTerm::Jump { .. } | SsaTerm::Branch { .. } | SsaTerm::Switch { .. })
        })
    }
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
    // Per-function solver state, built on all cores (Track 9B), gathered in function order.
    let per = crate::parallel::par_map_n(nf, |fi| {
        let f = &p.functions[fi];
        let ms = module_seeds.get(&f.mod_atom).map(|v| v.as_slice()).unwrap_or(&[]);
        (
            cfg::def_sites(f),
            cfg::build(f).rpo,
            function_thresholds(f, seeds, ms),
        )
    });
    for (f, (d, r, t)) in p.functions.iter().zip(per) {
        st.vals.push(vec![ValFact::Any; f.val_types.len()]);
        st.known.push(vec![false; f.val_types.len()]);
        st.rets.push(vec![ValFact::Any; f.ret_types.len()]);
        st.rets_known.push(vec![false; f.ret_types.len()]);
        st.exec.push(vec![false; f.blocks.len()]);
        counts.push(vec![0u32; f.val_types.len()]);
        ret_counts.push(vec![0u32; f.ret_types.len()]);
        defs.push(d);
        rpo.push(r);
        thresholds.push(t);
    }
    let cs = callgraph::callees(p);
    let mut callers = vec![Vec::new(); nf];
    for (f, list) in cs.iter().enumerate() {
        for &c in list {
            // Callers are pushed in increasing `f`, so a duplicate can only be the last.
            if callers[c as usize].last() != Some(&f) {
                callers[c as usize].push(f);
            }
        }
    }
    let roots = callgraph::address_taken(p);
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
    };
    for fi in 0..nf {
        if roots.contains(fi) && !p.functions[fi].blocks.is_empty() {
            s.st.live[fi] = true;
            s.st.exec[fi][0] = true;
            for v in p.functions[fi].blocks[0].params.clone() {
                s.st.known[fi][v.0 as usize] = true;
                s.st.vals[fi][v.0 as usize] = ValFact::Any;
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
    s.st
}
