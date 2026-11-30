//! Iterated Register Coalescing (George & Appel) over optimized CoreSSA, per register
//! class, using exactly the liveness/interference model enforced by
//! `beamc_core::opt::regcheck` (so the emitted `FuncRegAllocWitness` validates).
//! Values live across calls / sends / receives are pre-spilled (BEAM code keeps no
//! callee-saved registers); actual spills get stack slots, themselves coloured to share
//! slots between non-interfering values.

use std::collections::{BTreeSet, HashSet};

use beamc_core::lower_rt;
use beamc_core::opt::regcheck::{allocatable, value_in_fpr};
use beamc_core::opt::{cfg, ir};
use beamc_core::ssa::{SsaFunction, ValId};
use beamc_core::witness::{FuncRegAllocWitness, PhysLoc};
use beamc_core::Target;

pub struct Interference {
    pub edges: HashSet<(u32, u32)>,
    pub adj: Vec<Vec<u32>>,
    pub must_spill: Vec<bool>,
    pub moves: Vec<(u32, u32)>,
    pub cost: Vec<f64>,
    pub present: Vec<bool>,
}

impl Interference {
    fn add(&mut self, a: u32, b: u32) {
        if a == b {
            return;
        }
        let k = if a < b { (a, b) } else { (b, a) };
        if self.edges.insert(k) {
            self.adj[a as usize].push(b);
            self.adj[b as usize].push(a);
        }
    }

    pub fn interferes(&self, a: u32, b: u32) -> bool {
        let k = if a < b { (a, b) } else { (b, a) };
        self.edges.contains(&k)
    }
}

pub fn build_interference(f: &SsaFunction) -> Interference {
    let nv = f.val_types.len();
    let g = cfg::build(f);
    let loops = cfg::natural_loops(f, &g);
    // Exactly the verified core's liveness (`mach::validate_regalloc` checks against it), as
    // sparse sorted lists: O(blocks + instructions + live volume) instead of dense bitsets
    // cloned per instruction (Track 10A: quadratic on 2,000-clause `select_val` functions).
    let lv = lower_rt::compute_liveness(f);
    let webs = lower_rt::bs_webs_lv(f, &lv);
    let mut ig = Interference {
        edges: HashSet::new(),
        adj: vec![Vec::new(); nv],
        must_spill: vec![false; nv],
        moves: Vec::new(),
        cost: vec![0.0; nv],
        present: vec![false; nv],
    };
    // Every defined value needs a location — unreachable blocks included: the validator checks
    // every block (Track 10A: values defined only in unreachable blocks were left without a
    // location, so the whole witness was rejected with "defined value without location").
    let defs = cfg::def_sites(f);
    for (v, d) in defs.iter().enumerate() {
        if let cfg::DefSite::Param { .. } | cfg::DefSite::Instr { .. } | cfg::DefSite::Multi = d {
            ig.present[v] = true;
        }
    }
    // Reachable blocks in RPO first (move order drives coalescing), then unreachable ones.
    let mut order: Vec<usize> = g.rpo.iter().map(|&b| b as usize).collect();
    let mut in_rpo = vec![false; f.blocks.len()];
    for &b in &order {
        in_rpo[b] = true;
    }
    for (b, seen) in in_rpo.iter().enumerate() {
        if !seen {
            order.push(b);
        }
    }
    for &b in &order {
        let blk = &f.blocks[b];
        // Unreachable blocks only constrain (interference, spills): no cost, no move hints.
        let weight = if in_rpo[b] { 10f64.powi(loops.depth[b].min(6) as i32) } else { 0.0 };
        let det = lower_rt::block_live_detail(f, &lv, b);
        // moves: block args -> params
        let mut arms = Vec::new();
        if in_rpo[b] {
            ir::term_arms(&blk.term, &mut arms);
        }
        for (arm, tb) in arms {
            if let Some(args) = ir::arm_args(&blk.term, arm) {
                for (k, a) in args.iter().enumerate() {
                    ig.moves.push((a.0, f.blocks[tb.0 as usize].params[k].0));
                }
            }
        }
        let mut tmp = Vec::new();
        ir::term_uses(&blk.term, &mut tmp);
        for u in &tmp {
            ig.cost[u.0 as usize] += weight;
        }
        for (k, ins) in blk.instrs.iter().enumerate().rev() {
            let mut ds = Vec::new();
            ir::instr_defs(ins, &mut ds);
            let after = lower_rt::union_sorted(det.after(k), det.side(k));
            for d in &ds {
                ig.cost[d.0 as usize] += weight;
                for &v in &after {
                    ig.add(d.0, v.0);
                }
                for e in &ds {
                    ig.add(d.0, e.0);
                }
            }
            if ir::is_call_like_w(f, &webs, ins) {
                for &v in &after {
                    if !ds.iter().any(|d| d.0 == v.0) {
                        ig.must_spill[v.0 as usize] = true;
                    }
                }
            }
            let mut us = Vec::new();
            ir::instr_uses(ins, &mut us);
            for u in &us {
                ig.cost[u.0 as usize] += weight;
            }
        }
        let top = det.before(0);
        for p in &blk.params {
            for &v in top {
                ig.add(p.0, v.0);
            }
            for q in &blk.params {
                ig.add(p.0, q.0);
            }
        }
    }
    ig
}

// ---------------------------------------------------------------------------------
// IRC proper (one register class).

const INITIAL: u8 = 0;
const SIMPLIFY: u8 = 1;
const FREEZE: u8 = 2;
const SPILL: u8 = 3;
const SPILLED: u8 = 4;
const COALESCED: u8 = 5;
const COLORED: u8 = 6;
const SELECTED: u8 = 7;

const MV_WORK: u8 = 0;
const MV_ACTIVE: u8 = 1;
const MV_DONE: u8 = 2;

struct Irc<'a> {
    k: usize,
    ig: &'a Interference,
    nodes: Vec<u32>,
    idx: Vec<u32>,
    adj: Vec<Vec<u32>>,
    adj_set: HashSet<(u32, u32)>,
    degree: Vec<usize>,
    state: Vec<u8>,
    alias: Vec<u32>,
    moves: Vec<(u32, u32)>,
    move_state: Vec<u8>,
    move_list: Vec<Vec<usize>>,
    wl_moves: BTreeSet<usize>,
    simplify: BTreeSet<u32>,
    freeze: BTreeSet<u32>,
    spill: BTreeSet<u32>,
    select: Vec<u32>,
    color: Vec<Option<usize>>,
}

impl<'a> Irc<'a> {
    fn new(ig: &'a Interference, members: &[u32], k: usize) -> Self {
        let nv = ig.adj.len();
        let mut idx = vec![u32::MAX; nv];
        for (i, &v) in members.iter().enumerate() {
            idx[v as usize] = i as u32;
        }
        let n = members.len();
        let mut s = Irc {
            k,
            ig,
            nodes: members.to_vec(),
            idx,
            adj: vec![Vec::new(); n],
            adj_set: HashSet::new(),
            degree: vec![0; n],
            state: vec![INITIAL; n],
            alias: (0..n as u32).collect(),
            moves: Vec::new(),
            move_state: Vec::new(),
            move_list: vec![Vec::new(); n],
            wl_moves: BTreeSet::new(),
            simplify: BTreeSet::new(),
            freeze: BTreeSet::new(),
            spill: BTreeSet::new(),
            select: Vec::new(),
            color: vec![None; n],
        };
        for (i, &v) in members.iter().enumerate() {
            for &w in &ig.adj[v as usize] {
                let j = s.idx[w as usize];
                if j != u32::MAX {
                    s.add_edge(i as u32, j);
                }
            }
        }
        for &(a, b) in &ig.moves {
            let (x, y) = (s.idx[a as usize], s.idx[b as usize]);
            if x != u32::MAX && y != u32::MAX && x != y {
                let m = s.moves.len();
                s.moves.push((x, y));
                s.move_state.push(MV_WORK);
                s.move_list[x as usize].push(m);
                s.move_list[y as usize].push(m);
                s.wl_moves.insert(m);
            }
        }
        s
    }

    fn add_edge(&mut self, u: u32, v: u32) {
        if u == v {
            return;
        }
        let key = if u < v { (u, v) } else { (v, u) };
        if self.adj_set.insert(key) {
            self.adj[u as usize].push(v);
            self.adj[v as usize].push(u);
            self.degree[u as usize] += 1;
            self.degree[v as usize] += 1;
        }
    }

    fn adjacent(&self, n: u32) -> Vec<u32> {
        self.adj[n as usize]
            .iter()
            .copied()
            .filter(|&m| self.state[m as usize] != SELECTED && self.state[m as usize] != COALESCED)
            .collect()
    }

    fn node_moves(&self, n: u32) -> Vec<usize> {
        self.move_list[n as usize]
            .iter()
            .copied()
            .filter(|&m| self.move_state[m] == MV_WORK || self.move_state[m] == MV_ACTIVE)
            .collect()
    }

    fn move_related(&self, n: u32) -> bool {
        !self.node_moves(n).is_empty()
    }

    fn set_state(&mut self, n: u32, st: u8) {
        match self.state[n as usize] {
            SIMPLIFY => {
                self.simplify.remove(&n);
            }
            FREEZE => {
                self.freeze.remove(&n);
            }
            SPILL => {
                self.spill.remove(&n);
            }
            _ => {}
        }
        self.state[n as usize] = st;
        match st {
            SIMPLIFY => {
                self.simplify.insert(n);
            }
            FREEZE => {
                self.freeze.insert(n);
            }
            SPILL => {
                self.spill.insert(n);
            }
            _ => {}
        }
    }

    fn make_worklist(&mut self) {
        for n in 0..self.nodes.len() as u32 {
            if self.degree[n as usize] >= self.k {
                self.set_state(n, SPILL);
            } else if self.move_related(n) {
                self.set_state(n, FREEZE);
            } else {
                self.set_state(n, SIMPLIFY);
            }
        }
    }

    fn enable_moves(&mut self, ns: &[u32]) {
        for &n in ns {
            for m in self.node_moves(n) {
                if self.move_state[m] == MV_ACTIVE {
                    self.move_state[m] = MV_WORK;
                    self.wl_moves.insert(m);
                }
            }
        }
    }

    fn decrement_degree(&mut self, m: u32) {
        let d = self.degree[m as usize];
        self.degree[m as usize] = d.saturating_sub(1);
        if d == self.k {
            let mut ns = self.adjacent(m);
            ns.push(m);
            self.enable_moves(&ns);
            if self.state[m as usize] == SPILL {
                if self.move_related(m) {
                    self.set_state(m, FREEZE);
                } else {
                    self.set_state(m, SIMPLIFY);
                }
            }
        }
    }

    fn do_simplify(&mut self) {
        let n = *self.simplify.iter().next().unwrap();
        self.set_state(n, SELECTED);
        self.select.push(n);
        for m in self.adjacent(n) {
            self.decrement_degree(m);
        }
    }

    fn get_alias(&self, n: u32) -> u32 {
        let mut x = n;
        while self.state[x as usize] == COALESCED {
            x = self.alias[x as usize];
        }
        x
    }

    fn add_work_list(&mut self, u: u32) {
        if self.state[u as usize] == FREEZE && !self.move_related(u) && self.degree[u as usize] < self.k {
            self.set_state(u, SIMPLIFY);
        }
    }

    fn briggs(&self, u: u32, v: u32) -> bool {
        let mut seen = BTreeSet::new();
        let mut high = 0;
        for n in self.adjacent(u).into_iter().chain(self.adjacent(v)) {
            if seen.insert(n) && self.degree[n as usize] >= self.k {
                high += 1;
            }
        }
        high < self.k
    }

    fn george(&self, u: u32, v: u32) -> bool {
        // Every neighbour of v is low-degree or already adjacent to u.
        self.adjacent(v).into_iter().all(|t| {
            self.degree[t as usize] < self.k || self.adj_set.contains(&if t < u { (t, u) } else { (u, t) })
        })
    }

    fn combine(&mut self, u: u32, v: u32) {
        self.set_state(v, COALESCED);
        self.alias[v as usize] = u;
        let ml = self.move_list[v as usize].clone();
        self.move_list[u as usize].extend(ml);
        self.enable_moves(&[v]);
        for t in self.adjacent(v) {
            self.add_edge(t, u);
            self.decrement_degree(t);
        }
        if self.degree[u as usize] >= self.k && self.state[u as usize] == FREEZE {
            self.set_state(u, SPILL);
        }
    }

    fn do_coalesce(&mut self) {
        let m = *self.wl_moves.iter().next().unwrap();
        self.wl_moves.remove(&m);
        let (a, b) = self.moves[m];
        let (u, v) = (self.get_alias(a), self.get_alias(b));
        let key = if u < v { (u, v) } else { (v, u) };
        if u == v {
            self.move_state[m] = MV_DONE;
            self.add_work_list(u);
        } else if self.adj_set.contains(&key) {
            self.move_state[m] = MV_DONE;
            self.add_work_list(u);
            self.add_work_list(v);
        } else if self.george(u, v) || self.briggs(u, v) {
            self.move_state[m] = MV_DONE;
            self.combine(u, v);
            self.add_work_list(u);
        } else {
            self.move_state[m] = MV_ACTIVE;
        }
    }

    fn freeze_moves(&mut self, u: u32) {
        for m in self.node_moves(u) {
            let (x, y) = self.moves[m];
            let v = if self.get_alias(y) == self.get_alias(u) { self.get_alias(x) } else { self.get_alias(y) };
            self.move_state[m] = MV_DONE;
            self.wl_moves.remove(&m);
            if self.state[v as usize] == FREEZE && !self.move_related(v) && self.degree[v as usize] < self.k {
                self.set_state(v, SIMPLIFY);
            }
        }
    }

    fn do_freeze(&mut self) {
        let u = *self.freeze.iter().next().unwrap();
        self.set_state(u, SIMPLIFY);
        self.freeze_moves(u);
    }

    fn do_select_spill(&mut self) {
        let mut best = None;
        let mut best_score = f64::INFINITY;
        for &m in &self.spill {
            let v = self.nodes[m as usize] as usize;
            let score = (self.ig.cost[v] + 1.0) / (self.degree[m as usize].max(1) as f64);
            if score < best_score {
                best_score = score;
                best = Some(m);
            }
        }
        let m = best.unwrap();
        self.set_state(m, SIMPLIFY);
        self.freeze_moves(m);
    }

    fn run(&mut self) {
        self.make_worklist();
        loop {
            if !self.simplify.is_empty() {
                self.do_simplify();
            } else if !self.wl_moves.is_empty() {
                self.do_coalesce();
            } else if !self.freeze.is_empty() {
                self.do_freeze();
            } else if !self.spill.is_empty() {
                self.do_select_spill();
            } else {
                break;
            }
        }
        while let Some(n) = self.select.pop() {
            let mut ok = vec![true; self.k];
            for &w in &self.adj[n as usize] {
                let a = self.get_alias(w);
                if self.state[a as usize] == COLORED {
                    if let Some(c) = self.color[a as usize] {
                        ok[c] = false;
                    }
                }
            }
            match ok.iter().position(|&x| x) {
                Some(c) => {
                    self.state[n as usize] = COLORED;
                    self.color[n as usize] = Some(c);
                }
                None => self.state[n as usize] = SPILLED,
            }
        }
        for n in 0..self.nodes.len() {
            if self.state[n] == COALESCED {
                let a = self.get_alias(n as u32) as usize;
                self.color[n] = self.color[a];
            }
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RegAllocStats {
    pub values: u32,
    pub in_regs: u32,
    pub spilled: u32,
    pub coalesced_moves: u32,
    pub total_moves: u32,
}

pub fn allocate_function(f: &SsaFunction, target: Target) -> (FuncRegAllocWitness, RegAllocStats) {
    // The witness is validated against the *lowered* function, whose V4 `split_wide_ops`
    // rewrites every >16-operand `Prim` into chained chunks with fresh intermediate values
    // (the other V4 rewrites only add `RedsCheck` / `HeapCheck`, which define nothing).
    // Allocating on the unsplit function left those values without a location, so the whole
    // witness was rejected ("defined value without location": 68 Elixir stdlib + 8 cowlib
    // functions, and `Plug.Debugger.template_html/1` fell back to linear scan). Fresh values
    // and instruction shapes do not depend on the `all` atom id, so `0` is fine here.
    let split;
    let f = if lower_rt::has_wide_ops(f) {
        split = lower_rt::split_wide_ops(f, 0);
        &split
    } else {
        f
    };
    let ig = build_interference(f);
    let nv = f.val_types.len();
    let mut loc: Vec<Option<PhysLoc>> = vec![None; nv];
    let mut stats = RegAllocStats::default();
    for fp in [false, true] {
        let regs = allocatable(target, fp);
        let members: Vec<u32> = (0..nv as u32)
            .filter(|&v| ig.present[v as usize] && !ig.must_spill[v as usize] && value_in_fpr(f.val_types[v as usize]) == fp)
            .collect();
        let mut irc = Irc::new(&ig, &members, regs.len());
        irc.run();
        for (i, &v) in members.iter().enumerate() {
            if let Some(c) = irc.color[i] {
                loc[v as usize] = Some(PhysLoc::Reg(regs[c]));
            }
        }
    }
    // Spill-slot colouring for everything without a register.
    let mut slot_of: Vec<Option<u32>> = vec![None; nv];
    let mut nslots = 0u32;
    for v in 0..nv {
        if ig.present[v] && loc[v].is_none() {
            let mut used = BTreeSet::new();
            for &w in &ig.adj[v] {
                if let Some(s) = slot_of[w as usize] {
                    used.insert(s);
                }
            }
            let s = (0..).find(|s| !used.contains(s)).unwrap();
            slot_of[v] = Some(s);
            nslots = nslots.max(s + 1);
            loc[v] = Some(PhysLoc::SpillSlot((s * 8) as i32));
        }
    }
    let frame_size = (nslots * 8).div_ceil(16) * 16;
    let mut assignments = Vec::new();
    for (v, l) in loc.iter().enumerate() {
        if let Some(l) = l {
            assignments.push((ValId(v as u32), *l));
            stats.values += 1;
            match l {
                PhysLoc::Reg(_) => stats.in_regs += 1,
                PhysLoc::SpillSlot(_) => stats.spilled += 1,
            }
        }
    }
    for &(a, b) in &ig.moves {
        stats.total_moves += 1;
        if loc[a as usize].is_some() && loc[a as usize] == loc[b as usize] {
            stats.coalesced_moves += 1;
        }
    }
    (FuncRegAllocWitness { func: f.id, frame_size, assignments }, stats)
}
