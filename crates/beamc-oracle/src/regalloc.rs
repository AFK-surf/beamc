//! Iterated Register Coalescing (George & Appel) over optimized CoreSSA, per register
//! class, using exactly the liveness/interference model enforced by
//! `beamc_core::opt::regcheck` (so the emitted `FuncRegAllocWitness` validates).
//! Values live across calls / sends / receives are pre-spilled (BEAM code keeps no
//! callee-saved registers); actual spills get stack slots, themselves coloured to share
//! slots between non-interfering values.

use std::collections::{BTreeSet, HashSet};

use beamc_core::lower_rt;
use beamc_core::mach::{alloc_gprs_ordered, csr_regs, reg_info};
use beamc_core::opt::regcheck::{allocatable, value_in_fpr};
use beamc_core::opt::{cfg, ir};
use beamc_core::ssa::{SsaFunction, SsaInstr, SsaTerm, ValId};
use beamc_core::witness::{FuncRegAllocWitness, PhysLoc};
use beamc_core::Target;

pub struct Interference {
    pub edges: HashSet<(u32, u32)>,
    pub adj: Vec<Vec<u32>>,
    pub must_spill: Vec<bool>,
    pub crosses_call: Vec<bool>,
    pub access_count: Vec<u32>,
    pub moves: Vec<(u32, u32)>,
    pub cost: Vec<f64>,
    pub present: Vec<bool>,
    block_weights: Vec<u32>,
    exit_count: u32,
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
        crosses_call: vec![false; nv],
        access_count: vec![0; nv],
        moves: Vec::new(),
        cost: vec![0.0; nv],
        present: vec![false; nv],
        block_weights: vec![0; f.blocks.len()],
        exit_count: 0,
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
        if in_rpo[b] {
            ig.block_weights[b] = if b != 0 && matches!(blk.term, SsaTerm::Raise { .. } | SsaTerm::Unreachable) {
                1
            } else {
                4 << loops.depth[b].min(6)
            };
        }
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
        if in_rpo[b]
            && matches!(
                blk.term,
                SsaTerm::Return(_)
                    | SsaTerm::TailCallDirect { .. }
                    | SsaTerm::TailCallApply { .. }
                    | SsaTerm::TailCallFun { .. }
            )
        {
            ig.exit_count = ig.exit_count.saturating_add(1);
        }
        let mut tmp = Vec::new();
        ir::term_uses(&blk.term, &mut tmp);
        for u in &tmp {
            ig.cost[u.0 as usize] += weight;
            if in_rpo[b] {
                ig.access_count[u.0 as usize] = ig.access_count[u.0 as usize].saturating_add(1);
            }
        }
        for (k, ins) in blk.instrs.iter().enumerate().rev() {
            let mut ds = Vec::new();
            ir::instr_defs(ins, &mut ds);
            let after = lower_rt::union_sorted(det.after(k), det.side(k));
            for d in &ds {
                ig.cost[d.0 as usize] += weight;
                if in_rpo[b] {
                    ig.access_count[d.0 as usize] = ig.access_count[d.0 as usize].saturating_add(1);
                }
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
                        let vi = v.0 as usize;
                        ig.crosses_call[vi] = true;
                        // Unboxed F64 (caller-saved FPRs) and BinaryMatchBase webs must spill.
                        if value_in_fpr(f.val_types[vi])
                            || webs.of(v) != lower_rt::BS_WEB_NONE
                        {
                            ig.must_spill[vi] = true;
                        }
                    }
                }
            }
            let mut us = Vec::new();
            ir::instr_uses(ins, &mut us);
            for u in &us {
                ig.cost[u.0 as usize] += weight;
                if in_rpo[b] {
                    ig.access_count[u.0 as usize] = ig.access_count[u.0 as usize].saturating_add(1);
                }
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

struct RegisterPreference {
    value: ValId,
    register: u8,
    weight: u32,
}

fn abi_preferences(f: &SsaFunction, target: Target, weights: &[u32]) -> Vec<RegisterPreference> {
    let abi = reg_info(target);
    let constants = lower_rt::const_table(f);
    let mut preferences = Vec::new();
    let mut add = |values: &[ValId], registers: &[u8], weight| {
        preferences.extend(values.iter().zip(registers).filter_map(|(&value, &register)| {
            // Call and return moves materialize known constants in the
            // requested register regardless of the witness assignment.
            constants[value.0 as usize].is_none().then_some(RegisterPreference { value, register, weight })
        }));
    };
    if let Some(entry) = f.blocks.first() {
        add(&entry.params, abi.args, 4);
    }
    for (block, &weight) in f.blocks.iter().zip(weights) {
        if weight == 0 {
            continue;
        }
        for instruction in &block.instrs {
            match instruction {
                SsaInstr::CallDirect { args, dsts, .. } => {
                    add(args, abi.args, weight);
                    add(dsts, abi.rets, weight);
                }
                SsaInstr::CallBif { dst, .. }
                | SsaInstr::CallApply { dst, .. }
                | SsaInstr::CallFun { dst, .. }
                | SsaInstr::Send { dst, .. } => {
                    add(std::slice::from_ref(dst), &abi.rets[..1], weight);
                }
                _ => {}
            }
        }
        match &block.term {
            SsaTerm::TailCallDirect { args, .. } => add(args, abi.args, weight),
            SsaTerm::Return(values) => add(values, abi.rets, weight),
            _ => {}
        }
    }
    preferences
}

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

    fn final_aliases(&self) -> Vec<usize> {
        let mut roots = vec![usize::MAX; self.nodes.len()];
        for node in 0..roots.len() {
            let mut root = node;
            while self.state[root] == COALESCED && roots[root] == usize::MAX {
                root = self.alias[root] as usize;
            }
            if roots[root] != usize::MAX {
                root = roots[root];
            }
            let mut member = node;
            while roots[member] == usize::MAX {
                roots[member] = root;
                member = self.alias[member] as usize;
            }
        }
        roots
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

    /// Recolor complete alias groups in the existing coloring. A preference
    /// can only replace an assigned color, so it cannot create a spill.
    fn prefer_colors(&mut self, preferences: &[RegisterPreference], regs: &[u8], roots: &[usize]) {
        if preferences.is_empty() {
            return;
        }
        // The register sets have at most 32 colors. One bit per color keeps
        // the interference scan independent of the number of preferences.
        let mut color_of_register = [usize::MAX; 32];
        for (color, &register) in regs.iter().enumerate() {
            color_of_register[register as usize] = color;
        }
        let mut weights = vec![[0u32; 32]; self.nodes.len()];
        let mut color_weights = [[0u32; 32]; 32];
        for preference in preferences {
            let node = self.idx[preference.value.0 as usize];
            let color = color_of_register[preference.register as usize];
            if node != u32::MAX && color != usize::MAX {
                let root = roots[node as usize];
                if let Some(current) = self.color[root] {
                    let weight = &mut weights[root][color];
                    *weight = weight.saturating_add(preference.weight);
                    let total = &mut color_weights[current][color];
                    *total = total.saturating_add(preference.weight);
                }
            }
        }
        // A bijection can free ABI colors that were blocked by neighbors.
        // Exchanging complete color classes preserves every interference
        // constraint and retains the benefit of already coalesced edges.
        let mut mapping: [usize; 32] = std::array::from_fn(|i| i);
        for a in 0..self.k {
            for b in a + 1..self.k {
                let (ac, bc) = (mapping[a], mapping[b]);
                let before = u64::from(color_weights[a][ac]) + u64::from(color_weights[b][bc]);
                let after = u64::from(color_weights[a][bc]) + u64::from(color_weights[b][ac]);
                if after > before {
                    mapping.swap(a, b);
                }
            }
        }
        for color in self.color.iter_mut().flatten() {
            *color = mapping[*color];
        }
        // The coalescer merges edges only to nodes still in its worklists.
        // Recoloring must also see original edges to nodes simplified earlier.
        let mut next_member = vec![None; roots.len()];
        for (member, &root) in roots.iter().enumerate() {
            if member != root {
                next_member[member] = next_member[root];
                next_member[root] = Some(member);
            }
        }
        for (node, mut weight) in weights.into_iter().enumerate() {
            let Some(current) = self.color[node] else {
                continue;
            };
            if !weight.iter().any(|&w| w != 0) {
                continue;
            }
            for &edge in &self.move_list[node] {
                let (a, b) = self.moves[edge];
                let other = if roots[a as usize] == node { b } else { a };
                let peer = roots[other as usize];
                if peer != node {
                    if let Some(color) = self.color[peer] {
                        weight[color] = weight[color].saturating_add(1);
                    }
                }
            }
            let mut occupied = 0u32;
            for member in std::iter::successors(Some(node), |&member| next_member[member]) {
                for &other in &self.adj[member] {
                    let peer = roots[other as usize];
                    if let Some(color) = self.color[peer] {
                        occupied |= 1 << color;
                    }
                }
            }
            let mut best = current;
            for (color, &score) in weight.iter().take(self.k).enumerate() {
                if occupied & (1 << color) == 0 && score > weight[best] {
                    best = color;
                }
            }
            self.color[node] = Some(best);
        }
    }

    fn run(&mut self, preferences: &[RegisterPreference], regs: &[u8]) {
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
        let roots = self.final_aliases();
        self.prefer_colors(preferences, regs, &roots);
        for (node, root) in roots.into_iter().enumerate() {
            self.color[node] = self.color[root];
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

fn uf_find(parent: &mut [u32], mut x: u32) -> u32 {
    while parent[x as usize] != x {
        let p = parent[x as usize];
        parent[x as usize] = parent[p as usize];
        x = p;
    }
    x
}

/// Coalescing, cost-ordered spill-slot colouring for all values without a register:
/// 1. Coalesces non-interfering spill-to-spill block-edge moves so Y-register chains share one
///    stack slot instead of emitting `Load [sp+a]; Store [sp+b]` on every edge.
/// 2. Colours coalesced spill classes in descending total `ig.cost` order so the hottest slots
///    claim low offsets (`0..120`, x86-64 `disp8` instead of `disp32`).
///
/// Returns the number of allocated 8-byte spill slots.
fn color_spill_slots(ig: &Interference, constants: &[Option<u64>], loc: &mut [Option<PhysLoc>]) -> u32 {
    const MAX_SPILL_CLASS: usize = 64;
    let nv = loc.len();
    let mut spill_id = vec![u32::MAX; nv];
    let mut spilled_nodes = Vec::new();
    for v in 0..nv {
        if ig.present[v] && loc[v].is_none() {
            spill_id[v] = spilled_nodes.len() as u32;
            spilled_nodes.push(v as u32);
        }
    }
    let ns = spilled_nodes.len();
    if ns == 0 {
        return 0;
    }
    let mut parent: Vec<u32> = (0..ns as u32).collect();
    let mut members: Vec<Vec<u32>> = Vec::with_capacity(ns);
    let mut class_cost: Vec<f64> = Vec::with_capacity(ns);
    for &v in &spilled_nodes {
        members.push(vec![v]);
        // Rematerialized immediate constants do not touch their stack slot at runtime, so
        // give them zero priority and let real Y-registers claim low `disp8` offsets first.
        let c = if constants.get(v as usize).and_then(|x| *x).is_some() {
            0.0
        } else {
            ig.cost[v as usize]
        };
        class_cost.push(c);
    }
    // Aggregate candidate spill-to-spill moves deterministically by `(min(a,b), max(a,b))`.
    let mut spill_moves: Vec<(u32, u32)> = ig
        .moves
        .iter()
        .filter_map(|&(a, b)| {
            if a != b
                && spill_id[a as usize] != u32::MAX
                && spill_id[b as usize] != u32::MAX
                && !ig.interferes(a, b)
            {
                Some(if a < b { (a, b) } else { (b, a) })
            } else {
                None
            }
        })
        .collect();
    spill_moves.sort_unstable();
    let mut weighted_moves: Vec<(u64, u32, u32)> = Vec::new();
    let mut i = 0;
    while i < spill_moves.len() {
        let pair = spill_moves[i];
        let mut count = 1u32;
        while i + 1 < spill_moves.len() && spill_moves[i + 1] == pair {
            count += 1;
            i += 1;
        }
        let w = (ig.cost[pair.0 as usize].min(ig.cost[pair.1 as usize]) * f64::from(count))
            .max(0.0)
            .to_bits();
        weighted_moves.push((w, pair.0, pair.1));
        i += 1;
    }
    weighted_moves.sort_unstable_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.cmp(&b.2))
    });
    for &(_, a, b) in &weighted_moves {
        let ra = uf_find(&mut parent, spill_id[a as usize]);
        let rb = uf_find(&mut parent, spill_id[b as usize]);
        if ra == rb {
            continue;
        }
        let (dst, src) = if ra < rb { (ra, rb) } else { (rb, ra) };
        if members[dst as usize].len() + members[src as usize].len() > MAX_SPILL_CLASS {
            continue;
        }
        let mut conflict = false;
        'check: for &x in &members[dst as usize] {
            for &y in &members[src as usize] {
                if ig.interferes(x, y) {
                    conflict = true;
                    break 'check;
                }
            }
        }
        if conflict {
            continue;
        }
        parent[src as usize] = dst;
        class_cost[dst as usize] += class_cost[src as usize];
        let moved = std::mem::take(&mut members[src as usize]);
        members[dst as usize].extend(moved);
    }
    let mut spill_roots: Vec<u32> = (0..ns as u32)
        .filter(|&si| parent[si as usize] == si)
        .collect();
    spill_roots.sort_unstable_by(|&a, &b| {
        class_cost[b as usize]
            .max(0.0)
            .to_bits()
            .cmp(&class_cost[a as usize].max(0.0).to_bits())
            .then_with(|| spilled_nodes[a as usize].cmp(&spilled_nodes[b as usize]))
    });
    let mut slot_of: Vec<Option<u32>> = vec![None; nv];
    let mut nslots = 0u32;
    let mut used = BTreeSet::new();
    for root in spill_roots {
        used.clear();
        for &m in &members[root as usize] {
            for &w in &ig.adj[m as usize] {
                if let Some(s) = slot_of[w as usize] {
                    used.insert(s);
                }
            }
        }
        let s = (0..).find(|s| !used.contains(s)).unwrap();
        nslots = nslots.max(s + 1);
        let slot_loc = PhysLoc::SpillSlot((s * 8) as i32);
        for &m in &members[root as usize] {
            slot_of[m as usize] = Some(s);
            loc[m as usize] = Some(slot_loc);
        }
    }
    nslots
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
    let preferences = abi_preferences(f, target, &ig.block_weights);
    let constants = lower_rt::const_table(f);
    let nv = f.val_types.len();
    let mut loc: Vec<Option<PhysLoc>> = vec![None; nv];
    let mut stats = RegAllocStats::default();

    // 1. Cross-call GPRs -> canonical callee-saved GPRs (CSRs), gated by prologue/epilogue cost.
    let csrs = csr_regs(target);
    let csr_members: Vec<u32> = (0..nv as u32)
        .filter(|&v| {
            let vi = v as usize;
            ig.present[vi]
                && ig.crosses_call[vi]
                && !ig.must_spill[vi]
                && !value_in_fpr(f.val_types[vi])
                && constants[vi].is_none()
        })
        .collect();
    if !csr_members.is_empty() && !csrs.is_empty() {
        let mut irc = Irc::new(&ig, &csr_members, csrs.len());
        irc.run(&[], csrs);
        let mut csr_accesses = vec![0u32; csrs.len()];
        let mut csr_in_loop = vec![false; csrs.len()];
        for (i, &v) in csr_members.iter().enumerate() {
            if let Some(c) = irc.color[i] {
                let vi = v as usize;
                csr_accesses[c] = csr_accesses[c].saturating_add(ig.access_count[vi]);
                if ig.cost[vi] > 10.0 {
                    csr_in_loop[c] = true;
                }
            }
        }
        // Only enable a CSR when its saved memory accesses beat prologue save + per-exit restore.
        let exit_cost = (1 + ig.exit_count.max(1)) * 2;
        let access_weight = match target {
            Target::LinuxX86_64 => 5,
            Target::LinuxAArch64 | Target::MacOSAArch64 => 4,
        };
        for (i, &v) in csr_members.iter().enumerate() {
            if let Some(c) = irc.color[i] {
                let profitable = csr_in_loop[c]
                    || (csr_accesses[c] >= 2 && csr_accesses[c].saturating_mul(access_weight) > exit_cost);
                if profitable {
                    loc[v as usize] = Some(PhysLoc::Reg(csrs[c]));
                }
            }
        }
    }

    // 2. Non-cross-call GPRs -> caller-saved GPRs (preserves zero-frame leaf functions).
    let ordered_gprs = alloc_gprs_ordered(target);
    let caller_gprs = &ordered_gprs[..ordered_gprs.len() - csrs.len()];
    let gpr_members: Vec<u32> = (0..nv as u32)
        .filter(|&v| {
            let vi = v as usize;
            ig.present[vi]
                && !ig.crosses_call[vi]
                && !ig.must_spill[vi]
                && !value_in_fpr(f.val_types[vi])
        })
        .collect();
    if !gpr_members.is_empty() {
        let mut irc = Irc::new(&ig, &gpr_members, caller_gprs.len());
        irc.run(&preferences, caller_gprs);
        for (i, &v) in gpr_members.iter().enumerate() {
            if let Some(c) = irc.color[i] {
                loc[v as usize] = Some(PhysLoc::Reg(caller_gprs[c]));
            }
        }
    }

    // 3. Unboxed F64 values -> caller-saved FPRs.
    let fprs = allocatable(target, true);
    let fpr_members: Vec<u32> = (0..nv as u32)
        .filter(|&v| {
            let vi = v as usize;
            ig.present[vi] && !ig.must_spill[vi] && value_in_fpr(f.val_types[vi])
        })
        .collect();
    if !fpr_members.is_empty() {
        let mut irc = Irc::new(&ig, &fpr_members, fprs.len());
        irc.run(&[], fprs);
        for (i, &v) in fpr_members.iter().enumerate() {
            if let Some(c) = irc.color[i] {
                loc[v as usize] = Some(PhysLoc::Reg(fprs[c]));
            }
        }
    }

    let nslots = color_spill_slots(&ig, &constants, &mut loc);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recoloring_checks_edges_to_simplified_alias_neighbors() {
        let mut graph = Interference {
            edges: HashSet::new(),
            adj: vec![Vec::new(); 3],
            must_spill: vec![false; 3],
            crosses_call: vec![false; 3],
            access_count: vec![0; 3],
            moves: vec![(0, 1)],
            cost: vec![0.0; 3],
            present: vec![true; 3],
            block_weights: Vec::new(),
            exit_count: 1,
        };
        // Simplify node 2 before coalescing node 1 into node 0. Their
        // interference then appears only on the original member's adjacency.
        graph.add(1, 2);
        let mut irc = Irc::new(&graph, &[0, 1, 2], 2);
        irc.run(&[
            RegisterPreference { value: ValId(0), register: 1, weight: 4 },
            RegisterPreference { value: ValId(2), register: 1, weight: 8 },
        ], &[0, 1]);
        assert_eq!(irc.color, [Some(0), Some(0), Some(1)]);
    }

    #[test]
    fn spill_slot_coalescing_merges_non_interfering_chain_and_respects_conflicts() {
        // Values 0, 1, 2 form a non-interfering move chain (0 -> 1 -> 2), while value 3
        // interferes with 0 and 2 (and has a move edge with 2 that MUST NOT coalesce).
        // Value 4 interferes with 0..=3 and has much higher cost, so it claims slot 0.
        let mut ig = Interference {
            edges: HashSet::new(),
            adj: vec![Vec::new(); 5],
            must_spill: vec![true; 5],
            crosses_call: vec![false; 5],
            access_count: vec![0; 5],
            moves: vec![(0, 1), (1, 2), (2, 3)],
            cost: vec![1.0, 1.0, 1.0, 1.0, 100.0],
            present: vec![true; 5],
            block_weights: Vec::new(),
            exit_count: 1,
        };
        ig.add(0, 3);
        ig.add(2, 3);
        for v in 0..4 {
            ig.add(v, 4);
        }
        let mut loc = vec![None; 5];
        let nslots = color_spill_slots(&ig, &[], &mut loc);
        assert_eq!(nslots, 3);
        // Hottest spilled value (4) claims lowest offset 0 (disp8 priority).
        assert_eq!(loc[4], Some(PhysLoc::SpillSlot(0)));
        // Chain 0 -> 1 -> 2 shares one spill slot.
        assert_eq!(loc[0], loc[1]);
        assert_eq!(loc[1], loc[2]);
        // Conflicting value 3 gets a distinct slot from the chain and from 4.
        assert_ne!(loc[3], loc[2]);
        assert_ne!(loc[3], loc[4]);
    }

    #[test]
    fn spill_slot_coalescing_prevents_transitive_interference() {
        // 0 -> 1 (high weight) and 1 -> 2 (low weight), while 0 interferes with 2.
        // Coalescing must merge (0, 1) and refuse to merge 2 into {0, 1}.
        let mut ig = Interference {
            edges: HashSet::new(),
            adj: vec![Vec::new(); 3],
            must_spill: vec![true; 3],
            crosses_call: vec![false; 3],
            access_count: vec![0; 3],
            moves: vec![(0, 1), (1, 2)],
            cost: vec![50.0, 50.0, 5.0],
            present: vec![true; 3],
            block_weights: Vec::new(),
            exit_count: 1,
        };
        ig.add(0, 2);
        let mut loc = vec![None; 3];
        let nslots = color_spill_slots(&ig, &[], &mut loc);
        assert_eq!(nslots, 2);
        assert_eq!(loc[0], Some(PhysLoc::SpillSlot(0)));
        assert_eq!(loc[1], Some(PhysLoc::SpillSlot(0)));
        assert_eq!(loc[2], Some(PhysLoc::SpillSlot(8)));
    }

    #[test]
    fn rematerialized_spilled_constants_yield_low_disp8_slots_to_real_spills() {
        // v0, v1 live in registers (testing dense spill indexing);
        // v2 is a spilled constant with high raw cost; v3 is a real spilled value interfering
        // with v2. v3 must claim SpillSlot(0) ahead of v2.
        let mut ig = Interference {
            edges: HashSet::new(),
            adj: vec![Vec::new(); 4],
            must_spill: vec![false, false, true, true],
            crosses_call: vec![false; 4],
            access_count: vec![0; 4],
            moves: Vec::new(),
            cost: vec![10.0, 10.0, 500.0, 5.0],
            present: vec![true; 4],
            block_weights: Vec::new(),
            exit_count: 1,
        };
        ig.add(2, 3);
        let mut loc = vec![Some(PhysLoc::Reg(0)), Some(PhysLoc::Reg(1)), None, None];
        let constants = vec![None, None, Some(0x3b), None];
        let nslots = color_spill_slots(&ig, &constants, &mut loc);
        assert_eq!(nslots, 2);
        assert_eq!(loc[3], Some(PhysLoc::SpillSlot(0)));
        assert_eq!(loc[2], Some(PhysLoc::SpillSlot(8)));
    }
}
