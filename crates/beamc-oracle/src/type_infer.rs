//! Whole-program interprocedural range / shape inference (conditional constant
//! propagation over the closed-world call graph). Uses the *same* transfer functions as
//! the `beamc-core` checker, so a converged fixpoint is accepted by `facts::check`;
//! widening jumps to thresholds collected from compare constants and `Type` chunk bounds.
//! `fine` does it with the types a proof of memory safety needs.

pub mod fine;

use std::collections::HashMap;
use std::sync::Mutex;

use beamc_core::opt::cfg::{self, DefSite};
use beamc_core::opt::{facts, ir};

use beamc_core::ssa::{BlockId, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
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
    let mut v = Vec::with_capacity(8 + seeds.len());
    v.extend_from_slice(&[facts::FIX_MIN, -1, 0, 1, facts::FIX_MAX]);
    for f in &p.functions {
        push_function_constants(f, &mut v);
    }
    push_seeds(seeds, &mut v);
    v.sort_unstable();
    v.dedup();
    v
}

fn push_function_constants(f: &SsaFunction, v: &mut Vec<i64>) {
    for b in &f.blocks {
        for i in &b.instrs {
            if let SsaInstr::ConstSmall { val, .. } = i {
                for d in [-1i64, 0, 1] {
                    if let Some(x) = val.checked_add(d) {
                        if (facts::FIX_MIN..=facts::FIX_MAX).contains(&x) {
                            v.push(x);
                        }
                    }
                }
            }
        }
    }
}

fn push_seeds(seeds: &[i64], v: &mut Vec<i64>) {
    for &x in seeds {
        if (facts::FIX_MIN..=facts::FIX_MAX).contains(&x) {
            v.push(x);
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
    let mut v = Vec::with_capacity(8 + seeds.len() + module_seeds.len());
    v.extend_from_slice(&[facts::FIX_MIN, -1, 0, 1, facts::FIX_MAX]);
    push_function_constants(f, &mut v);
    push_seeds(seeds, &mut v);
    push_seeds(module_seeds, &mut v);
    v.sort_unstable();
    v.dedup();
    v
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

impl Csr<u32> {
    /// Group `(key, source_idx)` where `lists` yields the keys owned by `source_idx = 0..`.
    fn build_from_keys<'x>(n: usize, lists: impl Iterator<Item = &'x [u32]> + Clone) -> Csr<u32> {
        let mut start = vec![0u32; n + 1];
        for l in lists.clone() {
            for &k in l {
                start[k as usize + 1] += 1;
            }
        }
        for k in 0..n {
            start[k + 1] += start[k];
        }
        let mut fill = start.clone();
        let mut items = vec![0u32; start[n] as usize];
        for (src, l) in lists.enumerate() {
            let src = src as u32;
            for &k in l {
                items[fill[k as usize] as usize] = src;
                fill[k as usize] += 1;
            }
        }
        Csr { start, items }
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
    // Pass 0 counts; `seen` dedupes a value read twice by one block.
    for (b, &p) in pos.iter().enumerate() {
        if p == NONE {
            continue;
        }
        let lo = bi.ins_vals[bi.ins_base[b] as usize] as usize;
        let hi = if b + 1 < nb {
            bi.ins_vals[bi.ins_base[b + 1] as usize] as usize
        } else {
            bi.vals.len()
        };
        let tl = bi.term_vals[b] as usize;
        let th = bi.term_vals[b + 1] as usize;
        for &v in bi.vals[lo..hi].iter().chain(bi.tvals[tl..th].iter()) {
            let v = v as usize;
            if seen[v] == b as u32 {
                continue;
            }
            seen[v] = b as u32;
            start[v] += 1;
        }
    }
    let mut acc = 0u32;
    for c in start.iter_mut() {
        let n = *c;
        *c = acc;
        acc += n;
    }
    let mut users = vec![0u32; acc as usize];
    seen.fill(NONE);
    let mut fill = start.clone();
    // Pass 1 fills.
    for (b, &p) in pos.iter().enumerate() {
        if p == NONE {
            continue;
        }
        let lo = bi.ins_vals[bi.ins_base[b] as usize] as usize;
        let hi = if b + 1 < nb {
            bi.ins_vals[bi.ins_base[b + 1] as usize] as usize
        } else {
            bi.vals.len()
        };
        let tl = bi.term_vals[b] as usize;
        let th = bi.term_vals[b + 1] as usize;
        for &v in bi.vals[lo..hi].iter().chain(bi.tvals[tl..th].iter()) {
            let v = v as usize;
            if seen[v] == b as u32 {
                continue;
            }
            seen[v] = b as u32;
            users[fill[v] as usize] = p;
            fill[v] += 1;
        }
    }
    start[nv] = users.len() as u32;
    bi.users_start = start;
    bi.users = users;
}

/// Bitset over RPO positions; stores the first 64 blocks inline to avoid a heap
/// allocation for the ~99% of functions with <= 64 blocks.
struct PendingBits {
    first: u64,
    rest: Vec<u64>,
}

impl PendingBits {
    fn all_set(n: usize) -> Self {
        let first = if n == 0 {
            0
        } else if n >= 64 {
            !0u64
        } else {
            (1u64 << n) - 1
        };
        let rest_words = n.saturating_sub(64).div_ceil(64);
        let mut rest = vec![!0u64; rest_words];
        if let Some(last) = rest.last_mut() {
            let rem = (n - 64) & 63;
            if rem != 0 {
                *last = (1u64 << rem) - 1;
            }
        }
        Self { first, rest }
    }

    #[inline]
    fn set(&mut self, p: u32) {
        let w = (p >> 6) as usize;
        let bit = 1u64 << (p & 63);
        if w == 0 {
            self.first |= bit;
        } else {
            self.rest[w - 1] |= bit;
        }
    }

    #[inline]
    fn clear(&mut self, p: u32) {
        let w = (p >> 6) as usize;
        let mask = !(1u64 << (p & 63));
        if w == 0 {
            self.first &= mask;
        } else {
            self.rest[w - 1] &= mask;
        }
    }

    #[inline]
    fn next_from(&self, r: usize) -> u32 {
        let mut w = r >> 6;
        if w == 0 {
            let bits = self.first & (!0u64 << (r & 63));
            if bits != 0 {
                return bits.trailing_zeros();
            }
            w = 1;
        }
        let mut ri = w - 1;
        if ri >= self.rest.len() {
            return NONE;
        }
        let mut bits = if w == (r >> 6) {
            self.rest[ri] & (!0u64 << (r & 63))
        } else {
            self.rest[ri]
        };
        loop {
            if bits != 0 {
                return ((ri + 1) as u32) * 64 + bits.trailing_zeros();
            }
            ri += 1;
            if ri >= self.rest.len() {
                return NONE;
            }
            bits = self.rest[ri];
        }
    }
}

/// Per-return-slot join counter; stores slot 0 inline so single-return functions avoid a heap
/// allocation. Saturates at `u8::MAX` (well above `WIDEN_AFTER`).
struct RetCounts {
    first: u8,
    rest: Vec<u8>,
}

impl RetCounts {
    fn new(nr: usize) -> Self {
        Self {
            first: 0,
            rest: if nr > 1 { vec![0u8; nr - 1] } else { Vec::new() },
        }
    }

    #[inline]
    fn bump(&mut self, k: usize) -> u8 {
        let slot = if k == 0 {
            &mut self.first
        } else {
            &mut self.rest[k - 1]
        };
        *slot = slot.saturating_add(1);
        *slot
    }
}

/// Per-function local solver state, mutated exclusively by whichever worker owns `fi` in a
/// bulk-synchronous parallel round.
struct FuncState {
    vals: Vec<ValFact>,
    known: Vec<bool>,
    rets: Vec<ValFact>,
    rets_known: Vec<bool>,
    exec: Vec<bool>,
    /// Per-value `(vstamp, widen_count)` packed into one allocation for cache locality.
    vmeta: Vec<(u32, u8)>,
    ret_counts: RetCounts,
    /// Local change clock for `vmeta[*].0` / `btime[*].0`.
    vclock: u32,
    /// Per-block `(bstamp, bround)`: local clock and BSP round + 1 when block `b` last ran.
    btime: Vec<(u32, u32)>,
    /// Blocks to visit (Track 10B), a bitset over RPO positions.
    pending: PendingBits,
    defs: Vec<DefSite>,
    rpo: Vec<u32>,
    inputs: Inputs,
    /// Per-function widening thresholds, computed lazily on the first widen.
    thresholds: Vec<i64>,
}

/// Reusable scratch buffers for `FuncState::run_local` (one per worker per round).
struct RunScratch {
    out: Vec<ValFact>,
    ds: Vec<ValId>,
    arms: Vec<(u32, BlockId)>,
}

impl RunScratch {
    fn new() -> Self {
        Self {
            out: Vec::new(),
            ds: Vec::new(),
            arms: Vec::new(),
        }
    }
}

/// Cross-function effects collected by a worker for a contiguous chunk of `frontier`,
/// merged deterministically in ascending `fi` order at the end of the round.
#[derive(Default)]
struct ChunkOut {
    /// Functions in this chunk whose return facts changed.
    ret_changed: Vec<u32>,
    /// Outgoing `(callee, args_start, args_len)` to non-root callees.
    calls: Vec<(u32, u32, u32)>,
    /// Flat argument facts referenced by `calls`.
    call_args: Vec<ValFact>,
}

impl FuncState {
    fn touch_val(&mut self, i: usize) {
        self.vclock += 1;
        self.vmeta[i].0 = self.vclock;
        let bi = &self.inputs;
        for &p in &bi.users[bi.users_start[i] as usize..bi.users_start[i + 1] as usize] {
            self.pending.set(p);
        }
    }

    fn next_pending(&self, r: usize) -> u32 {
        self.pending.next_from(r)
    }

    fn changed_since(
        &self,
        vals: &[u32],
        callee: u32,
        since_v: u32,
        since_r: u32,
        rstamp: &[u32],
    ) -> bool {
        for &v in vals {
            if self.vmeta[v as usize].0 >= since_v {
                return true;
            }
        }
        callee != NONE && rstamp[callee as usize] >= since_r
    }

    /// Soundness invariant: every `known[v]` (`false -> true`) or `vals[v]` change (including
    /// `Solver::repair`) goes through `touch_val(v)`, stamping `vmeta[v].0 = self.vclock >= since_v`,
    /// and the lattice is monotonic (`facts::leq(x, join/widen(old, x))` always holds). Thus when
    /// `since_v != 0` and no arg has `vmeta[a].0 >= since_v`, either `!known_all(args)` still holds
    /// or the exact same argument facts were already recorded on an earlier visit.
    #[inline]
    fn args_changed_since(&self, args: &[ValId], since_v: u32) -> bool {
        args.iter().any(|v| self.vmeta[v.0 as usize].0 >= since_v)
    }

    fn ensure_thresholds(
        &mut self,
        f: &SsaFunction,
        seeds: &[i64],
        module_seeds: &HashMap<u32, Vec<i64>>,
    ) {
        if self.thresholds.is_empty() {
            let ms = module_seeds.get(&f.mod_atom).map(|v| v.as_slice()).unwrap_or(&[]);
            self.thresholds = function_thresholds(f, seeds, ms);
        }
    }

    fn update(
        &mut self,
        f: &SsaFunction,
        v: ValId,
        x: ValFact,
        seeds: &[i64],
        module_seeds: &HashMap<u32, Vec<i64>>,
    ) -> bool {
        let i = v.0 as usize;
        if !self.known[i] {
            self.known[i] = true;
            self.vals[i] = x;
            self.touch_val(i);
            return true;
        }
        let old = self.vals[i];
        if facts::leq(x, old) {
            return false;
        }
        let cnt = self.vmeta[i].1.saturating_add(1);
        self.vmeta[i].1 = cnt;
        let new = if u32::from(cnt) > WIDEN_AFTER {
            self.ensure_thresholds(f, seeds, module_seeds);
            facts::widen(old, x, &self.thresholds)
        } else {
            facts::join(old, x)
        };
        self.vals[i] = new;
        if new != old {
            self.touch_val(i);
        }
        new != old
    }

    fn update_ret(
        &mut self,
        f: &SsaFunction,
        k: usize,
        x: ValFact,
        seeds: &[i64],
        module_seeds: &HashMap<u32, Vec<i64>>,
    ) -> bool {
        if !self.rets_known[k] {
            self.rets_known[k] = true;
            self.rets[k] = x;
            return true;
        }
        let old = self.rets[k];
        if facts::leq(x, old) {
            return false;
        }
        let cnt = self.ret_counts.bump(k);
        let new = if u32::from(cnt) > WIDEN_AFTER {
            self.ensure_thresholds(f, seeds, module_seeds);
            facts::widen(old, x, &self.thresholds)
        } else {
            facts::join(old, x)
        };
        self.rets[k] = new;
        new != old
    }

    fn known_all(&self, vs: &[ValId]) -> bool {
        vs.iter().all(|v| self.known[v.0 as usize])
    }

    fn mark_exec(&mut self, b: usize) -> bool {
        if self.exec[b] {
            false
        } else {
            self.exec[b] = true;
            true
        }
    }

    fn edge(
        &mut self,
        f: &SsaFunction,
        target: usize,
        args: &[ValId],
        refine: Option<&facts::EdgeRefine>,
        seeds: &[i64],
        module_seeds: &HashMap<u32, Vec<i64>>,
    ) -> bool {
        if !self.known_all(args) {
            return self.mark_exec(target);
        }
        let mut changed = self.mark_exec(target);
        let ps = &f.blocks[target].params;
        for (k, a) in args.iter().enumerate() {
            let x = match refine {
                Some(r) => facts::edge_arg_fact(r, &self.vals, *a),
                None => self.vals[a.0 as usize],
            };
            if self.update(f, ps[k], x, seeds, module_seeds) {
                changed = true;
            }
        }
        changed
    }

    fn record_call(&self, callee: usize, args: &[ValId], roots: &[bool], out: &mut ChunkOut) {
        if roots[callee] || !self.known_all(args) {
            return;
        }
        let start = out.call_args.len() as u32;
        for a in args {
            out.call_args.push(self.vals[a.0 as usize]);
        }
        out.calls.push((callee as u32, start, args.len() as u32));
    }

    /// Process one function until locally stable against the read-only return-fact snapshot
    /// of the current BSP round. Returns `true` if this function's own return facts changed.
    #[allow(clippy::too_many_arguments)]
    fn run_local(
        &mut self,
        p: &SsaProgram,
        fi: usize,
        round: u32,
        rets_snap: &[Vec<ValFact>],
        rets_all_known_snap: &[bool],
        rstamp: &[u32],
        roots: &[bool],
        seeds: &[i64],
        module_seeds: &HashMap<u32, Vec<i64>>,
        scratch: &mut RunScratch,
        chunk_out: &mut ChunkOut,
    ) -> bool {
        let f = &p.functions[fi];
        let mut any_ret_changed = false;
        let mut changed = true;
        let mut guard = 0;
        while changed && guard < 10_000 {
            changed = false;
            guard += 1;
            let mut r = 0usize;
            loop {
                let np = self.next_pending(r);
                if np == NONE {
                    break;
                }
                r = np as usize + 1;
                let b = self.rpo[np as usize] as usize;
                if !self.exec[b] {
                    continue;
                }
                self.pending.clear(np);
                let (since_v, since_r) = self.btime[b];
                self.btime[b] = (self.vclock + 1, round + 1);
                let blk = &f.blocks[b];
                let base = self.inputs.ins_base[b] as usize;
                for (i, ins) in blk.instrs.iter().enumerate() {
                    let n = base + i;
                    let (ulo, uhi) = (
                        self.inputs.ins_vals[n] as usize,
                        self.inputs.ins_vals[n + 1] as usize,
                    );
                    if since_v != 0 {
                        let vals = &self.inputs.vals[ulo..uhi];
                        if !self.changed_since(
                            vals,
                            self.inputs.ins_callee[n],
                            since_v,
                            since_r,
                            rstamp,
                        ) {
                            continue;
                        }
                    }
                    if let Some(t) = ir::instr_side_exit(ins) {
                        changed |= self.mark_exec(t.0 as usize);
                    }
                    if let SsaInstr::CallDirect { callee, args, .. } = ins {
                        let c = callee.0 as usize;
                        if since_v == 0 || self.args_changed_since(args, since_v) {
                            self.record_call(c, args, roots, chunk_out);
                        }
                        if !rets_all_known_snap[c] {
                            continue;
                        }
                    }
                    if !self.inputs.vals[ulo..uhi]
                        .iter()
                        .all(|&v| self.known[v as usize])
                    {
                        continue;
                    }
                    scratch.out.clear();
                    scratch.ds.clear();
                    facts::transfer(f, &p.literals, ins, &self.vals, rets_snap, &mut scratch.out);
                    ir::instr_defs(ins, &mut scratch.ds);
                    let n_defs = scratch.ds.len().min(scratch.out.len());
                    for k in 0..n_defs {
                        changed |= self.update(f, scratch.ds[k], scratch.out[k], seeds, module_seeds);
                    }
                }
                if since_v != 0 {
                    let tl = self.inputs.term_vals[b] as usize;
                    let th = self.inputs.term_vals[b + 1] as usize;
                    let vs = &self.inputs.tvals[tl..th];
                    if !self.changed_since(vs, self.inputs.term_callee[b], since_v, since_r, rstamp) {
                        continue;
                    }
                }
                let term_guard = match &blk.term {
                    SsaTerm::Branch { cond, .. } => self.known[cond.0 as usize],
                    SsaTerm::Switch { val, .. } => self.known[val.0 as usize],
                    _ => true,
                };
                if term_guard {
                    scratch.arms.clear();
                    ir::term_arms(&blk.term, &mut scratch.arms);
                    for &(arm, tb) in &scratch.arms {
                        let rf = facts::refine_arm(f, &self.defs, &self.vals, &blk.term, arm);
                        if rf.feasible {
                            let args = ir::arm_args(&blk.term, arm).map_or(&[][..], Vec::as_slice);
                            changed |= self.edge(f, tb.0 as usize, args, Some(&rf), seeds, module_seeds);
                        }
                    }
                }
                match &blk.term {
                    SsaTerm::Return(vs) => {
                        if self.known_all(vs) {
                            for (k, v) in vs.iter().enumerate() {
                                let x = self.vals[v.0 as usize];
                                any_ret_changed |= self.update_ret(f, k, x, seeds, module_seeds);
                            }
                        }
                    }
                    SsaTerm::TailCallDirect { callee, args } => {
                        let c = callee.0 as usize;
                        if since_v == 0 || self.args_changed_since(args, since_v) {
                            self.record_call(c, args, roots, chunk_out);
                        }
                        if rets_all_known_snap[c] {
                            // Well-formed SSA guarantees caller and tail-callee share the same
                            // return arity; `take(n_rets)` guards against malformed inputs
                            // without panicking before `wf_check_par` rejects them.
                            let n_rets = self.rets.len();
                            for (k, &x) in rets_snap[c].iter().enumerate().take(n_rets) {
                                any_ret_changed |= self.update_ret(f, k, x, seeds, module_seeds);
                            }
                        }
                    }
                    SsaTerm::TailCallApply { .. }
                    | SsaTerm::TailCallFun { .. }
                    | SsaTerm::TailCallBif { .. } => {
                        for k in 0..self.rets.len() {
                            any_ret_changed |= self.update_ret(f, k, ValFact::Any, seeds, module_seeds);
                        }
                    }
                    _ => {}
                }
            }
        }
        any_ret_changed
    }
}

struct Solver<'a> {
    p: &'a SsaProgram,
    seeds: &'a [i64],
    module_seeds: &'a HashMap<u32, Vec<i64>>,
    states: Vec<FuncState>,
    live: Vec<bool>,
    roots: Vec<bool>,
    /// Read-only return-fact snapshots visible during a BSP round; updated in the merge phase.
    rets_snap: Vec<Vec<ValFact>>,
    /// Compact `rets_known[fi].iter().all(|&k| k)` snapshot (1 byte per function vs `Vec<Vec<bool>>`).
    rets_all_known_snap: Vec<bool>,
    /// BSP round + 1 when a function's return facts last changed.
    rstamp: Vec<u32>,
    round: u32,
    /// Blocks reading the return facts of a function: `(caller, RPO position)`.
    ret_readers: Csr<(u32, u32)>,
    /// Callers of each function, in increasing order, without duplicates.
    callers: Csr<u32>,
    frontier: Vec<usize>,
    next_frontier: Vec<usize>,
    in_next: Vec<bool>,
}

impl<'a> Solver<'a> {
    fn mark_next(&mut self, f: usize) {
        if !self.in_next[f] {
            self.in_next[f] = true;
            self.next_frontier.push(f);
        }
    }

    fn publish_ret_change(&mut self, fi: usize, stamp: u32) {
        self.rets_snap[fi].copy_from_slice(&self.states[fi].rets);
        self.rets_all_known_snap[fi] = self.states[fi].rets_known.iter().all(|&k| k);
        self.rstamp[fi] = stamp;
        for &(caller, p) in self.ret_readers.get(fi) {
            let c = caller as usize;
            if self.live[c] {
                self.states[c].pending.set(p);
            }
        }
        for k in self.callers.start[fi]..self.callers.start[fi + 1] {
            let c = self.callers.items[k as usize] as usize;
            if self.live[c] {
                self.mark_next(c);
            }
        }
    }

    /// Bulk-synchronous parallel fixpoint: every round runs all functions in `self.frontier`
    /// concurrently against the immutable return-fact snapshot from before the round, then
    /// merges return-fact updates and non-root call arguments in ascending function order.
    /// The result is deterministic and independent of thread count.
    fn solve(&mut self, threads: usize) {
        while !self.frontier.is_empty() {
            self.round += 1;
            let round = self.round;
            let chunk_outs: Vec<ChunkOut> = if threads <= 1 || self.frontier.len() <= 32 {
                let mut scratch = RunScratch::new();
                let mut out = ChunkOut::default();
                for &fi in &self.frontier {
                    if self.states[fi].run_local(
                        self.p,
                        fi,
                        round,
                        &self.rets_snap,
                        &self.rets_all_known_snap,
                        &self.rstamp,
                        &self.roots,
                        self.seeds,
                        self.module_seeds,
                        &mut scratch,
                        &mut out,
                    ) {
                        out.ret_changed.push(fi as u32);
                    }
                }
                vec![out]
            } else {
                let nf = self.states.len();
                let chunk_len = (nf / (threads * 4)).max(64);
                let mut tasks: Vec<(usize, usize, &mut [FuncState], &[usize])> = Vec::new();
                let mut f_pos = 0usize;
                for (ci, slice) in self.states.chunks_mut(chunk_len).enumerate() {
                    let lo = ci * chunk_len;
                    let hi = lo + slice.len();
                    let start = f_pos;
                    while f_pos < self.frontier.len() && self.frontier[f_pos] < hi {
                        f_pos += 1;
                    }
                    if start < f_pos {
                        tasks.push((tasks.len(), lo, slice, &self.frontier[start..f_pos]));
                    }
                }
                let n_tasks = tasks.len();
                let queue = Mutex::new(tasks);
                let outs: Vec<Mutex<ChunkOut>> =
                    (0..n_tasks).map(|_| Mutex::new(ChunkOut::default())).collect();
                let p = self.p;
                let rets_snap = &self.rets_snap;
                let rets_all_known_snap = &self.rets_all_known_snap;
                let rstamp = &self.rstamp;
                let roots = &self.roots;
                let seeds = self.seeds;
                let module_seeds = self.module_seeds;
                crate::parallel::broadcast(threads.min(n_tasks), &|| {
                    let mut scratch = RunScratch::new();
                    loop {
                        let task = {
                            let mut q = queue.lock().unwrap();
                            q.pop()
                        };
                        let Some((idx, base, slice, sub_frontier)) = task else {
                            break;
                        };
                        let mut out = ChunkOut::default();
                        for &fi in sub_frontier {
                            if slice[fi - base].run_local(
                                p,
                                fi,
                                round,
                                rets_snap,
                                rets_all_known_snap,
                                rstamp,
                                roots,
                                seeds,
                                module_seeds,
                                &mut scratch,
                                &mut out,
                            ) {
                                out.ret_changed.push(fi as u32);
                            }
                        }
                        *outs[idx].lock().unwrap() = out;
                    }
                });
                outs.into_iter().map(|m| m.into_inner().unwrap()).collect()
            };

            let stamp = round + 1;
            for co in chunk_outs {
                for fi in co.ret_changed {
                    self.publish_ret_change(fi as usize, stamp);
                }
                for (callee, start, len) in co.calls {
                    let c = callee as usize;
                    let args = &co.call_args[start as usize..(start + len) as usize];
                    let ps = &self.p.functions[c].blocks[0].params;
                    let mut changed = !self.live[c];
                    self.live[c] = true;
                    changed |= self.states[c].mark_exec(0);
                    for (k, &x) in args.iter().enumerate() {
                        if self.states[c].update(
                            &self.p.functions[c],
                            ps[k],
                            x,
                            self.seeds,
                            self.module_seeds,
                        ) {
                            changed = true;
                        }
                    }
                    if changed {
                        self.mark_next(c);
                    }
                }
            }

            self.frontier.clear();
            std::mem::swap(&mut self.frontier, &mut self.next_frontier);
            self.frontier.sort_unstable();
            for &fi in &self.frontier {
                self.in_next[fi] = false;
            }
        }
    }

    /// Values still unknown inside executable blocks (their producers never "returned"
    /// during the optimistic phase, e.g. calls to functions that always raise) become
    /// `Any`, so the certificate stays closed under the checker's own exec rules.
    fn repair(&mut self) -> bool {
        let (p, states, live) = (self.p, &self.states, &self.live);
        let found = crate::parallel::par_map_n(p.functions.len(), |fi| {
            let mut fix: Vec<ValId> = Vec::new();
            let mut ret_fix = false;
            if !live[fi] {
                return (fix, ret_fix);
            }
            let f = &p.functions[fi];
            let fs = &states[fi];
            // Fast path: skip walking blocks and calling `ir::instr_defs` when every value in
            // this function is already known (true for >95% of functions after `solve`).
            if fs.known.iter().any(|&k| !k) {
                let mut ds = Vec::new();
                for (b, blk) in f.blocks.iter().enumerate() {
                    if !fs.exec[b] {
                        continue;
                    }
                    for v in &blk.params {
                        if !fs.known[v.0 as usize] {
                            fix.push(*v);
                        }
                    }
                    for ins in &blk.instrs {
                        ds.clear();
                        ir::instr_defs(ins, &mut ds);
                        for d in &ds {
                            if !fs.known[d.0 as usize] {
                                fix.push(*d);
                            }
                        }
                    }
                }
            }
            if fs.rets_known.iter().any(|k| !*k) {
                ret_fix = has_return(f, &fs.exec);
            }
            (fix, ret_fix)
        });
        let mut any = false;
        let stamp = self.round + 1;
        for (fi, (fix, ret_fix)) in found.into_iter().enumerate() {
            if !fix.is_empty() {
                for v in fix {
                    self.states[fi].known[v.0 as usize] = true;
                    self.states[fi].vals[v.0 as usize] = ValFact::Any;
                    self.states[fi].touch_val(v.0 as usize);
                }
                any = true;
                self.mark_next(fi);
            }
            if ret_fix {
                let mut rc = false;
                for k in 0..self.states[fi].rets.len() {
                    if !self.states[fi].rets_known[k] {
                        self.states[fi].rets_known[k] = true;
                        self.states[fi].rets[k] = ValFact::Any;
                        rc = true;
                    }
                }
                if rc {
                    any = true;
                    self.publish_ret_change(fi, stamp);
                }
            }
        }
        if any {
            self.frontier.clear();
            std::mem::swap(&mut self.frontier, &mut self.next_frontier);
            self.frontier.sort_unstable();
            for &fi in &self.frontier {
                self.in_next[fi] = false;
            }
        }
        any
    }
}

/// Does `f` have an executable block ending in a return (or a tail call)?
fn has_return(f: &SsaFunction, exec: &[bool]) -> bool {
    f.blocks.iter().enumerate().any(|(b, blk)| {
        exec[b]
            && !matches!(
                blk.term,
                SsaTerm::Raise { .. }
                    | SsaTerm::Unreachable
                    | SsaTerm::Jump { .. }
                    | SsaTerm::Branch { .. }
                    | SsaTerm::Switch { .. }
            )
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
    infer_seeded_with_threads(p, seeds, module_seeds, crate::parallel::threads())
}

pub(crate) fn infer_seeded_with_threads(
    p: &SsaProgram,
    seeds: &[i64],
    module_seeds: &HashMap<u32, Vec<i64>>,
    threads: usize,
) -> Inference {
    let nf = p.functions.len();
    struct Per {
        state: FuncState,
        rets_snap: Vec<ValFact>,
        /// `MakeFun` targets (address-taken functions).
        made: Vec<u32>,
        /// `(callee, (this function, RPO position))` of every block reading a callee's
        /// return facts (callees `< nf` only).
        reads_ret: Vec<(u32, (u32, u32))>,
        /// Distinct direct callees `< nf` called by this function.
        callees: Vec<u32>,
    }
    let per = crate::parallel::par_map_n(nf, |fi| {
        let f = &p.functions[fi];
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
            let hi = if b + 1 < pos.len() {
                inputs.ins_base[b + 1] as usize
            } else {
                inputs.ins_callee.len()
            };
            let first = reads_ret.len();
            for &c in inputs.ins_callee[lo..hi]
                .iter()
                .chain(std::iter::once(&inputs.term_callee[b]))
            {
                if (c as usize) < nf && !reads_ret[first..].contains(&(c, (fi as u32, p))) {
                    reads_ret.push((c, (fi as u32, p)));
                }
            }
        }
        let mut callees: Vec<u32> = inputs
            .ins_callee
            .iter()
            .chain(inputs.term_callee.iter())
            .copied()
            .filter(|&c| (c as usize) < nf)
            .collect();
        callees.sort_unstable();
        callees.dedup();
        let pending = PendingBits::all_set(rpo.len());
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
            state: FuncState {
                vals: vec![ValFact::Any; nv],
                known: vec![false; nv],
                rets: vec![ValFact::Any; nr],
                rets_known: vec![false; nr],
                exec: vec![false; nb],
                vmeta: vec![(0u32, 0u8); nv],
                ret_counts: RetCounts::new(nr),
                vclock: 0,
                btime: vec![(0u32, 0u32); nb],
                pending,
                defs,
                rpo,
                inputs,
                thresholds: Vec::new(),
            },
            rets_snap: vec![ValFact::Any; nr],
            made,
            reads_ret,
            callees,
        }
    });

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
    let (callers, ret_readers) = if threads > 1 {
        std::thread::scope(|s| {
            let rr = s.spawn(|| Csr::build(nf, per.iter().map(|x| x.reads_ret.as_slice())));
            let c = Csr::build_from_keys(nf, per.iter().map(|x| x.callees.as_slice()));
            let rr = rr.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
            (c, rr)
        })
    } else {
        (
            Csr::build_from_keys(nf, per.iter().map(|x| x.callees.as_slice())),
            Csr::build(nf, per.iter().map(|x| x.reads_ret.as_slice())),
        )
    };

    let mut states = Vec::with_capacity(nf);
    let mut rets_snap = Vec::with_capacity(nf);
    let mut rets_all_known_snap = Vec::with_capacity(nf);
    let mut per_garbage = Vec::with_capacity(nf);
    for x in per.into_iter() {
        for &c in &x.made {
            if (c as usize) < nf {
                roots[c as usize] = true;
            }
        }
        rets_all_known_snap.push(x.state.rets_known.is_empty());
        rets_snap.push(x.rets_snap);
        states.push(x.state);
        per_garbage.push((x.made, x.reads_ret, x.callees));
    }
    // Release `per` scratch adjacency vectors (~24 MiB at OTP scale) immediately off the critical
    // path instead of holding them resident across `solve` and `repair`; stay strictly
    // single-threaded when `threads <= 1`.
    if threads > 1 {
        std::thread::spawn(move || drop(per_garbage));
    } else {
        drop(per_garbage);
    }

    let mut s = Solver {
        p,
        seeds,
        module_seeds,
        states,
        live: vec![false; nf],
        roots,
        rets_snap,
        rets_all_known_snap,
        rstamp: vec![0u32; nf],
        round: 0,
        ret_readers,
        callers,
        frontier: Vec::new(),
        next_frontier: Vec::new(),
        in_next: vec![false; nf],
    };
    for fi in 0..nf {
        if s.roots[fi] && !p.functions[fi].blocks.is_empty() {
            s.live[fi] = true;
            s.states[fi].exec[0] = true;
            for &v in &p.functions[fi].blocks[0].params {
                s.states[fi].known[v.0 as usize] = true;
                s.states[fi].vals[v.0 as usize] = ValFact::Any;
                s.states[fi].touch_val(v.0 as usize);
            }
            s.frontier.push(fi);
        }
    }
    s.solve(threads);
    let mut rounds = 0;
    while s.repair() && rounds < 64 {
        s.solve(threads);
        rounds += 1;
    }

    let Solver {
        states,
        live,
        roots,
        rets_snap,
        rets_all_known_snap,
        rstamp,
        ret_readers,
        callers,
        frontier,
        next_frontier,
        in_next,
        ..
    } = s;
    let mut vals = Vec::with_capacity(nf);
    let mut known = Vec::with_capacity(nf);
    let mut rets = Vec::with_capacity(nf);
    let mut rets_known = Vec::with_capacity(nf);
    let mut exec = Vec::with_capacity(nf);
    let mut garbage = Vec::with_capacity(nf);
    for fs in states {
        vals.push(fs.vals);
        known.push(fs.known);
        rets.push(fs.rets);
        rets_known.push(fs.rets_known);
        exec.push(fs.exec);
        garbage.push((
            fs.vmeta,
            fs.ret_counts,
            fs.btime,
            fs.pending,
            fs.defs,
            fs.rpo,
            fs.inputs,
            fs.thresholds,
        ));
    }
    let st = Inference {
        vals,
        known,
        rets,
        rets_known,
        exec,
        live,
    };
    let drop_solver = move || {
        drop((
            garbage,
            roots,
            rets_snap,
            rets_all_known_snap,
            rstamp,
            ret_readers,
            callers,
            frontier,
            next_frontier,
            in_next,
        ))
    };
    if threads > 1 {
        std::thread::spawn(drop_solver);
    } else {
        drop_solver();
    }
    st
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::ssa::{CallConv, FuncId, SsaBlock, ValType};

    #[test]
    fn bsp_type_infer_deterministic_across_thread_counts() {
        // 256 roots -> 80 mid-layer forwarders -> merge -> mutually recursive rec_a <-> rec_b.
        // Exercises multiple parallel BSP rounds (frontier > 32 in both round 0 and round 1)
        // and > 2 parallel chunks per round across 1, 2, 4, and 8 worker threads.
        let n_roots = 256usize;
        let n_mid = 80usize;
        let merge_id = FuncId((n_roots + n_mid) as u32);
        let rec_a_id = FuncId((n_roots + n_mid + 1) as u32);
        let rec_b_id = FuncId((n_roots + n_mid + 2) as u32);

        let mut functions = Vec::with_capacity(n_roots + n_mid + 3);
        let mut exports = Vec::with_capacity(n_roots);
        let mut atom_table = vec!["m".to_string()];

        for i in 0..n_roots {
            let fn_atom = atom_table.len() as u32;
            atom_table.push(format!("root_{i}"));
            let id = FuncId(i as u32);
            let target_mid = FuncId((n_roots + (i % n_mid)) as u32);
            exports.push((0, fn_atom, 0, id));
            functions.push(SsaFunction {
                id,
                mod_atom: 0,
                fun_atom: fn_atom,
                arity: 0,
                conv: CallConv::Boxed,
                param_types: Vec::new(),
                ret_types: vec![ValType::Term],
                blocks: vec![SsaBlock {
                    id: BlockId(0),
                    params: Vec::new(),
                    instrs: vec![SsaInstr::ConstSmall {
                        dst: ValId(0),
                        val: i as i64,
                    }],
                    term: SsaTerm::TailCallDirect {
                        callee: target_mid,
                        args: vec![ValId(0)],
                    },
                }],
                val_types: vec![ValType::Term],
            });
        }

        // Mid-layer forwarders: non-exported, activated in round 1 (frontier = 80 > 32)
        // and returning through `merge_id` so return-fact propagation also runs in parallel.
        for j in 0..n_mid {
            let fn_atom = atom_table.len() as u32;
            atom_table.push(format!("mid_{j}"));
            let id = FuncId((n_roots + j) as u32);
            functions.push(SsaFunction {
                id,
                mod_atom: 0,
                fun_atom: fn_atom,
                arity: 1,
                conv: CallConv::Boxed,
                param_types: vec![ValType::Term],
                ret_types: vec![ValType::Term],
                blocks: vec![SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![SsaInstr::CallDirect {
                        dsts: vec![ValId(1)],
                        callee: merge_id,
                        args: vec![ValId(0)],
                        exc: None,
                    }],
                    term: SsaTerm::Return(vec![ValId(1)]),
                }],
                val_types: vec![ValType::Term, ValType::Term],
            });
        }

        // Non-root merge callee receiving 80 mid-layer forwarders' args, then calling `rec_a`.
        let merge_atom = atom_table.len() as u32;
        atom_table.push("merge".to_string());
        functions.push(SsaFunction {
            id: merge_id,
            mod_atom: 0,
            fun_atom: merge_atom,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![SsaInstr::CallDirect {
                    dsts: vec![ValId(1)],
                    callee: rec_a_id,
                    args: vec![ValId(0)],
                    exc: None,
                }],
                term: SsaTerm::Return(vec![ValId(1)]),
            }],
            val_types: vec![ValType::Term, ValType::Term],
        });

        // Mutually recursive pair `rec_a` <-> `rec_b`.
        let rec_a_atom = atom_table.len() as u32;
        atom_table.push("rec_a".to_string());
        functions.push(SsaFunction {
            id: rec_a_id,
            mod_atom: 0,
            fun_atom: rec_a_atom,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: Vec::new(),
                term: SsaTerm::TailCallDirect {
                    callee: rec_b_id,
                    args: vec![ValId(0)],
                },
            }],
            val_types: vec![ValType::Term],
        });

        let rec_b_atom = atom_table.len() as u32;
        atom_table.push("rec_b".to_string());
        functions.push(SsaFunction {
            id: rec_b_id,
            mod_atom: 0,
            fun_atom: rec_b_atom,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::ConstSmall {
                        dst: ValId(1),
                        val: 42,
                    },
                    SsaInstr::CallDirect {
                        dsts: vec![ValId(2)],
                        callee: rec_a_id,
                        args: vec![ValId(1)],
                        exc: None,
                    },
                ],
                term: SsaTerm::Return(vec![ValId(1)]),
            }],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term],
        });

        let prog = SsaProgram {
            atom_table,
            functions,
            exports,
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };

        let single = infer_seeded_with_threads(&prog, &[], &HashMap::new(), 1);
        for threads in [2usize, 4, 8] {
            let multi = infer_seeded_with_threads(&prog, &[], &HashMap::new(), threads);
            assert_eq!(single.vals, multi.vals, "vals mismatch at {threads} threads");
            assert_eq!(single.known, multi.known, "known mismatch at {threads} threads");
            assert_eq!(single.rets, multi.rets, "rets mismatch at {threads} threads");
            assert_eq!(
                single.rets_known, multi.rets_known,
                "rets_known mismatch at {threads} threads"
            );
            assert_eq!(single.exec, multi.exec, "exec mismatch at {threads} threads");
            assert_eq!(single.live, multi.live, "live mismatch at {threads} threads");
        }
        assert!(single.live[merge_id.0 as usize]);
        assert!(single.live[rec_a_id.0 as usize]);
        assert!(single.live[rec_b_id.0 as usize]);
    }

    #[test]
    fn pending_bits_matches_vec_bitset_across_word_boundaries() {
        let ref_next = |bits: &[bool], r: usize| -> u32 {
            bits.iter()
                .enumerate()
                .skip(r)
                .find_map(|(i, &b)| b.then_some(i as u32))
                .unwrap_or(NONE)
        };
        for n in [0usize, 1, 63, 64, 65, 127, 128, 129, 193] {
            let mut pb = PendingBits::all_set(n);
            let mut rv = vec![true; n];
            for r in 0..=n + 64 {
                assert_eq!(pb.next_from(r), ref_next(&rv, r), "all_set n={n} r={r}");
            }
            // Clear every 3rd bit and verify across all word boundaries.
            for i in (0..n).step_by(3) {
                pb.clear(i as u32);
                rv[i] = false;
            }
            for r in 0..=n + 64 {
                assert_eq!(pb.next_from(r), ref_next(&rv, r), "cleared n={n} r={r}");
            }
            // Clear all, then selectively set boundary bits.
            for (i, slot) in rv.iter_mut().enumerate() {
                pb.clear(i as u32);
                *slot = false;
            }
            assert_eq!(pb.next_from(0), NONE, "empty n={n}");
            for &idx in &[0usize, 62, 63, 64, 65, 127, 128, 129, 192] {
                if idx < n {
                    pb.set(idx as u32);
                    rv[idx] = true;
                }
            }
            for r in 0..=n + 64 {
                assert_eq!(pb.next_from(r), ref_next(&rv, r), "boundary n={n} r={r}");
            }
        }
    }

    #[test]
    fn ret_counts_single_multi_and_u8_saturation() {
        let mut rc0 = RetCounts::new(0);
        assert_eq!(rc0.bump(0), 1);

        let mut rc1 = RetCounts::new(1);
        assert!(rc1.rest.is_empty());
        for expected in 1u8..=255 {
            assert_eq!(rc1.bump(0), expected);
        }
        // Saturates at u8::MAX without wrapping.
        assert_eq!(rc1.bump(0), u8::MAX);
        assert_eq!(rc1.bump(0), u8::MAX);

        let mut rc4 = RetCounts::new(4);
        assert_eq!(rc4.rest.len(), 3);
        assert_eq!(rc4.bump(0), 1);
        assert_eq!(rc4.bump(1), 1);
        assert_eq!(rc4.bump(3), 1);
        assert_eq!(rc4.bump(3), 2);
        for _ in 0..300 {
            rc4.bump(2);
        }
        assert_eq!(rc4.bump(2), u8::MAX);
        assert_eq!(rc4.bump(1), 2);
    }
}
