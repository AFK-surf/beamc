//! One function under given parameter types: which types its values have, and whether every
//! instruction that reads memory without looking is entitled to.
//!
//! The blocks are visited down the dominator tree, siblings in reverse post-order, so that all
//! forward edges into a block have been seen when it is. On the way down a value's type only
//! narrows (what a test found out holds in everything the test dominates); on the way back it
//! is restored from the trail. A block with several predecessors takes for each parameter the
//! join of what comes in, and keeps what every way in found out about older values. What comes
//! around a loop is not known yet when the loop is entered: it is claimed (`Claims::loops`), and
//! compared at the end. A block no forward edge led to is out of reach and passed over, unless
//! it is in a loop with more than one way in (`Shape::odd`). With claims that hold, one visit
//! proves the function; from claims that do not, the visit says what they should have been, which
//! is how they are found
//! (`beamc_oracle::safety`).

use super::bifs::{self, Bifs, Ret, Row};
use super::ty::*;
use crate::abi::{ATOM_BADARG, ATOM_ERROR, ATOM_EXIT, ATOM_FALSE, ATOM_THROW, ATOM_TRUE};
use crate::opt::cfg::{self, Cfg};
use crate::opt::ir;
use crate::ssa::{
    BsKind, BsSegment, CmpOp, LitNode, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, SwitchKey, SwitchKind, TypeTest, ValId,
    ValType,
};
use alloc::vec::Vec;

/// A way for a function to return: a `ret`, and only if its arguments were of the types
/// `params`. (`[]` for `[]`, a cons cell for a cons cell.)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Answer {
    pub params: Vec<Ty>,
    pub ret: Ty,
    /// The parameter it returns, or `NEW`.
    pub same: u32,
}

/// `Answer::same` of what is none of the parameters.
pub const NEW: u32 = u32::MAX;

/// What is claimed of a function: it is only called with arguments of the types `params`, it
/// returns with one of `answers` then, and `loops` holds around its loops.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claims {
    pub params: Vec<Ty>,
    /// By `Shape::ways`; a `ret` of `NONE` where it does not return.
    pub answers: Vec<Answer>,
    /// Of the parameters that a loop may change: `(value, what comes around)`, ascending.
    pub loops: Vec<(u32, Ty)>,
}

/// All that is claimed of a function.
#[derive(Debug, Clone, Default)]
pub struct Calls {
    /// Of every call; `None` if there is none.
    pub general: Option<Claims>,
    /// Of calls with sets nothing is known of among the arguments: exactly these arguments.
    pub open: Vec<Claims>,
}

/// What an instruction must not be given.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    /// A tuple element, or the arity, of something not known to be such a tuple.
    Tuple,
    /// The head or tail of something not known to be a cons cell.
    Cons,
    /// The float in something not known to be a boxed float.
    Float,
    /// Binary matching on something not known to be a match context.
    Context,
    /// Going back to a position not known to be of this match context.
    Position,
    /// A register that holds no term where a term goes.
    Term,
    /// The raw stack trace that only a `try` gives.
    Trace,
    /// The receive marker that only `recv_marker_reserve` gives.
    Marker,
    /// A value in the wrong representation.
    Representation,
    /// A call with other arguments than were claimed.
    Call,
    /// A loop that brings around more than was claimed.
    Claim,
    /// A function that returns more than was claimed.
    Return,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Violation {
    pub fault: Fault,
    pub block: u32,
    /// Index of the instruction in the block; its length for the terminator.
    pub instr: u32,
    pub val: u32,
    pub ty: Ty,
}

/// What the visit of a function found.
#[derive(Debug, Clone)]
pub struct Outcome {
    pub answers: Vec<Answer>,
    pub loops: Vec<(u32, Ty)>,
    /// Calls with more than was claimed: `(function, argument types)`.
    pub wanted: Vec<(u32, Vec<Ty>)>,
    /// The functions called.
    pub used: Vec<u32>,
    pub violation: Option<Violation>,
}

/// What is known of a function whatever the types.
pub struct Shape {
    cfg: Cfg,
    /// The value a block parameter always equals, or the value itself.
    canon: Vec<u32>,
    /// Where a value is defined: `(block, instruction)`; parameters at `u32::MAX`.
    def: Vec<(u32, u32)>,
    /// The elements read out of each tuple, `(value, index)` from `reads_start` on.
    reads_start: Vec<u32>,
    reads: Vec<(u32, u32)>,
    /// How many edges come into a block, saturating at 2.
    entries: Vec<u8>,
    /// Blocks entered by an edge that is neither forward nor from what they dominate.
    odd: Vec<bool>,
    /// Children in the dominator tree, in reverse post-order.
    kids_start: Vec<u32>,
    kids: Vec<u32>,
    /// Which `Claims::answers` a block returns with.
    ways: Vec<u32>,
}

/// How many `Claims::answers` are kept apart.
const MAX_WAYS: u32 = 16;

impl Shape {
    pub fn new(f: &SsaFunction) -> Shape {
        let cfg = cfg::build(f);
        let nb = f.blocks.len();
        let mut def = Vec::new();
        def.resize(f.val_types.len(), (0, u32::MAX));
        let mut entries: Vec<u8> = Vec::new();
        entries.resize(nb, 0);
        let mut odd = Vec::new();
        odd.resize(nb, false);
        let mut ds = Vec::new();
        let mut arms = Vec::new();
        let mut r = 0;
        while r < cfg.rpo.len() {
            let b = cfg.rpo[r] as usize;
            let blk = &f.blocks[b];
            let mut k = 0;
            while k < blk.params.len() {
                def[blk.params[k].0 as usize] = (b as u32, u32::MAX);
                k += 1;
            }
            k = 0;
            while k < blk.instrs.len() {
                ds.clear();
                ir::instr_defs(&blk.instrs[k], &mut ds);
                let mut j = 0;
                while j < ds.len() {
                    def[ds[j].0 as usize] = (b as u32, k as u32);
                    j += 1;
                }
                if let Some(t) = ir::instr_side_exit(&blk.instrs[k]) {
                    enter(&cfg, &mut entries, &mut odd, b, t.0 as usize);
                }
                k += 1;
            }
            arms.clear();
            ir::term_arms(&blk.term, &mut arms);
            k = 0;
            while k < arms.len() {
                enter(&cfg, &mut entries, &mut odd, b, arms[k].1 .0 as usize);
                k += 1;
            }
            r += 1;
        }
        let canon = canonical(f, &cfg);
        // Children by counting: `rpo` lists them in the order they are wanted.
        let mut kids_start = Vec::new();
        kids_start.resize(nb + 1, 0u32);
        r = 1;
        while r < cfg.rpo.len() {
            kids_start[cfg.idom[cfg.rpo[r] as usize] as usize + 1] += 1;
            r += 1;
        }
        let mut b = 0;
        while b < nb {
            kids_start[b + 1] += kids_start[b];
            b += 1;
        }
        let mut at = kids_start.clone();
        let mut kids = Vec::new();
        kids.resize(kids_start[nb] as usize, 0u32);
        r = 1;
        while r < cfg.rpo.len() {
            let c = cfg.rpo[r];
            let d = cfg.idom[c as usize] as usize;
            kids[at[d] as usize] = c;
            at[d] += 1;
            r += 1;
        }
        let mut ways = Vec::new();
        ways.resize(nb, 0);
        let mut way = 0;
        r = 0;
        while r < cfg.rpo.len() {
            let b = cfg.rpo[r] as usize;
            if returns(&f.blocks[b].term) {
                ways[b] = way;
                if way + 1 < MAX_WAYS {
                    way += 1;
                }
            }
            r += 1;
        }
        let (reads_start, reads) = reads(f, &cfg, &canon);
        Shape { reads_start, reads, cfg, canon, def, entries, odd, kids_start, kids, ways }
    }
}

fn reads(f: &SsaFunction, cfg: &Cfg, canon: &[u32]) -> (Vec<u32>, Vec<(u32, u32)>) {
    let mut start: Vec<u32> = Vec::new();
    start.resize(canon.len() + 1, 0);
    let mut out: Vec<(u32, u32)> = Vec::new();
    // Count, then place.
    let mut round = 0;
    while round < 2 {
        let mut r = 0;
        while r < cfg.rpo.len() {
            let is = &f.blocks[cfg.rpo[r] as usize].instrs;
            let mut k = 0;
            while k < is.len() {
                if let SsaInstr::TupleGet { dst, tuple, idx } = &is[k] {
                    let v = canon[tuple.0 as usize] as usize;
                    if round == 0 {
                        start[v] += 1;
                    } else {
                        start[v] -= 1;
                        out[start[v] as usize] = (dst.0, *idx);
                    }
                }
                k += 1;
            }
            r += 1;
        }
        if round == 0 {
            let mut v = 1;
            while v < start.len() {
                start[v] += start[v - 1];
                v += 1;
            }
            out.resize(start[canon.len()] as usize, (0, 0));
        }
        round += 1;
    }
    (start, out)
}

fn returns(t: &SsaTerm) -> bool {
    match t {
        SsaTerm::Return(_)
        | SsaTerm::TailCallDirect { .. }
        | SsaTerm::TailCallApply { .. }
        | SsaTerm::TailCallFun { .. }
        | SsaTerm::TailCallBif { .. } => true,
        _ => false,
    }
}

fn enter(cfg: &Cfg, entries: &mut [u8], odd: &mut [bool], from: usize, to: usize) {
    if entries[to] < 2 {
        entries[to] += 1;
    }
    if cfg.rpo_index[to] <= cfg.rpo_index[from] && !cfg.dominates(to, from) {
        odd[to] = true;
    }
}

const UNSEEN: u32 = u32::MAX;
const MAX_ROUNDS: usize = 64;

/// The lifter makes every live register a parameter of every block; most of them always carry
/// one value. `canon[p] = v` when every edge brings `v`, or `p` itself around a loop.
///
/// Every round derives each parameter from all edges, assuming at first that what comes around
/// a loop agrees; the round that changes nothing has compared every edge with the result.
///
/// The edges are those of the terminators: a side exit brings no values, for `opt::wf`, which
/// the program has passed, refuses one to a block with parameters.
fn canonical(f: &SsaFunction, cfg: &Cfg) -> Vec<u32> {
    let mut canon = own_names(f);
    // The edges `(from, arm)` into each block, by block.
    let nb = f.blocks.len();
    let mut start: Vec<u32> = Vec::new();
    start.resize(nb + 1, 0);
    let mut arms = Vec::new();
    let mut r = 0;
    while r < cfg.rpo.len() {
        arms.clear();
        ir::term_arms(&f.blocks[cfg.rpo[r] as usize].term, &mut arms);
        let mut a = 0;
        while a < arms.len() {
            start[arms[a].1 .0 as usize + 1] += 1;
            a += 1;
        }
        r += 1;
    }
    let mut b = 0;
    while b < nb {
        start[b + 1] += start[b];
        b += 1;
    }
    let mut at = start.clone();
    let mut edges: Vec<(u32, u32)> = Vec::new();
    edges.resize(start[nb] as usize, (0, 0));
    r = 0;
    while r < cfg.rpo.len() {
        let from = cfg.rpo[r];
        arms.clear();
        ir::term_arms(&f.blocks[from as usize].term, &mut arms);
        let mut a = 0;
        while a < arms.len() {
            let to = arms[a].1 .0 as usize;
            edges[at[to] as usize] = (from, arms[a].0);
            at[to] += 1;
            a += 1;
        }
        r += 1;
    }
    r = 1;
    while r < cfg.rpo.len() {
        let ps = &f.blocks[cfg.rpo[r] as usize].params;
        let mut k = 0;
        while k < ps.len() {
            canon[ps[k].0 as usize] = UNSEEN;
            k += 1;
        }
        r += 1;
    }
    let mut rounds = 0;
    let mut changed = true;
    while changed && rounds < MAX_ROUNDS {
        changed = false;
        rounds += 1;
        r = 1;
        while r < cfg.rpo.len() {
            let b = cfg.rpo[r] as usize;
            let mut k = 0;
            while k < f.blocks[b].params.len() {
                let p = f.blocks[b].params[k].0;
                let v = brought(f, &canon, &edges[start[b] as usize..start[b + 1] as usize], k, p);
                if v != canon[p as usize] {
                    canon[p as usize] = v;
                    changed = true;
                }
                k += 1;
            }
            r += 1;
        }
    }
    if changed {
        own_names(f)
    } else {
        canon
    }
}

fn own_names(f: &SsaFunction) -> Vec<u32> {
    let mut canon: Vec<u32> = Vec::with_capacity(f.val_types.len());
    let mut v = 0;
    while v < f.val_types.len() {
        canon.push(v as u32);
        v += 1;
    }
    canon
}

/// The one value that `edges` bring for parameter `k`, which is `p`; `p` if there are more.
fn brought(f: &SsaFunction, canon: &[u32], edges: &[(u32, u32)], k: usize, p: u32) -> u32 {
    let mut one = UNSEEN;
    let mut e = 0;
    while e < edges.len() {
        let from = match ir::arm_args(&f.blocks[edges[e].0 as usize].term, edges[e].1) {
            Some(args) if k < args.len() => canon[args[k].0 as usize],
            _ => p,
        };
        if one == UNSEEN {
            one = from;
        } else if from != UNSEEN && from != one {
            one = p;
            e = edges.len();
        }
        e += 1;
    }
    one
}

/// The program as the visits read it.
pub struct Program<'a> {
    pub ssa: &'a SsaProgram,
    pub bifs: &'a Bifs,
    /// Of every function.
    pub claims: &'a [Calls],
    /// The row of `bifs::ROWS` that is proved of a function, or `u32::MAX`.
    pub rows: &'a [u32],
    /// How many `Calls::open` a function may get yet; none when they are checked.
    pub room: usize,
}

/// A step of the way through the dominator tree.
enum Step {
    /// Visit block `.0`, entered only from arm `.2` of block `.1` (from `SIDE` on: a side exit),
    /// or from several places (`.1 == NOWHERE`).
    Visit(u32, u32, u32),
    /// Forget what was found out since the trail was this long.
    Back(usize),
    /// Find out again what `Back` forgot.
    Again(Vec<(u32, Ty)>),
}

/// The arm that is the side exit of instruction 0; those of the others follow.
const SIDE: u32 = 1 << 31;
const NOWHERE: u32 = u32::MAX;
/// How much of what one way into a block found out is compared with the others.
const MAX_FACTS: usize = 64;

struct Visit<'a> {
    p: &'a Program<'a>,
    t: &'a mut Types,
    lits: &'a mut Vec<Ty>,
    f: &'a SsaFunction,
    s: &'a Shape,
    claims: &'a Claims,
    /// The type of every value where the visit is now.
    cur: Vec<Ty>,
    /// What `cur` said before a value's type was narrowed.
    trail: Vec<(u32, Ty)>,
    /// Trail length at which what every child of a block may rely on ends.
    base: Vec<usize>,
    /// Parameters of blocks with several entries: the join of what came in so far.
    came: Vec<Ty>,
    /// Those entered by a forward edge.
    seen: Vec<bool>,
    /// What every way in found out: `(value, type)`; `None` before the first.
    facts: Vec<Option<Vec<(u32, Ty)>>>,
    /// The match context a value is, by the value that first held it.
    ctx: Vec<u32>,
    around: Vec<(u32, Ty)>,
    /// Values to look at again, because one read out of them was narrowed.
    todo: Vec<u32>,
    dead: bool,
    out: Outcome,
    at: (u32, u32),
}

/// Visit function `func` as `claims` has it. `lits` caches the types of the program's
/// literals in `t` (`NONE` where not known yet).
pub fn visit(p: &Program<'_>, t: &mut Types, lits: &mut Vec<Ty>, func: usize, shape: &Shape, claims: &Claims) -> Outcome {
    let f = &p.ssa.functions[func];
    let nv = f.val_types.len();
    let nb = f.blocks.len();
    let mut cur = Vec::new();
    cur.resize(nv, ANY);
    let mut came = Vec::new();
    came.resize(nv, NONE);
    let mut base = Vec::new();
    base.resize(nb, 0);
    let mut seen = Vec::new();
    seen.resize(nb, false);
    let mut facts = Vec::new();
    facts.resize(nb, None);
    let mut ctx = Vec::with_capacity(nv);
    let mut k = 0;
    while k < nv {
        ctx.push(k as u32);
        k += 1;
    }
    let mut v = Visit {
        p,
        t,
        lits,
        f,
        s: shape,
        claims,
        cur,
        trail: Vec::new(),
        base,
        came,
        seen,
        facts,
        ctx,
        around: Vec::new(),
        todo: Vec::new(),
        dead: false,
        out: Outcome { answers: Vec::new(), loops: Vec::new(), wanted: Vec::new(), used: Vec::new(), violation: None },
        at: (0, 0),
    };
    v.run();
    v.finish()
}

fn claimed(claims: &[(u32, Ty)], v: u32) -> Ty {
    let mut lo = 0;
    let mut hi = claims.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if claims[mid].0 < v {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < claims.len() && claims[lo].0 == v {
        claims[lo].1
    } else {
        NONE
    }
}

impl Visit<'_> {
    fn finish(mut self) -> Outcome {
        self.at = (0, 0);
        // `around` in order, one entry per value.
        let mut claims: Vec<(u32, Ty)> = Vec::new();
        let mut b = 0;
        while b < self.around.len() {
            let (v, ty) = self.around[b];
            let mut i = claims.len();
            while i > 0 && claims[i - 1].0 > v {
                i -= 1;
            }
            if i > 0 && claims[i - 1].0 == v {
                claims[i - 1].1 = self.t.join(claims[i - 1].1, ty);
            } else {
                claims.insert(i, (v, ty));
            }
            b += 1;
        }
        let mut k = 0;
        while k < claims.len() {
            let was = claimed(&self.claims.loops, claims[k].0);
            if !self.t.leq(claims[k].1, was) {
                self.fault(Fault::Claim, claims[k].0, claims[k].1);
            }
            k += 1;
        }
        k = 0;
        while k < self.out.answers.len() {
            let a = self.out.answers[k].clone();
            let ok = a.ret == NONE
                || (k < self.claims.answers.len()
                    && self.t.leq(a.ret, self.claims.answers[k].ret)
                    && (self.claims.answers[k].same == NEW || self.claims.answers[k].same == a.same)
                    && self.t.leq_all(&a.params, &self.claims.answers[k].params));
            if !ok {
                self.fault(Fault::Return, u32::MAX, a.ret);
            }
            k += 1;
        }
        self.out.loops = claims;
        self.out
    }

    fn fault(&mut self, fault: Fault, val: u32, ty: Ty) {
        if self.out.violation.is_none() {
            self.out.violation = Some(Violation { fault, block: self.at.0, instr: self.at.1, val, ty });
        }
    }

    fn canon(&self, v: ValId) -> u32 {
        self.s.canon[v.0 as usize]
    }

    fn ty(&self, v: ValId) -> Ty {
        self.cur[self.canon(v) as usize]
    }

    /// The instruction that defines `v`.
    fn def(&self, v: u32) -> Option<&SsaInstr> {
        let (b, i) = self.s.def[v as usize];
        if i == u32::MAX {
            None
        } else {
            Some(&self.f.blocks[b as usize].instrs[i as usize])
        }
    }

    fn constant(&self, v: ValId) -> Option<i64> {
        match self.def(self.canon(v)) {
            Some(SsaInstr::ConstSmall { val, .. }) => Some(*val),
            _ => None,
        }
    }

    // ---- The way through the function ----

    fn run(&mut self) {
        let entry = &self.f.blocks[0];
        let mut k = 0;
        while k < entry.params.len() {
            self.cur[entry.params[k].0 as usize] = if k < self.claims.params.len() { self.claims.params[k] } else { ANY };
            k += 1;
        }
        self.seen[0] = true;
        // What an edge back to here would bring is in no claim: `ssa` makes none.
        if self.s.entries[0] != 0 {
            self.fault(Fault::Claim, u32::MAX, NONE);
        }
        let mut steps: Vec<Step> = Vec::new();
        steps.push(Step::Visit(0, NOWHERE, SIDE));
        let mut n = steps.len();
        while n > 0 {
            let step = core::mem::replace(&mut steps[n - 1], Step::Back(usize::MAX));
            steps.resize_with(n - 1, no_step);
            match step {
                Step::Visit(b, from, arm) => self.visit_block(b as usize, from, arm, &mut steps),
                Step::Back(to) => self.back(to),
                Step::Again(v) => {
                    let mut k = v.len();
                    while k > 0 {
                        k -= 1;
                        self.set(v[k].0, v[k].1);
                    }
                }
            }
            n = steps.len();
        }
    }

    fn set(&mut self, v: u32, ty: Ty) {
        self.trail.push((v, self.cur[v as usize]));
        self.cur[v as usize] = ty;
    }

    fn back(&mut self, to: usize) {
        let mut n = self.trail.len();
        while n > to {
            n -= 1;
            let (v, was) = self.trail[n];
            self.cur[v as usize] = was;
        }
        self.trail.resize(n, (0, NONE));
    }

    fn visit_block(&mut self, b: usize, from: u32, arm: u32, steps: &mut Vec<Step>) {
        let start = self.trail.len();
        self.dead = false;
        if from != NOWHERE {
            // The only way in: what it found out, and what it brings.
            if arm >= SIDE {
                self.at = (from, arm - SIDE);
                self.leave(from as usize, (arm - SIDE) as usize);
            } else {
                let blk = &self.f.blocks[from as usize];
                self.at = (from, blk.instrs.len() as u32);
                // Its parameters are other names of the arguments (`canonical`).
                self.assume_arm(&blk.term, arm);
            }
        } else if b != 0 {
            // Nothing led here, and what still may comes from `b` itself: out of reach. An odd
            // block may be entered from one that is visited later, so it always is visited.
            if !self.seen[b] && !self.s.odd[b] {
                return;
            }
            self.enter_joined(b);
        }
        steps.push(Step::Back(start));
        if self.dead {
            return;
        }
        // Instructions; where the children entered by a side exit leave.
        let mut exits: Vec<(u32, usize, u32)> = Vec::new();
        self.base[b] = usize::MAX;
        let f = self.f;
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() && !self.dead {
            self.at = (b as u32, k as u32);
            if let Some(t) = ir::instr_side_exit(&blk.instrs[k]) {
                if self.base[b] == usize::MAX {
                    self.base[b] = self.trail.len();
                }
                if self.s.entries[t.0 as usize] == 1 {
                    exits.push((t.0, self.trail.len(), SIDE + k as u32));
                } else {
                    let mark = self.trail.len();
                    self.leave(b, k);
                    if !self.dead {
                        self.arrive(b, t.0 as usize, &[]);
                    }
                    self.back(mark);
                    self.dead = false;
                }
            }
            self.instr(&blk.instrs[k]);
            k += 1;
        }
        if self.base[b] == usize::MAX {
            self.base[b] = self.trail.len();
        }
        let done = !self.dead;
        let mut arms: Vec<(u32, crate::ssa::BlockId)> = Vec::new();
        if done {
            self.at = (b as u32, blk.instrs.len() as u32);
            self.terminator(&blk.term);
            ir::term_arms(&blk.term, &mut arms);
            let mut a = 0;
            while a < arms.len() {
                let to = arms[a].1 .0 as usize;
                if self.s.entries[to] > 1 {
                    let mark = self.trail.len();
                    self.dead = false;
                    self.assume_arm(&blk.term, arms[a].0);
                    if !self.dead {
                        if let Some(args) = ir::arm_args(&blk.term, arms[a].0) {
                            self.arrive(b, to, args);
                        }
                    }
                    self.back(mark);
                }
                a += 1;
            }
            self.dead = false;
        }
        self.push_children(b, done, &arms, &exits, steps);
    }

    /// Queue the children of `b`, first in reverse post-order on top.
    fn push_children(
        &mut self,
        b: usize,
        done: bool,
        arms: &[(u32, crate::ssa::BlockId)],
        exits: &[(u32, usize, u32)],
        steps: &mut Vec<Step>,
    ) {
        let end = self.trail.len();
        let mut k = self.s.kids_start[b + 1] as usize;
        while k > self.s.kids_start[b] as usize {
            k -= 1;
            let c = self.s.kids[k];
            if self.s.entries[c as usize] > 1 {
                // `base` is where the first side exit left, or the end.
                self.queue_at(self.base[b], end, Step::Visit(c, NOWHERE, SIDE), steps);
            } else {
                let mut queued = false;
                let mut j = 0;
                while j < exits.len() {
                    if exits[j].0 == c {
                        self.queue_at(exits[j].1, end, Step::Visit(c, b as u32, exits[j].2), steps);
                        queued = true;
                    }
                    j += 1;
                }
                if !queued && done {
                    j = 0;
                    while j < arms.len() {
                        if arms[j].1 .0 == c {
                            steps.push(Step::Visit(c, b as u32, arms[j].0));
                        }
                        j += 1;
                    }
                }
            }
        }
    }

    /// Queue `step` with the trail as it was at length `pos` of its `end`.
    fn queue_at(&mut self, pos: usize, end: usize, step: Step, steps: &mut Vec<Step>) {
        if pos >= end {
            steps.push(step);
            return;
        }
        // Latest first, as `Again` replays from its end. A value narrowed twice is replayed twice.
        let mut again = Vec::with_capacity(end - pos);
        let mut later: Vec<(u32, Ty)> = Vec::new();
        let mut k = end;
        while k > pos {
            k -= 1;
            let (v, was) = self.trail[k];
            // What the entry at `k` set is what a later entry of `v` found, or what holds now.
            let mut now = self.cur[v as usize];
            let mut j = later.len();
            let mut found = false;
            while j > 0 && !found {
                j -= 1;
                if later[j].0 == v {
                    now = later[j].1;
                    found = true;
                }
            }
            again.push((v, now));
            later.push((v, was));
        }
        steps.push(Step::Again(again));
        steps.push(step);
        steps.push(Step::Back(pos));
    }

    /// The parameters of `b`, entered from several places, and what all of them know.
    fn enter_joined(&mut self, b: usize) {
        let ps = &self.f.blocks[b].params;
        let mut k = 0;
        while k < ps.len() {
            let p = ps[k].0 as usize;
            if self.s.canon[p] == p as u32 {
                let c = claimed(&self.claims.loops, p as u32);
                self.cur[p] = self.t.join(self.came[p], c);
                self.ctx[p] = p as u32;
            }
            k += 1;
        }
        let facts = self.facts[b].take();
        if let (Some(fs), false) = (facts, self.s.odd[b]) {
            let mut k = 0;
            while k < fs.len() {
                let (v, ty) = fs[k];
                let now = self.t.meet(self.cur[v as usize], ty);
                if now != self.cur[v as usize] {
                    self.set(v, now);
                }
                k += 1;
            }
        }
    }

    /// Whether context `of` is the same one for as long as `to` is run, again and again.
    fn is_known_in(&self, of: u32, to: usize) -> bool {
        if of == NO_CTX {
            return false;
        }
        let at = self.s.def[of as usize].0 as usize;
        at != to && self.s.cfg.dominates(at, to)
    }

    /// The types of `args` for the parameters of `to`, by parameter.
    fn passed(&mut self, to: usize, args: &[ValId], k: usize) -> Ty {
        let ty = self.ty(args[k]);
        if self.t.bits(ty) & POS == 0 {
            return ty;
        }
        // A position is of the context as `to` calls it: its own parameter, if it gets one. What
        // is defined in `to` itself is another once `to` is entered again.
        let of = self.t.get(ty).pos;
        let ps = &self.f.blocks[to].params;
        let mut name = if self.is_known_in(of, to) { of } else { NO_CTX };
        let mut j = 0;
        while of != NO_CTX && j < args.len() && j < ps.len() {
            if self.canon(ps[j]) == ps[j].0 && self.ctx[self.canon(args[j]) as usize] == of {
                name = ps[j].0;
            }
            j += 1;
        }
        self.t.with_position(ty, name)
    }

    /// An edge from `from` to a block with several entries.
    fn arrive(&mut self, from: usize, to: usize, args: &[ValId]) {
        let ps = &self.f.blocks[to].params;
        let around = self.s.cfg.rpo_index[to] <= self.s.cfg.rpo_index[from];
        let mut k = 0;
        while k < args.len() && k < ps.len() {
            let p = ps[k].0 as usize;
            if self.s.canon[p] == p as u32 {
                let ty = self.passed(to, args, k);
                if around {
                    self.around.push((p as u32, ty));
                } else {
                    self.came[p] = self.t.join(self.came[p], ty);
                }
            }
            k += 1;
        }
        if around {
            return;
        }
        self.seen[to] = true;
        let d = self.s.cfg.idom[to] as usize;
        let base = if self.base[d] == usize::MAX { self.trail.len() } else { self.base[d] };
        match self.facts[to].take() {
            None => {
                let mut fs: Vec<(u32, Ty)> = Vec::new();
                let mut n = self.trail.len();
                while n > base && fs.len() < MAX_FACTS {
                    n -= 1;
                    let v = self.trail[n].0;
                    if self.s.cfg.dominates(self.s.def[v as usize].0 as usize, d) && !has_fact(&fs, v) {
                        fs.push((v, self.cur[v as usize]));
                    }
                }
                self.facts[to] = Some(fs);
            }
            Some(old) => {
                let mut fs: Vec<(u32, Ty)> = Vec::new();
                let mut k = 0;
                while k < old.len() {
                    let ty = self.t.join(old[k].1, self.cur[old[k].0 as usize]);
                    if ty != ANY {
                        fs.push((old[k].0, ty));
                    }
                    k += 1;
                }
                self.facts[to] = Some(fs);
            }
        }
    }

    // ---- What is found out ----

    /// Leave block `b` by the side exit of instruction `k`.
    fn leave(&mut self, b: usize, k: usize) {
        let f = self.f;
        if let SsaInstr::Prim { op: PrimOp::BsStartMatch, args, .. } = &f.blocks[b].instrs[k] {
            let v = self.canon(args[0]);
            let k = self.t.kinds(BITS | CTX);
            self.rule_out(v, k);
            self.settle();
        }
    }

    fn assume_arm(&mut self, term: &SsaTerm, arm: u32) {
        match term {
            SsaTerm::Branch { cond, .. } => self.assume(*cond, arm == ir::ARM_THEN),
            SsaTerm::Switch { val, kind, cases, .. } => {
                if arm >= ir::ARM_CASE0 {
                    self.is_case(*val, *kind, cases[(arm - ir::ARM_CASE0) as usize].key);
                } else {
                    let mut k = 0;
                    while k < cases.len() && !self.dead {
                        self.is_no_case(*val, *kind, cases[k].key);
                        k += 1;
                    }
                }
            }
            _ => {}
        }
        self.settle();
    }

    /// `v` is a `ty` as well as what it was.
    fn narrow(&mut self, v: u32, ty: Ty) {
        let now = self.t.meet(self.cur[v as usize], ty);
        self.becomes(v, now);
    }

    fn rule_out(&mut self, v: u32, ty: Ty) {
        let now = self.t.without(self.cur[v as usize], ty);
        self.becomes(v, now);
    }

    fn becomes(&mut self, v: u32, now: Ty) {
        if now != self.cur[v as usize] {
            self.set(v, now);
            self.todo.push(v);
            if now == NONE {
                self.dead = true;
            }
        }
    }

    /// Whether `v` has its value where the visit is.
    fn defined(&self, v: u32) -> bool {
        let (b, i) = self.s.def[v as usize];
        if b == self.at.0 {
            i < self.at.1
        } else {
            self.s.cfg.dominates(b as usize, self.at.0 as usize)
        }
    }

    /// What a value says of the one it was read out of.
    fn settle(&mut self) {
        let mut k = 0;
        while k < self.todo.len() && !self.dead {
            let v = self.todo[k];
            k += 1;
            let ty = self.cur[v as usize];
            // What is known of a tuple is known of what was read out of it before.
            let mut r = self.s.reads_start[v as usize] as usize;
            while r < self.s.reads_start[v as usize + 1] as usize && !self.dead {
                let (e, idx) = self.s.reads[r];
                if self.defined(e) {
                    if let Some(of) = self.t.element(ty, idx) {
                        self.narrow(e, of);
                    }
                }
                r += 1;
            }
            if self.dead {
                break;
            }
            if let Some(SsaInstr::ConsTail { list, .. }) = self.def(v) {
                // What the tail ends in, the list ends in.
                let list = self.canon(*list);
                let cells = self.t.kinds(CONS);
                let end = self.t.without(ty, cells);
                let end = {
                    let further = self.t.get(ty).term;
                    self.t.join(end, further)
                };
                if self.t.bits(end) & CONS == 0 {
                    let l = self.t.cons(ANY, end);
                    self.narrow(list, l);
                }
            }
            let read = match self.def(v) {
                Some(SsaInstr::TupleGet { tuple, idx, .. }) => Some((*tuple, *idx)),
                Some(SsaInstr::CallBif { mod_atom, fun_atom, args, .. }) => {
                    let (m, f) = (*mod_atom, *fun_atom);
                    let args = args.clone();
                    self.told(m, f, &args, ty)
                }
                _ => None,
            };
            if let Some((tuple, idx)) = read {
                let tuple = self.canon(tuple);
                let now = self.t.with_element(self.cur[tuple as usize], idx, ty);
                self.becomes(tuple, now);
            }
        }
        self.todo.clear();
    }

    /// The result of a built-in function turned out to be a `ty`. For `element/2` with a
    /// constant index, says which element of what it is.
    fn told(&mut self, m: u32, f: u32, args: &[ValId], ty: Ty) -> Option<(ValId, u32)> {
        let row = &bifs::ROWS[self.p.bifs.built_in(m, f, args.len())?];
        if row.ret == Ret::Element {
            return match self.constant(args[0]) {
                Some(i) if i >= 1 && i <= MAX_INDEX => Some((args[1], i as u32 - 1)),
                _ => None,
            };
        }
        if row.ret == Ret::Bool {
            let n = self.t.get(ty);
            if n.bits == ATOM && n.atoms.len() == 1 && (n.atoms[0] == ATOM_TRUE || n.atoms[0] == ATOM_FALSE) {
                let truth = n.atoms[0] == ATOM_TRUE;
                self.told_bool(row, args, truth);
            }
        }
        None
    }

    fn told_bool(&mut self, row: &Row, args: &[ValId], truth: bool) {
        let kinds = match row.function {
            "is_atom" => ATOM,
            "is_binary" => BYTES,
            "is_bitstring" => BITS,
            "is_float" => FLOAT,
            "is_function" => FUN,
            "is_integer" => INT,
            "is_list" => NIL | CONS,
            "is_map" => MAP,
            "is_number" => INT | FLOAT,
            "is_pid" => PID,
            "is_port" => PORT,
            "is_reference" => REF,
            "is_tuple" => TUPLE,
            _ => 0,
        };
        if kinds != 0 {
            let v = self.canon(args[0]);
            let k = self.t.kinds(kinds);
            if truth {
                self.narrow(v, k);
            } else if args.len() == 1 {
                self.rule_out(v, k);
            }
            return;
        }
        let yes = self.t.atom(ATOM_TRUE);
        let no = self.t.atom(ATOM_FALSE);
        match row.function {
            "is_boolean" => {
                let k = self.t.atoms(ATOM_TRUE, ATOM_FALSE);
                let v = self.canon(args[0]);
                if truth {
                    self.narrow(v, k);
                } else {
                    self.rule_out(v, k);
                }
            }
            "is_record" if truth => {
                let k = self.t.kinds(TUPLE | RECORD);
                let v = self.canon(args[0]);
                self.narrow(v, k);
            }
            "not" => {
                let v = self.canon(args[0]);
                self.narrow(v, if truth { no } else { yes });
            }
            "and" if truth => {
                let (a, b) = (self.canon(args[0]), self.canon(args[1]));
                self.narrow(a, yes);
                self.narrow(b, yes);
            }
            "or" if !truth => {
                let (a, b) = (self.canon(args[0]), self.canon(args[1]));
                self.narrow(a, no);
                self.narrow(b, no);
            }
            "=:=" => self.equal(args[0], args[1], truth, true),
            "=/=" => self.equal(args[0], args[1], !truth, true),
            "==" => self.equal(args[0], args[1], truth, false),
            "/=" => self.equal(args[0], args[1], !truth, false),
            _ => {}
        }
    }

    /// `a` and `b` are the same (`truth`), or not; `exact` as `=:=` says it.
    fn equal(&mut self, a: ValId, b: ValId, truth: bool, exact: bool) {
        self.sized(a, b, truth);
        self.sized(b, a, truth);
        let (x, y) = (self.canon(a), self.canon(b));
        let (tx, ty) = (self.cur[x as usize], self.cur[y as usize]);
        let (one_x, one_y) = (self.t.is_single(tx), self.t.is_single(ty));
        if truth {
            // `1 == 1.0`: `==` says the same only of what holds no number.
            if exact || (one_x && self.t.bits(tx) != INT) || (one_y && self.t.bits(ty) != INT) {
                let both = self.t.meet(tx, ty);
                self.becomes(x, both);
                self.becomes(y, both);
            }
        } else {
            if one_y {
                self.rule_out(x, ty);
            }
            if one_x {
                self.rule_out(y, tx);
            }
        }
    }

    /// If `a` is `tuple_size(T)` and `b` a constant: what that says of `T`.
    fn sized(&mut self, a: ValId, b: ValId, truth: bool) {
        let n = match self.constant(b) {
            Some(n) if n >= 0 && n <= MAX_INDEX => n as u32,
            _ => return,
        };
        let tuple = match self.def(self.canon(a)) {
            Some(SsaInstr::CallBif { mod_atom, fun_atom, args, .. }) if args.len() == 1 => {
                match self.p.bifs.built_in(*mod_atom, *fun_atom, 1) {
                    Some(r) if bifs::ROWS[r].function == "tuple_size" => args[0],
                    _ => return,
                }
            }
            _ => return,
        };
        let v = self.canon(tuple);
        let k = self.t.tuple_of_size(n, true);
        if truth {
            self.narrow(v, k);
        } else {
            self.rule_out(v, k);
        }
    }

    fn is_case(&mut self, val: ValId, kind: SwitchKind, key: SwitchKey) {
        let v = self.canon(val);
        match (kind, key) {
            (SwitchKind::TupleArity, SwitchKey::Small(n)) => {
                if n < 0 || n > MAX_INDEX {
                    self.dead = true;
                } else {
                    let k = self.t.tuple_of_size(n as u32, true);
                    self.narrow(v, k);
                }
            }
            (_, SwitchKey::Atom(a)) => {
                let k = self.t.atom(a);
                self.narrow(v, k);
            }
            (_, SwitchKey::Small(n)) => {
                self.sized_case(val, n, true);
                let k = self.t.int(n);
                self.narrow(v, k);
            }
        }
    }

    fn is_no_case(&mut self, val: ValId, kind: SwitchKind, key: SwitchKey) {
        let v = self.canon(val);
        match (kind, key) {
            (SwitchKind::TupleArity, SwitchKey::Small(n)) => {
                if n >= 0 && n <= MAX_INDEX {
                    let k = self.t.tuple_of_size(n as u32, true);
                    self.rule_out(v, k);
                }
            }
            (_, SwitchKey::Atom(a)) => {
                // Of any atom, one less is still any atom.
                let few = !self.t.get(self.cur[v as usize]).atoms.is_empty();
                if few {
                    let k = self.t.atom(a);
                    self.rule_out(v, k);
                }
            }
            (_, SwitchKey::Small(n)) => {
                self.sized_case(val, n, false);
                let k = self.t.int(n);
                if self.t.is_single(k) {
                    self.rule_out(v, k);
                }
            }
        }
    }

    fn sized_case(&mut self, val: ValId, n: i64, truth: bool) {
        let tuple = match self.def(self.canon(val)) {
            Some(SsaInstr::CallBif { mod_atom, fun_atom, args, .. }) if args.len() == 1 => {
                match self.p.bifs.built_in(*mod_atom, *fun_atom, 1) {
                    Some(r) if bifs::ROWS[r].function == "tuple_size" => args[0],
                    _ => return,
                }
            }
            _ => return,
        };
        if n < 0 || n > MAX_INDEX {
            return;
        }
        let v = self.canon(tuple);
        let k = self.t.tuple_of_size(n as u32, true);
        if truth {
            self.narrow(v, k);
        } else {
            self.rule_out(v, k);
        }
    }

    /// The test `cond` came out as `truth`.
    fn assume(&mut self, cond: ValId, truth: bool) {
        let f = self.f;
        let (b, i) = self.s.def[self.canon(cond) as usize];
        if i == u32::MAX {
            return;
        }
        let (op, args) = match &f.blocks[b as usize].instrs[i as usize] {
            SsaInstr::Prim { op, args, .. } => (op, args),
            _ => return,
        };
        if args.is_empty() {
            return;
        }
        let v = self.canon(args[0]);
        match op {
            PrimOp::TypeTest(test) => self.tested(v, *test, truth),
            PrimOp::IsFunctionArity => {
                let arity = match self.constant(args[1]) {
                    Some(n) if n >= 0 && n < ANY_ARITY as i64 => n as u32,
                    _ => ANY_ARITY,
                };
                let k = self.t.fun(ANY, arity);
                if truth {
                    self.narrow(v, k);
                } else if arity != ANY_ARITY {
                    self.rule_out(v, k);
                }
            }
            PrimOp::TestArity(n) => {
                let k = self.t.tuple_of_size(*n, true);
                if truth {
                    self.narrow(v, k);
                } else {
                    self.rule_out(v, k);
                }
            }
            PrimOp::IsTaggedTuple { arity, tag_atom } => {
                if *arity == 0 {
                    self.dead |= truth;
                    return;
                }
                let k = self.t.tuple_of_size(*arity, true);
                let tag = self.t.atom(*tag_atom);
                let k = self.t.set_element(k, 0, tag);
                if truth {
                    self.narrow(v, k);
                } else {
                    self.rule_out(v, k);
                }
            }
            PrimOp::IsNativeRecord(_) | PrimOp::IsRecordAccessible(_) if truth => {
                let k = self.t.kinds(RECORD);
                self.narrow(v, k);
            }
            PrimOp::HasMapFields if truth => {
                let k = self.t.kinds(MAP);
                self.narrow(v, k);
                self.keys_of(args);
            }
            PrimOp::Cmp(c) if args.len() == 2 => match c {
                CmpOp::EqExact => self.equal(args[0], args[1], truth, true),
                CmpOp::NeExact => self.equal(args[0], args[1], !truth, true),
                CmpOp::Eq => self.equal(args[0], args[1], truth, false),
                CmpOp::Ne => self.equal(args[0], args[1], !truth, false),
                CmpOp::Lt | CmpOp::Ge => {}
            },
            _ => {}
        }
    }

    /// The map `args[0]` has all the other `args` as keys.
    fn keys_of(&mut self, args: &[ValId]) {
        let key = self.t.get(self.ty(args[0])).key;
        let mut k = 1;
        while k < args.len() {
            let v = self.canon(args[k]);
            self.narrow(v, key);
            k += 1;
        }
    }

    fn tested(&mut self, v: u32, test: TypeTest, truth: bool) {
        let kinds = match test {
            TypeTest::Integer => INT,
            TypeTest::Float => FLOAT,
            TypeTest::Number => INT | FLOAT,
            TypeTest::Atom => ATOM,
            TypeTest::Pid => PID,
            TypeTest::Reference => REF,
            TypeTest::Port => PORT,
            TypeTest::Nil => NIL,
            TypeTest::Binary => BYTES,
            TypeTest::Bitstring => BITS,
            TypeTest::List => NIL | CONS,
            TypeTest::NonEmptyList => CONS,
            TypeTest::Tuple => TUPLE,
            TypeTest::Map => MAP,
            TypeTest::Function => FUN,
            TypeTest::Boolean => 0,
            TypeTest::AnyNativeRecord => RECORD,
        };
        let k = if kinds == 0 { self.t.atoms(ATOM_TRUE, ATOM_FALSE) } else { self.t.kinds(kinds) };
        if truth {
            self.narrow(v, k);
        } else {
            self.rule_out(v, k);
        }
    }

    // ---- Instructions ----

    fn define(&mut self, v: ValId, ty: Ty) {
        self.cur[v.0 as usize] = ty;
        if ty == NONE {
            self.dead = true;
        }
    }

    fn define_kinds(&mut self, v: ValId, kinds: u32) {
        let k = self.t.kinds(kinds);
        self.define(v, k);
    }

    fn represented(&mut self, v: ValId, as_: ValType) {
        if self.f.val_types[v.0 as usize] != as_ {
            self.fault(Fault::Representation, v.0, NONE);
        }
    }

    /// `v` is a term.
    fn term(&mut self, v: ValId) {
        self.represented(v, ValType::Term);
        let ty = self.ty(v);
        if self.t.bits(ty) & !ANY_BITS != 0 {
            self.fault(Fault::Term, v.0, ty);
        }
    }

    fn terms(&mut self, vs: &[ValId]) {
        let mut k = 0;
        while k < vs.len() {
            self.term(vs[k]);
            k += 1;
        }
    }

    fn floats(&mut self, vs: &[ValId]) {
        let mut k = 0;
        while k < vs.len() {
            self.represented(vs[k], ValType::F64);
            k += 1;
        }
    }

    /// `v` must be of these kinds only, or it is a `fault`; from here on it is.
    fn must(&mut self, v: ValId, kinds: u32, fault: Fault) -> Ty {
        self.represented(v, ValType::Term);
        let ty = self.ty(v);
        if self.t.bits(ty) & !kinds != 0 {
            self.fault(fault, v.0, ty);
            return self.t.kinds(kinds);
        }
        ty
    }

    /// Having gone on, `v` is of these kinds.
    fn proved(&mut self, v: ValId, kinds: u32) {
        let k = self.t.kinds(kinds);
        let v = self.canon(v);
        self.narrow(v, k);
        self.settle();
    }

    fn context(&mut self, v: ValId) {
        self.must(v, CTX, Fault::Context);
    }

    fn literal(&mut self, lit: u32) -> Ty {
        if self.lits.is_empty() {
            self.lits.resize(self.p.ssa.literals.len(), NONE);
        }
        if self.lits[lit as usize] == NONE {
            self.lits[lit as usize] = literal(self.t, self.p, lit, LITERAL_DEPTH);
        }
        self.lits[lit as usize]
    }

    fn instr(&mut self, ins: &SsaInstr) {
        match ins {
            SsaInstr::ConstSmall { dst, val } => {
                let ty = self.t.int(*val);
                self.define(*dst, ty);
            }
            SsaInstr::ConstAtom { dst, atom_id } => {
                let a = self.t.atom(*atom_id);
                self.define(*dst, a);
            }
            SsaInstr::ConstNil { dst } => self.define_kinds(*dst, NIL),
            SsaInstr::ConstLiteral { dst, lit } => {
                let ty = self.literal(*lit);
                self.define(*dst, ty);
            }
            SsaInstr::ConstFloatBits { .. }
            | SsaInstr::RedsCheck { .. }
            | SsaInstr::HeapCheck { .. }
            | SsaInstr::Line { .. }
            | SsaInstr::RecvRemove => {}
            // Representations only the optimizer makes.
            SsaInstr::BoxI64 { dst, .. } | SsaInstr::UnboxI64 { dst, .. } => self.fault(Fault::Representation, dst.0, NONE),
            SsaInstr::Add { dst, lhs, rhs, .. }
            | SsaInstr::Sub { dst, lhs, rhs, .. }
            | SsaInstr::Mul { dst, lhs, rhs, .. } => {
                self.terms(&[*lhs, *rhs]);
                let (a, b) = (self.ty(*lhs), self.ty(*rhs));
                let ty = match ins {
                    SsaInstr::Mul { .. } => bifs::arithmetic(self.t, &[a, b]),
                    _ => bifs::sum(self.t, a, b, matches!(ins, SsaInstr::Sub { .. })),
                };
                self.proved(*lhs, INT | FLOAT);
                self.proved(*rhs, INT | FLOAT);
                self.define(*dst, ty);
            }
            SsaInstr::IntDiv { dst, lhs, rhs, .. } | SsaInstr::IntRem { dst, lhs, rhs, .. } => {
                self.terms(&[*lhs, *rhs]);
                self.define_kinds(*dst, INT);
            }
            SsaInstr::CmpEq { lhs, rhs, .. } | SsaInstr::CmpLt { lhs, rhs, .. } => self.terms(&[*lhs, *rhs]),
            SsaInstr::MakeTuple { dst, elems, .. } => {
                self.terms(elems);
                let mut es = Vec::with_capacity(elems.len());
                let mut k = 0;
                while k < elems.len() {
                    es.push(self.ty(elems[k]));
                    k += 1;
                }
                let ty = self.t.tuple(es);
                self.define(*dst, ty);
            }
            SsaInstr::TupleGet { dst, tuple, idx } => {
                self.represented(*tuple, ValType::Term);
                let ty = self.ty(*tuple);
                let e = match self.t.element(ty, *idx) {
                    Some(e) => e,
                    None => {
                        self.fault(Fault::Tuple, tuple.0, ty);
                        ANY
                    }
                };
                self.define(*dst, e);
            }
            SsaInstr::MakeCons { dst, head, tail } => {
                self.terms(&[*head, *tail]);
                let (h, t) = (self.ty(*head), self.ty(*tail));
                let ty = self.t.push(h, t);
                self.define(*dst, ty);
            }
            SsaInstr::ConsHead { dst, list } => {
                let ty = self.must(*list, CONS, Fault::Cons);
                let e = self.t.get(ty).elem;
                self.define(*dst, e);
            }
            SsaInstr::ConsTail { dst, list } => {
                let ty = self.must(*list, CONS, Fault::Cons);
                let e = self.t.tail(ty);
                self.define(*dst, e);
            }
            SsaInstr::CallDirect { dsts, callee, args, .. } => {
                let ty = self.call(callee.0, args);
                if dsts.len() != 1 {
                    self.fault(Fault::Representation, callee.0, NONE);
                } else {
                    self.define(dsts[0], ty);
                }
            }
            SsaInstr::CallBif { dst, mod_atom, fun_atom, args, .. } => {
                let ty = self.call_bif(*mod_atom, *fun_atom, args);
                self.define(*dst, ty);
            }
            SsaInstr::CallApply { dst, mod_val, fun_val, args, .. } => {
                let ty = self.apply(*mod_val, *fun_val, args);
                self.define(*dst, ty);
            }
            SsaInstr::Send { dst, pid, msg, .. } => {
                self.terms(&[*pid, *msg]);
                let ty = self.ty(*msg);
                self.define(*dst, ty);
            }
            SsaInstr::RecvPeek { dst, .. } => self.define(*dst, ANY),
            SsaInstr::RecvWait { timeout, .. } => {
                if let Some(v) = timeout {
                    self.term(*v);
                }
            }
            SsaInstr::MakeFun { dst, callee, free } => {
                self.terms(free);
                let ty = self.make_fun(callee.0, free);
                self.define(*dst, ty);
            }
            SsaInstr::CallFun { dst, fun_val, args, .. } => {
                let ty = self.call_fun(*fun_val, args);
                self.define(*dst, ty);
                self.proved(*fun_val, FUN);
            }
            SsaInstr::Prim { dsts, op, args, .. } => self.prim(dsts, op, args),
        }
        self.settle();
    }

    /// What `func` returns for `args`, as claimed; `NONE` if that is not claimed of them. If it
    /// returns, `args` are what they were then.
    fn call_with(&mut self, func: u32, args: &mut Vec<Ty>) -> Ty {
        self.out.used.push(func);
        let c = &self.p.claims[func as usize];
        let open = self.t.open(args);
        if open {
            let mut k = 0;
            while k < c.open.len() {
                if c.open[k].params == *args {
                    return answer(self.t, &c.open[k], args);
                }
                k += 1;
            }
        }
        if !open || c.open.len() >= self.p.room {
            if let Some(g) = &c.general {
                if self.t.leq_all(args, &g.params) {
                    let ret = answer(self.t, g, args);
                    return self.by_row(func, ret, args);
                }
            }
        }
        self.fault(Fault::Call, func, NONE);
        self.out.wanted.push((func, args.clone()));
        NONE
    }

    /// `ret`, and what the row proved of `func` says.
    fn by_row(&mut self, func: u32, ret: Ty, args: &[Ty]) -> Ty {
        let row = self.p.rows[func as usize];
        if row == u32::MAX || ret == NONE {
            return ret;
        }
        let says = bifs::promised(self.t, &bifs::ROWS[row as usize], args);
        self.t.meet(ret, says)
    }

    fn call(&mut self, func: u32, args: &[ValId]) -> Ty {
        let mut tys = Vec::with_capacity(args.len());
        let mut k = 0;
        while k < args.len() {
            self.represented(args[k], ValType::Term);
            let ty = self.ty(args[k]);
            // A match context goes to a function that goes on matching; nothing else does.
            if self.t.bits(ty) & !(ANY_BITS | CTX) != 0 {
                self.fault(Fault::Term, args[k].0, ty);
            }
            tys.push(ty);
            k += 1;
        }
        let ret = self.call_with(func, &mut tys);
        k = 0;
        while k < args.len() && ret != NONE {
            let v = self.canon(args[k]);
            self.narrow(v, tys[k]);
            k += 1;
        }
        ret
    }

    fn make_fun(&mut self, func: u32, free: &[ValId]) -> Ty {
        let arity = self.p.ssa.functions[func as usize].arity as usize;
        if free.len() > arity {
            self.fault(Fault::Call, func, NONE);
            return self.t.kinds(FUN);
        }
        // Whoever gets it may call it with anything.
        let mut params = Vec::with_capacity(arity);
        params.resize(arity - free.len(), ANY);
        let mut k = 0;
        while k < free.len() {
            params.push(self.ty(free[k]));
            k += 1;
        }
        let ret = self.call_with(func, &mut params);
        self.t.fun(ret, (arity - free.len()) as u32)
    }

    fn call_fun(&mut self, fun: ValId, args: &[ValId]) -> Ty {
        self.term(fun);
        self.terms(args);
        let n = self.t.get(self.ty(fun));
        if n.arity != ANY_ARITY && n.arity as usize != args.len() {
            return NONE;
        }
        if n.row == NO_ROW {
            return n.ret;
        }
        let row = &bifs::ROWS[n.row as usize];
        let mut tys = Vec::with_capacity(args.len());
        let mut k = 0;
        while k < args.len() {
            let want = bifs::taken(self.t, row, k);
            let ty = self.ty(args[k]);
            tys.push(self.t.meet(ty, want));
            k += 1;
        }
        bifs::returned(self.t, row, &tys, None)
    }

    /// A call of a function that is not known, or that the program does not have.
    fn apply(&mut self, m: ValId, f: ValId, args: &[ValId]) -> Ty {
        self.terms(&[m, f]);
        self.terms(args);
        let atoms = match (self.def(self.canon(m)), self.def(self.canon(f))) {
            (Some(SsaInstr::ConstAtom { atom_id: m, .. }), Some(SsaInstr::ConstAtom { atom_id: f, .. })) => Some((*m, *f)),
            _ => None,
        };
        match atoms {
            Some((m, f)) => self.call_bif(m, f, args),
            None => ANY,
        }
    }

    fn call_bif(&mut self, m: u32, f: u32, args: &[ValId]) -> Ty {
        let row = match self.p.bifs.built_in(m, f, args.len()) {
            Some(r) => &bifs::ROWS[r],
            None => {
                self.terms(args);
                return ANY;
            }
        };
        // These two may be asked of a match context.
        if row.function == "byte_size" || row.function == "bit_size" {
            self.must(args[0], ANY_BITS | CTX, Fault::Term);
            self.proved(args[0], BITS | CTX);
            return self.t.kinds(INT);
        }
        self.terms(args);
        let mut tys = Vec::with_capacity(args.len());
        let mut k = 0;
        while k < args.len() {
            let want = bifs::taken(self.t, row, k);
            let v = self.canon(args[k]);
            self.narrow(v, want);
            tys.push(self.cur[v as usize]);
            k += 1;
        }
        let at = match row.ret {
            Ret::Element | Ret::SetElement => self.constant(args[0]),
            Ret::KeyFind => self.constant(args[1]),
            Ret::SpawnOpt => Some(self.p.bifs.monitors(self.t, tys[3]) as i64),
            _ => None,
        };
        let index = match at {
            Some(i) if i >= 0 && i <= MAX_INDEX => Some(i as u32),
            _ => None,
        };
        if let (Ret::Element | Ret::SetElement, Some(i)) = (row.ret, index) {
            let want = self.t.tuple_of_size(i, false);
            let v = self.canon(args[1]);
            self.narrow(v, want);
            tys[1] = self.cur[v as usize];
        } else if row.ret == Ret::Element || row.ret == Ret::SetElement {
            // Whatever the index is, there is an element.
            let least = self.t.get(tys[0]).lo;
            let want = self.t.tuple_of_size(if least > 1 { least as u32 } else { 1 }, false);
            let v = self.canon(args[1]);
            self.narrow(v, want);
            tys[1] = self.cur[v as usize];
        }
        self.settle();
        if row.ret == Ret::Element && index.is_none() {
            if let Some(all) = self.any_of(args[1]) {
                return all;
            }
        }
        bifs::returned(self.t, row, &tys, index)
    }

    /// Any element of the tuple `v`, if it is a literal.
    fn any_of(&mut self, v: ValId) -> Option<Ty> {
        let lit = match self.def(self.canon(v)) {
            Some(SsaInstr::ConstLiteral { lit, .. }) => *lit,
            _ => return None,
        };
        let p = self.p;
        match &p.ssa.literals[lit as usize] {
            LitNode::Tuple(es) => {
                let mut all = NONE;
                let mut k = 0;
                while k < es.len() {
                    let e = self.literal(es[k]);
                    all = self.t.join(all, e);
                    k += 1;
                }
                Some(all)
            }
            _ => None,
        }
    }

    /// The classes of exceptions.
    fn classes(&mut self) -> Ty {
        let error = self.t.atoms(ATOM_ERROR, ATOM_EXIT);
        let throw = self.t.atom(ATOM_THROW);
        self.t.join(error, throw)
    }

    fn prim(&mut self, dsts: &[ValId], op: &PrimOp, args: &[ValId]) {
        match op {
            PrimOp::TypeTest(_)
            | PrimOp::IsFunctionArity
            | PrimOp::IsTaggedTuple { .. }
            | PrimOp::IsNativeRecord(_)
            | PrimOp::IsRecordAccessible(_)
            | PrimOp::Cmp(_)
            | PrimOp::HasMapFields
            | PrimOp::NifStart
            | PrimOp::CheckTimeout => self.terms(args),
            PrimOp::TestArity(_) => {
                self.must(args[0], TUPLE, Fault::Tuple);
            }
            PrimOp::TupleSetElement { idx } => {
                self.terms(args);
                let ty = self.ty(args[0]);
                if self.t.element(ty, *idx).is_none() {
                    self.fault(Fault::Tuple, args[0].0, ty);
                }
                let e = self.ty(args[1]);
                let ty = self.t.set_element(ty, *idx, e);
                self.define(dsts[0], ty);
            }
            PrimOp::UpdateRecord { size, idxs, .. } => {
                self.terms(args);
                let want = self.t.tuple_of_size(*size, true);
                let v = self.canon(args[0]);
                self.narrow(v, want);
                self.settle();
                let mut ty = self.cur[v as usize];
                let mut k = 0;
                while k < idxs.len() {
                    // Nothing is written beyond the tuple.
                    if idxs[k] < *size {
                        let e = self.ty(args[k + 1]);
                        ty = self.t.set_element(ty, idxs[k], e);
                    }
                    k += 1;
                }
                self.define(dsts[0], ty);
            }
            PrimOp::MapGetElements => {
                self.terms(args);
                self.proved(args[0], MAP);
                let v = self.t.get(self.ty(args[0])).val;
                self.keys_of(args);
                let mut k = 0;
                while k < dsts.len() {
                    self.define(dsts[k], v);
                    k += 1;
                }
            }
            PrimOp::MapPutAssoc | PrimOp::MapPutExact => {
                self.terms(args);
                self.proved(args[0], MAP);
                let mut ty = self.ty(args[0]);
                let mut k = 1;
                while k + 1 < args.len() {
                    let (key, val) = (self.ty(args[k]), self.ty(args[k + 1]));
                    ty = bifs::put_pair(self.t, ty, key, val);
                    k += 2;
                }
                self.define(dsts[0], ty);
            }
            PrimOp::PutRecord { create, .. } => {
                self.terms(args);
                if !*create {
                    self.proved(args[0], RECORD);
                }
                self.define_kinds(dsts[0], RECORD);
            }
            PrimOp::GetRecordElements { .. } | PrimOp::GetRecordField { .. } => {
                self.terms(args);
                self.proved(args[0], RECORD);
                let mut k = 0;
                while k < dsts.len() {
                    self.define(dsts[k], ANY);
                    k += 1;
                }
            }
            PrimOp::GetException => {
                let class = self.classes();
                self.define(dsts[0], class);
                self.define(dsts[1], ANY);
                self.define_kinds(dsts[2], TRACE);
            }
            PrimOp::CatchValue => self.define(dsts[0], ANY),
            PrimOp::BuildStacktrace => {
                self.must(args[0], TRACE, Fault::Trace);
                self.define(dsts[0], ANY);
            }
            PrimOp::RawRaise => {
                self.terms(&args[..2]);
                self.must(args[2], TRACE, Fault::Trace);
                // It raises, unless the class is not one.
                let class = self.classes();
                let given = self.ty(args[0]);
                if self.t.leq(given, class) {
                    self.dead = true;
                } else {
                    let a = self.t.atom(ATOM_BADARG);
                    self.define(dsts[0], a);
                }
            }
            PrimOp::ReRaise => {
                self.must(args[0], TRACE, Fault::Trace);
                self.term(args[1]);
                self.dead = true;
            }
            PrimOp::Raise { .. } => {
                self.terms(args);
                self.dead = true;
            }
            PrimOp::FloatFromTerm => {
                self.terms(args);
                self.proved(args[0], INT | FLOAT);
            }
            PrimOp::FloatUnbox => {
                self.must(args[0], FLOAT, Fault::Float);
            }
            PrimOp::FloatBox => {
                self.floats(args);
                self.define_kinds(dsts[0], FLOAT);
            }
            PrimOp::FloatArith(_) => self.floats(args),
            PrimOp::RecvNext | PrimOp::RecvTimeout => {}
            PrimOp::RecvMarkerReserve => self.define_kinds(dsts[0], MARKER),
            PrimOp::RecvMarkerBind => {
                self.must(args[0], MARKER, Fault::Marker);
                self.term(args[1]);
            }
            PrimOp::RecvMarkerUse | PrimOp::RecvMarkerClear => self.terms(args),
            PrimOp::BsStartMatch => {
                self.must(args[0], ANY_BITS | CTX, Fault::Term);
                let same = self.t.bits(self.ty(args[0])) == CTX;
                self.proved(args[0], BITS | CTX);
                self.define_kinds(dsts[0], CTX);
                self.ctx[dsts[0].0 as usize] =
                    if same { self.ctx[self.canon(args[0]) as usize] } else { dsts[0].0 };
            }
            PrimOp::BsGetPosition => {
                self.context(args[0]);
                let of = self.ctx[self.canon(args[0]) as usize];
                let ty = self.t.position(of);
                self.define(dsts[0], ty);
            }
            PrimOp::BsSetPosition => {
                self.context(args[0]);
                let ty = self.must(args[1], POS, Fault::Position);
                if self.t.get(ty).pos != self.ctx[self.canon(args[0]) as usize] {
                    self.fault(Fault::Position, args[1].0, ty);
                }
            }
            PrimOp::BsGetTail => {
                self.context(args[0]);
                self.define_kinds(dsts[0], BITS);
            }
            PrimOp::BsTestTail { .. }
            | PrimOp::BsTestUnit { .. }
            | PrimOp::BsEnsureAtLeast { .. }
            | PrimOp::BsEnsureExactly { .. }
            | PrimOp::BsMatchString { .. }
            | PrimOp::BsEqual { .. } => self.context(args[0]),
            PrimOp::BsGet { kind, unit, .. } => {
                self.context(args[0]);
                self.terms(&args[1..]);
                self.define_kinds(
                    dsts[0],
                    match kind {
                        BsKind::Float => FLOAT,
                        BsKind::Binary if unit % 8 == 0 => BYTES,
                        BsKind::Binary => BITS,
                        _ => INT,
                    },
                );
            }
            PrimOp::BsSkip { .. } => {
                self.context(args[0]);
                self.terms(&args[1..]);
            }
            PrimOp::BsInitWritable => {
                self.terms(args);
                self.define_kinds(dsts[0], BYTES);
            }
            PrimOp::BsCreateBin { segments, .. } => {
                self.terms(args);
                let whole = self.whole_bytes(segments, args);
                self.define_kinds(dsts[0], if whole { BYTES } else { BITS });
            }
            // Representations only the optimizer makes.
            PrimOp::FloatArithUnchecked(_)
            | PrimOp::FloatCmp(_)
            | PrimOp::FloatTrunc { .. }
            | PrimOp::IntBitOp(_)
            | PrimOp::Bif { .. } => self.fault(Fault::Representation, u32::MAX, NONE),
        }
    }

    /// Which of the function's parameters `v` is, or `NEW`.
    fn parameter(&self, v: ValId) -> u32 {
        let v = self.canon(v);
        let entry = &self.f.blocks[0].params;
        let mut same = NEW;
        let mut k = 0;
        while k < entry.len() {
            if entry[k].0 == v {
                same = k as u32;
            }
            k += 1;
        }
        same
    }

    /// Whether every segment is of whole bytes.
    fn whole_bytes(&self, segments: &[BsSegment], args: &[ValId]) -> bool {
        let mut whole = true;
        let mut at = 0;
        let mut k = 0;
        while k < segments.len() {
            let s = &segments[k];
            if s.kind != BsKind::String {
                whole &= match (s.kind, self.constant(args[at + 1])) {
                    (BsKind::Utf8 | BsKind::Utf16 | BsKind::Utf32, _) => true,
                    (_, Some(n)) => s.unit % 8 == 0 || (n & 7) * (s.unit as i64 & 7) % 8 == 0,
                    _ => s.unit % 8 == 0,
                };
                at += 2;
            }
            k += 1;
        }
        whole
    }

    fn returns(&mut self, ty: Ty, same: u32) {
        if ty == NONE {
            return;
        }
        let way = self.s.ways[self.at.0 as usize] as usize;
        while self.out.answers.len() <= way {
            self.out.answers.push(Answer { params: Vec::new(), ret: NONE, same });
        }
        let entry = &self.f.blocks[0].params;
        let first = self.out.answers[way].ret == NONE;
        let mut k = 0;
        while k < entry.len() {
            let p = self.cur[entry[k].0 as usize];
            if first {
                self.out.answers[way].params.push(p);
            } else {
                self.out.answers[way].params[k] = self.t.join(self.out.answers[way].params[k], p);
            }
            k += 1;
        }
        if first || self.out.answers[way].same == same {
            self.out.answers[way].same = same;
        } else {
            self.out.answers[way].same = NEW;
        }
        self.out.answers[way].ret = self.t.join(self.out.answers[way].ret, ty);
    }

    fn terminator(&mut self, term: &SsaTerm) {
        match term {
            SsaTerm::Return(vs) => {
                self.terms(vs);
                if vs.len() == 1 {
                    let ty = self.ty(vs[0]);
                    let same = self.parameter(vs[0]);
                    self.returns(ty, same);
                } else {
                    self.fault(Fault::Representation, u32::MAX, NONE);
                }
            }
            SsaTerm::Jump { .. } | SsaTerm::Unreachable => {}
            SsaTerm::Branch { cond, .. } => self.represented(*cond, ValType::Bool),
            SsaTerm::Switch { val, kind, .. } => {
                self.term(*val);
                if *kind == SwitchKind::TupleArity {
                    self.must(*val, TUPLE, Fault::Tuple);
                }
            }
            SsaTerm::TailCallDirect { callee, args } => {
                let ty = self.call(callee.0, args);
                self.returns(ty, NEW);
            }
            SsaTerm::Raise { reason, .. } => self.term(*reason),
            SsaTerm::TailCallApply { mod_val, fun_val, args } => {
                let ty = self.apply(*mod_val, *fun_val, args);
                self.returns(ty, NEW);
            }
            SsaTerm::TailCallFun { fun_val, args } => {
                let ty = self.call_fun(*fun_val, args);
                self.returns(ty, NEW);
            }
            SsaTerm::TailCallBif { mod_atom, fun_atom, args } => {
                let ty = self.call_bif(*mod_atom, *fun_atom, args);
                self.returns(ty, NEW);
            }
        }
    }
}

/// What a function returns for `args`, which `c` covers: what the answers for such arguments
/// are. Leaves in `args` what they are if it returns.
pub fn answer(t: &mut Types, c: &Claims, args: &mut [Ty]) -> Ty {
    let mut ret = NONE;
    let mut left = Vec::new();
    left.resize(args.len(), NONE);
    let mut k = 0;
    while k < c.answers.len() {
        let a = &c.answers[k];
        let mut may = a.ret != NONE;
        let mut j = 0;
        while may && j < args.len() {
            may = t.meet(args[j], a.params[j]) != NONE;
            j += 1;
        }
        if may {
            let mut one = a.ret;
            if a.same != NEW {
                one = t.meet(one, args[a.same as usize]);
            }
            ret = t.join(ret, one);
            j = 0;
            while j < args.len() {
                let was = t.meet(args[j], a.params[j]);
                left[j] = t.join(left[j], was);
                j += 1;
            }
        }
        k += 1;
    }
    args.copy_from_slice(&left);
    ret
}

/// What a function returns for any arguments `c` covers.
pub fn all_answers(t: &mut Types, c: &Claims) -> Ty {
    let mut ret = NONE;
    let mut k = 0;
    while k < c.answers.len() {
        ret = t.join(ret, c.answers[k].ret);
        k += 1;
    }
    ret
}

const MAX_INDEX: i64 = (1 << 24) - 1;

fn no_step() -> Step {
    Step::Back(usize::MAX)
}

fn has_fact(fs: &[(u32, Ty)], v: u32) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < fs.len() {
        found |= fs[k].0 == v;
        k += 1;
    }
    found
}

/// How far into a literal its type looks.
const LITERAL_DEPTH: u32 = 4;

/// The type of literal `lit`, looking `depth` levels into it (which bounds the recursion).
fn literal(t: &mut Types, p: &Program<'_>, lit: u32, depth: u32) -> Ty {
    let lits = &p.ssa.literals;
    match &lits[lit as usize] {
        LitNode::Small(n) => t.int(*n),
        LitNode::BigInt { .. } => t.kinds(INT),
        LitNode::Atom(a) => t.atom(*a),
        LitNode::Nil => t.kinds(NIL),
        LitNode::FloatBits(_) => t.kinds(FLOAT),
        LitNode::Tuple(es) => {
            if depth == 0 {
                return t.tuple_of_size(es.len() as u32, true);
            }
            let mut tys = Vec::with_capacity(es.len());
            let mut k = 0;
            while k < es.len() {
                tys.push(literal(t, p, es[k], depth - 1));
                k += 1;
            }
            t.tuple(tys)
        }
        LitNode::Cons { .. } => {
            let mut elem = NONE;
            let mut at = lit;
            while let LitNode::Cons { head, tail } = &lits[at as usize] {
                let h = if depth == 0 { ANY } else { literal(t, p, *head, depth - 1) };
                elem = t.join(elem, h);
                at = *tail;
            }
            let end = literal(t, p, at, if depth == 0 { 0 } else { depth - 1 });
            t.cons(elem, end)
        }
        LitNode::Binary { bit_size, .. } => t.kinds(if bit_size % 8 == 0 { BYTES } else { BITS }),
        LitNode::Map { keys, values } => {
            let mut key = NONE;
            let mut val = NONE;
            let mut k = 0;
            while k < keys.len() {
                let a = if depth == 0 { ANY } else { literal(t, p, keys[k], depth - 1) };
                let b = if depth == 0 { ANY } else { literal(t, p, values[k], depth - 1) };
                key = t.join(key, a);
                val = t.join(val, b);
                k += 1;
            }
            t.map(key, val)
        }
        LitNode::ExternalFun { mod_atom, fun_atom, arity } => match p.bifs.built_in(*mod_atom, *fun_atom, *arity as usize) {
            Some(r) => t.built_in(r as u32, *arity),
            None => t.fun(ANY, *arity),
        },
        LitNode::NativeRecord { .. } => t.kinds(RECORD),
    }
}
