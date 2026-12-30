//! The facts of a function as closely as a proof of memory safety needs them, and that proof.
//!
//! The rules are those of all facts (`facts::transfer`, `facts::refine_arm`), which are given what a
//! type says in a `ValFact` ([`Types::view`]). What they say, the rules here say more of: elements,
//! what a test or a built-in function tells of its operands, and in turn of what those were read
//! out of.
//!
//! The certificate is checked block by block, in any order, each once ([`check`]): it says
//! of every value what it is where it is defined (`Local::vals`), and of every block what else is
//! known where it is entered (`Local::known`), if it is entered at all. Every edge has to bring no
//! more than that, and every instruction has to be entitled to what it reads. There is no other
//! assumption, neither about the order of the blocks nor about loops.
//!
//! The oracle finds the certificate with the same code: [`learn`] adds what does not fit to it, until
//! everything does.

// Plain comparisons where clippy suggests what Charon/Aeneas model less directly.
#![allow(clippy::manual_range_contains, clippy::manual_is_multiple_of)]

use super::bifs::{self, Bifs, Ret, Row};
use super::types::*;
use super::{refine_arm, transfer, EdgeRefine};
use crate::abi::{ATOM_BADARG, ATOM_ERROR, ATOM_EXIT, ATOM_FALSE, ATOM_THROW, ATOM_TRUE};
use crate::opt::cfg::{self, Cfg, DefSite};
use crate::opt::ir;
use crate::ssa::{
    BsKind, BsSegment, CmpOp, LitNode, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, SwitchKey, SwitchKind, TypeTest, ValId,
    ValType,
};
use crate::witness::ValFact;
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

/// What is claimed inside a function, given what it is called with.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Local {
    /// What each value is where it is defined.
    pub vals: Vec<Ty>,
    /// By block, what values from before it are where it is entered; `None` if it is not.
    pub known: Vec<Option<Vec<(u32, Ty)>>>,
}

impl Local {
    /// The claims to begin with: no value, and no way in.
    pub fn new(f: &SsaFunction) -> Local {
        let mut vals = Vec::new();
        vals.resize(f.val_types.len(), NONE);
        let mut known = Vec::new();
        known.resize(f.blocks.len(), None);
        Local { vals, known }
    }
}

/// What is claimed of a function: it is only called with arguments of the types `params`, and
/// returns with one of `answers` then.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claims {
    pub params: Vec<Ty>,
    /// By `Shape::ways`; a `ret` of `NONE` where it does not return.
    pub answers: Vec<Answer>,
    pub local: Local,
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
    /// A value that is more than was claimed, or a way in where none was.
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

/// What a function was found to do.
#[derive(Debug, Clone, Default)]
pub struct Outcome {
    pub answers: Vec<Answer>,
    /// Calls with more than was claimed: `(function, argument types)`.
    pub wanted: Vec<(u32, Vec<Ty>)>,
    /// The functions called.
    pub used: Vec<u32>,
    pub violation: Option<Violation>,
}

/// What is known of a function whatever the types.
pub struct Shape {
    cfg: Cfg,
    defs: Vec<DefSite>,
    /// The value a block parameter always equals, or the value itself.
    canon: Vec<u32>,
    /// The elements read out of each tuple, `(value, index)` from `reads_start` on.
    reads_start: Vec<u32>,
    reads: Vec<(u32, u32)>,
    /// Which `Claims::answers` a block returns with.
    ways: Vec<u32>,
}

/// How many `Claims::answers` are kept apart.
const MAX_WAYS: u32 = 16;

impl Shape {
    pub fn new(f: &SsaFunction) -> Shape {
        let cfg = cfg::build(f);
        let canon = canonical(f, &cfg);
        let mut ways = Vec::new();
        ways.resize(f.blocks.len(), 0);
        let mut way = 0;
        let mut r = 0;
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
        Shape { reads_start, reads, cfg, canon, defs: cfg::def_sites(f), ways }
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

/// The program a function is a part of.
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

/// After how many rounds the bounds of an integer that still grow are given up.
const COUNTED: u32 = 4;
/// How many rounds a claim inside a function grows before it says less.
const ROUNDS: u32 = 12;

/// `a` joined with `b`, a claim that grew `times` times. What still grows says less and less, a
/// level of its depth every `patience` times.
pub fn grown(t: &mut Types, a: Ty, b: Ty, times: u32, patience: u32) -> Ty {
    let mut both = t.join(a, b);
    if both == a {
        return a;
    }
    if times >= COUNTED {
        both = t.widened(a, both);
    }
    let levels = times / patience;
    let less = t.limit(both, MAX_DEPTH.saturating_sub(levels));
    // Of a type that already says less.
    t.join(a, less)
}

/// How much of what one way into a block found out is compared with the others.
const MAX_KNOWN: usize = 64;

/// Check function `func` against `claims`.
pub fn check(p: &Program<'_>, t: &mut Types, lits: &mut Vec<Ty>, func: usize, s: &Shape, claims: &Claims) -> Outcome {
    let mut x = Fine::new(p, t, lits, func, s, claims, claims.local.clone());
    x.blocks();
    x.finish()
}

/// Add to `local` what function `func` does under `claims`, until it says all of it. What the
/// function returns and calls may still be more than was claimed.
pub fn learn(
    p: &Program<'_>,
    t: &mut Types,
    lits: &mut Vec<Ty>,
    func: usize,
    s: &Shape,
    claims: &Claims,
    local: Local,
) -> (Outcome, Local) {
    let mut x = Fine::new(p, t, lits, func, s, claims, local);
    x.learns = true;
    x.learned = true;
    while x.learned {
        x.learned = false;
        x.round += 1;
        x.out = Outcome::default();
        x.blocks();
    }
    let local = x.local.clone();
    (x.finish(), local)
}

/// A function under `claims`, at one place in it.
struct Fine<'a> {
    p: &'a Program<'a>,
    t: &'a mut Types,
    /// The types of the program's literals in `t`; `NONE` where not known yet.
    lits: &'a mut Vec<Ty>,
    f: &'a SsaFunction,
    s: &'a Shape,
    claims: &'a Claims,
    local: Local,
    /// What does not fit `local` is added to it.
    learns: bool,
    /// That was done.
    learned: bool,
    /// How often `local` was gone through while it grew.
    round: u32,
    /// The type of every value, by its canonical name, and as the rules of all facts see it.
    cur: Vec<Ty>,
    vals: Vec<ValFact>,
    /// What `cur` said before a value's type was narrowed in this block.
    trail: Vec<(u32, Ty)>,
    /// The match context a value is, by the value that first held it.
    ctx: Vec<u32>,
    /// Values to look at again, because one read out of them was narrowed.
    todo: Vec<u32>,
    /// What the rules for all facts say of what the instruction defines, and whether it is defined.
    said: Vec<(u32, ValFact, bool)>,
    /// Whether nothing comes here.
    dead: bool,
    out: Outcome,
    at: (u32, u32),
}

impl<'a> Fine<'a> {
    fn new(
        p: &'a Program<'a>,
        t: &'a mut Types,
        lits: &'a mut Vec<Ty>,
        func: usize,
        s: &'a Shape,
        claims: &'a Claims,
        mut local: Local,
    ) -> Fine<'a> {
        let f = &p.ssa.functions[func];
        let nv = f.val_types.len();
        // Nothing is claimed of what `local` leaves out.
        local.vals.resize(nv, NONE);
        local.known.resize(f.blocks.len(), None);
        let mut ctx = Vec::with_capacity(nv);
        let mut cur = Vec::with_capacity(nv);
        let mut vals = Vec::with_capacity(nv);
        let mut k = 0;
        while k < nv {
            ctx.push(k as u32);
            let ty = local.vals[k];
            cur.push(ty);
            vals.push(t.view(ty));
            k += 1;
        }
        Fine {
            p,
            t,
            lits,
            f,
            s,
            claims,
            local,
            learns: false,
            learned: false,
            round: 0,
            cur,
            vals,
            trail: Vec::new(),
            ctx,
            todo: Vec::new(),
            said: Vec::new(),
            dead: false,
            out: Outcome::default(),
            at: (0, 0),
        }
    }

    /// Every block, from what is claimed of it, against what is claimed of all.
    fn blocks(&mut self) {
        let f = self.f;
        self.at = (0, 0);
        self.come_in(0, &[]);
        let mut k = 0;
        while k < f.blocks[0].params.len() {
            let ty = if k < self.claims.params.len() { self.claims.params[k] } else { ANY };
            self.fits(f.blocks[0].params[k].0, ty);
            k += 1;
        }
        let mut r = 0;
        while r < self.s.cfg.rpo.len() {
            let b = self.s.cfg.rpo[r] as usize;
            if self.enter(b) {
                self.block(b);
                self.back(0);
                self.name_params(b, false);
            }
            r += 1;
        }
    }

    fn block(&mut self, b: usize) {
        let f = self.f;
        let blk = &f.blocks[b];
        let mut ds = Vec::new();
        let mut says = Vec::new();
        let mut k = 0;
        while k < blk.instrs.len() && !self.dead {
            self.at.1 = k as u32;
            self.side_exit(&blk.instrs[k]);
            ds.clear();
            ir::instr_defs(&blk.instrs[k], &mut ds);
            says.clear();
            // What a function returns is in `Claims`.
            transfer(f, &self.p.ssa.literals, &blk.instrs[k], &self.vals, &[], &mut says);
            self.instr(&blk.instrs[k], &ds, &says);
            k += 1;
        }
        if self.dead {
            return;
        }
        self.at.1 = blk.instrs.len() as u32;
        self.terminator(&blk.term);
        let mut arms = Vec::new();
        ir::term_arms(&blk.term, &mut arms);
        k = 0;
        while k < arms.len() && !self.dead {
            let refined = refine_arm(f, &self.s.defs, &self.vals, &blk.term, arms[k].0);
            if refined.feasible {
                self.edge(&blk.term, arms[k].0, arms[k].1 .0 as usize, &refined);
            }
            k += 1;
        }
    }

    /// What was found; that it returns no more than it is claimed to is a part of it.
    fn finish(mut self) -> Outcome {
        self.at = (0, 0);
        let mut k = 0;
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
    fn def(&self, v: u32) -> Option<&'a SsaInstr> {
        match self.s.defs[v as usize] {
            DefSite::Instr { block, idx } => Some(&self.f.blocks[block as usize].instrs[idx as usize]),
            _ => None,
        }
    }

    /// The block that defines `v`, or is entered with it.
    fn home(&self, v: u32) -> usize {
        match self.s.defs[v as usize] {
            DefSite::Param { block, .. } | DefSite::Instr { block, .. } => block as usize,
            _ => 0,
        }
    }

    fn constant(&self, v: ValId) -> Option<i64> {
        self.t.constant(self.ty(v))
    }

    // ---- What is claimed ----

    /// Value `v` is a `ty` where it is defined. What is claimed is no less.
    fn claim(&mut self, v: u32, ty: Ty) {
        self.fits(v, ty);
        self.cur[v as usize] = self.local.vals[v as usize];
        self.vals[v as usize] = self.t.view(self.cur[v as usize]);
    }

    /// The claim of `v` covers `ty`.
    fn fits(&mut self, v: u32, ty: Ty) {
        let was = self.local.vals[v as usize];
        if self.t.leq(ty, was) {
            return;
        }
        if self.learns {
            self.local.vals[v as usize] = grown(self.t, was, ty, self.round, ROUNDS);
            self.learned = true;
        } else {
            self.fault(Fault::Claim, v, ty);
        }
    }

    /// Block `to` is entered from here, or with `args` at first.
    fn come_in(&mut self, to: usize, args: &[ValId]) {
        let ps = &self.f.blocks[to].params;
        let mut k = 0;
        while k < args.len() && k < ps.len() {
            // The others are names of what comes from before (`canonical`).
            if self.canon(ps[k]) == ps[k].0 {
                let ty = self.passed(to, args, k);
                self.fits(ps[k].0, ty);
            }
            k += 1;
        }
        match self.local.known[to].take() {
            None if self.learns => {
                let known = self.found_out(to);
                self.local.known[to] = Some(known);
                self.learned = true;
            }
            None => self.fault(Fault::Claim, u32::MAX, NONE),
            Some(known) => {
                let known = self.agreed(known);
                self.local.known[to] = Some(known);
            }
        }
    }

    /// What was found out here of values that are there before `to` is entered.
    fn found_out(&self, to: usize) -> Vec<(u32, Ty)> {
        let mut known: Vec<(u32, Ty)> = Vec::new();
        let mut n = self.trail.len();
        while n > 0 && known.len() < MAX_KNOWN {
            n -= 1;
            let v = self.trail[n].0;
            if self.is_from_before(v, to) && !is_known(&known, v) {
                known.push((v, self.cur[v as usize]));
            }
        }
        known
    }

    /// `known`, which is to hold here as well.
    fn agreed(&mut self, known: Vec<(u32, Ty)>) -> Vec<(u32, Ty)> {
        let mut less = false;
        let mut k = 0;
        while k < known.len() {
            let (v, ty) = known[k];
            if !self.t.leq(self.cur[v as usize], ty) {
                less = true;
                if !self.learns {
                    self.fault(Fault::Claim, v, self.cur[v as usize]);
                }
            }
            k += 1;
        }
        if !less || !self.learns {
            return known;
        }
        self.learned = true;
        let mut out = Vec::new();
        k = 0;
        while k < known.len() {
            let (v, ty) = known[k];
            let now = grown(self.t, ty, self.cur[v as usize], self.round, ROUNDS);
            if !self.t.leq(self.local.vals[v as usize], now) {
                out.push((v, now));
            }
            k += 1;
        }
        out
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
        let mut name = if of != NO_CTX && self.is_from_before(of, to) { of } else { NO_CTX };
        let mut j = 0;
        while of != NO_CTX && j < args.len() && j < ps.len() {
            if self.canon(ps[j]) == ps[j].0 && self.ctx[self.canon(args[j]) as usize] == of {
                name = ps[j].0;
            }
            j += 1;
        }
        self.t.with_position(ty, name)
    }

    /// Whether `v` has its value before `to` is entered, and keeps it while `to` is run again and
    /// again.
    fn is_from_before(&self, v: u32, to: usize) -> bool {
        let at = self.home(v);
        at != to && self.s.cfg.dominates(at, to)
    }

    // ---- The way through a block ----

    /// Whether block `b` is entered at all. If so, what is known there holds now.
    fn enter(&mut self, b: usize) -> bool {
        self.at = (b as u32, 0);
        self.dead = false;
        let known = match &self.local.known[b] {
            Some(known) => known.clone(),
            None => return false,
        };
        let f = self.f;
        let mut k = 0;
        while k < f.blocks[b].params.len() {
            let p = f.blocks[b].params[k];
            if self.canon(p) == p.0 {
                let ty = self.local.vals[p.0 as usize];
                self.cur[p.0 as usize] = ty;
                self.vals[p.0 as usize] = self.t.view(ty);
                self.ctx[p.0 as usize] = p.0;
            }
            k += 1;
        }
        k = 0;
        while k < known.len() {
            let (v, ty) = known[k];
            if v < self.cur.len() as u32 && self.is_from_before(v, b) {
                self.set(v, ty);
            } else {
                self.fault(Fault::Claim, v, ty);
            }
            k += 1;
        }
        self.name_params(b, true);
        true
    }

    /// The parameters of `b` that are other names say what the values do, or nothing.
    fn name_params(&mut self, b: usize, here: bool) {
        let f = self.f;
        let mut k = 0;
        while k < f.blocks[b].params.len() {
            let p = f.blocks[b].params[k];
            if self.canon(p) != p.0 {
                self.vals[p.0 as usize] = if here { self.t.view(self.ty(p)) } else { ValFact::Any };
            }
            k += 1;
        }
    }

    /// `v` is a `ty` here.
    fn set(&mut self, v: u32, ty: Ty) {
        self.trail.push((v, self.cur[v as usize]));
        self.put(v, ty);
    }

    fn put(&mut self, v: u32, ty: Ty) {
        let seen = self.t.view(ty);
        self.cur[v as usize] = ty;
        self.vals[v as usize] = seen;
        let f = self.f;
        let ps = &f.blocks[self.at.0 as usize].params;
        let mut k = 0;
        while k < ps.len() {
            if self.canon(ps[k]) == v {
                self.vals[ps[k].0 as usize] = seen;
            }
            k += 1;
        }
    }

    fn back(&mut self, to: usize) {
        let mut n = self.trail.len();
        while n > to {
            n -= 1;
            let (v, was) = self.trail[n];
            self.put(v, was);
        }
        self.trail.resize(n, (0, NONE));
    }

    /// Where `ins`, which is next, leaves the block before its end.
    fn side_exit(&mut self, ins: &SsaInstr) {
        if let Some(to) = ir::instr_side_exit(ins) {
            let mark = self.trail.len();
            if let SsaInstr::Prim { op: PrimOp::BsStartMatch, args, .. } = ins {
                let v = self.canon(args[0]);
                let k = self.t.kinds(BITS | CTX);
                self.rule_out(v, k);
                self.settle();
            }
            if !self.dead {
                self.come_in(to.0 as usize, &[]);
            }
            self.back(mark);
            self.dead = false;
        }
    }

    /// The edge of `arm` to block `to`, of which `refined` holds.
    fn edge(&mut self, term: &SsaTerm, arm: u32, to: usize, refined: &EdgeRefine) {
        let mark = self.trail.len();
        let mut k = 0;
        while k < refined.n {
            let v = self.canon(refined.vals[k]);
            let now = self.t.both(self.cur[v as usize], refined.facts[k]);
            self.becomes(v, now);
            k += 1;
        }
        self.assume_arm(term, arm);
        if !self.dead {
            let args = ir::arm_args(term, arm).map_or(&[][..], |args| args.as_slice());
            self.come_in(to, args);
        }
        self.back(mark);
        self.dead = false;
    }

    // ---- What is found out ----

    fn assume_arm(&mut self, term: &SsaTerm, arm: u32) {
        match term {
            SsaTerm::Branch { cond, .. } => self.assume(*cond, arm == ir::ARM_THEN),
            SsaTerm::Switch { val, kind, cases, .. } => {
                if arm >= ir::ARM_CASE0 {
                    if let SwitchKey::Small(n) = cases[(arm - ir::ARM_CASE0) as usize].key {
                        if *kind == SwitchKind::Exact {
                            self.sized_case(*val, n, true);
                        } else if n < 0 || n > MAX_INDEX {
                            self.dead = true;
                        }
                    }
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

    /// Whether `v` has its value here.
    fn defined(&self, v: u32) -> bool {
        match self.s.defs[v as usize] {
            DefSite::Instr { block, idx } if block == self.at.0 => idx < self.at.1,
            _ => self.s.cfg.dominates(self.home(v), self.at.0 as usize),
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
        let (op, args) = match self.def(self.canon(cond)) {
            Some(SsaInstr::Prim { op, args, .. }) => (op, args),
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

    /// `v` is a `ty`, and what the rules for all facts say.
    fn define(&mut self, v: ValId, ty: Ty) {
        let mut ty = ty;
        let mut k = 0;
        while k < self.said.len() {
            if self.said[k].0 == v.0 {
                ty = self.t.both(ty, self.said[k].1);
                self.said[k].2 = true;
            }
            k += 1;
        }
        self.claim(v.0, ty);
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

    /// The next instruction is `ins`; what it defines (`ds`) is what `says` says at least.
    fn instr(&mut self, ins: &SsaInstr, ds: &[ValId], says: &[ValFact]) {
        self.said.clear();
        let mut k = 0;
        while k < ds.len() {
            self.said.push((ds[k].0, if k < says.len() { says[k] } else { ValFact::Any }, false));
            k += 1;
        }
        self.rules(ins);
        self.settle();
        k = 0;
        while k < self.said.len() && !self.dead {
            if !self.said[k].2 {
                self.define(ValId(self.said[k].0), ANY);
            }
            k += 1;
        }
    }

    /// What to say of `ins` besides, and what it must be given.
    fn rules(&mut self, ins: &SsaInstr) {
        match ins {
            SsaInstr::ConstSmall { .. } | SsaInstr::ConstAtom { .. } | SsaInstr::ConstNil { .. } => {}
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
        match (self.t.one_atom(self.ty(m)), self.t.one_atom(self.ty(f))) {
            (Some(m), Some(f)) => self.call_bif(m, f, args),
            _ => ANY,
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
            let least = if least > MAX_INDEX { MAX_INDEX } else if least > 1 { least } else { 1 };
            let want = self.t.tuple_of_size(least as u32, false);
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

fn is_known(fs: &[(u32, Ty)], v: u32) -> bool {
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
        LitNode::Atom(_) | LitNode::Nil | LitNode::FloatBits(_) => {
            let says = super::lit_fact(lits, lit);
            t.of(says)
        }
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
