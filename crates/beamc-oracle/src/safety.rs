//! Finds what `beamc_core::safety` checks: the types every function is called with, those that
//! hold around its loops, and what it returns. They start from nothing and grow until a visit
//! of every function adds nothing. If that is not enough to prove the program safe, `check`
//! says where.

use crate::parallel;
use beamc_core::safety::bifs::{self, Bifs, ROWS};
use beamc_core::safety::flow::{self, Answer, Calls, Claims, Program, Shape, NEW};
use beamc_core::safety::ty::*;
use beamc_core::safety::{self, Safety};
use beamc_core::ssa::SsaProgram;
use beamc_core::CompileError;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

/// One of the claims of a function: `Calls::general`, or `Calls::open` from 1.
type Claim = (u32, u32);

/// How many `Calls::open` a function gets.
const ROOM: usize = 24;

struct Solver<'a> {
    ssa: &'a SsaProgram,
    bifs: &'a Bifs,
    rows: Vec<u32>,
    types: Types,
    claims: Vec<Calls>,
    shapes: Vec<Option<Shape>>,
    /// Who calls each function, as far as seen.
    callers: Vec<Vec<Claim>>,
    /// Claims to visit, the next one last: a function is visited after what it calls.
    todo: Vec<Claim>,
    queued: HashSet<Claim>,
    /// How often a claim grew.
    grew: HashMap<Claim, u32>,
}

/// Types that still grow after they grew this many times say less and less.
const PATIENCE: u32 = 64;

/// `a` joined with `b`, one of the types of a claim that grew `times` times.
fn grown(t: &mut Types, a: Ty, b: Ty, times: u32) -> Ty {
    let both = t.join(a, b);
    if both == a {
        return a;
    }
    let depth = MAX_DEPTH - (times / PATIENCE).min(MAX_DEPTH);
    let mut less = t.limit(both, depth);
    let (was, now) = (t.get(a), t.get(both));
    if times >= PATIENCE && was.bits & INT != 0 && (was.lo, was.hi) != (now.lo, now.hi) {
        less = t.unbounded(less);
    }
    // Of a type that already says less.
    t.join(a, less)
}

impl Solver<'_> {
    fn queue(&mut self, c: Claim) {
        if self.queued.insert(c) {
            self.todo.push(c);
        }
    }

    fn claims(&mut self, (f, k): Claim) -> &mut Claims {
        let c = &mut self.claims[f as usize];
        match k {
            0 => c.general.as_mut().expect("queued functions are called"),
            _ => &mut c.open[k as usize - 1],
        }
    }

    fn call(&mut self, f: u32, args: &[Ty]) {
        let c = &mut self.claims[f as usize];
        let new = || Claims { params: args.to_vec(), answers: Vec::new(), loops: Vec::new() };
        if self.types.open(args) && c.open.len() < ROOM {
            c.open.push(new());
            let k = c.open.len() as u32;
            return self.queue((f, k));
        }
        match &mut c.general {
            None => c.general = Some(new()),
            Some(c) => {
                let times = self.grew.entry((f, 0)).or_default();
                let mut more = false;
                for (p, a) in c.params.iter_mut().zip(args) {
                    let now = grown(&mut self.types, *p, *a, *times);
                    more |= now != *p;
                    *p = now;
                }
                *times += more as u32;
            }
        }
        self.queue((f, 0));
    }

    fn run(&mut self) {
        let mut lits = Vec::new();
        while let Some(this) = self.todo.pop() {
            self.queued.remove(&this);
            let f = this.0 as usize;
            let shape = self.shapes[f].take().unwrap_or_else(|| Shape::new(&self.ssa.functions[f]));
            let mut c = self.claims(this).clone();
            let p = Program { ssa: self.ssa, bifs: self.bifs, claims: &self.claims, rows: &self.rows, room: ROOM };
            let out = flow::visit(&p, &mut self.types, &mut lits, f, &shape, &c);
            self.shapes[f] = Some(shape);
            let times = self.grew.get(&this).copied().unwrap_or(0);
            for g in &out.used {
                let cs = &mut self.callers[*g as usize];
                if !cs.contains(&this) {
                    cs.push(this);
                }
            }
            let mut again = false;
            for (v, ty) in &out.loops {
                match c.loops.binary_search_by_key(v, |x| x.0) {
                    Ok(i) => {
                        let now = grown(&mut self.types, c.loops[i].1, *ty, times);
                        again |= now != c.loops[i].1;
                        c.loops[i].1 = now;
                    }
                    Err(i) => {
                        c.loops.insert(i, (*v, *ty));
                        again = true;
                    }
                }
            }
            let mut grew = false;
            for (k, a) in out.answers.into_iter().enumerate().filter(|x| x.1.ret != NONE) {
                while c.answers.len() <= k {
                    c.answers.push(Answer { params: vec![NONE; a.params.len()], ret: NONE, same: NEW });
                }
                let was = &mut c.answers[k];
                let same = if was.ret == NONE || was.same == a.same { a.same } else { NEW };
                grew |= same != was.same;
                was.same = same;
                for (p, new) in was.params.iter_mut().zip(a.params).chain([(&mut was.ret, a.ret)]) {
                    let now = grown(&mut self.types, *p, new, times);
                    grew |= now != *p;
                    *p = now;
                }
            }
            *self.claims(this) = c;
            if grew || again {
                self.grew.insert(this, times + 1);
            }
            if grew {
                for k in 0..self.callers[f].len() {
                    self.queue(self.callers[f][k]);
                }
            }
            if again {
                self.queue(this);
            } else if !out.wanted.is_empty() {
                self.queue(this);
                for (g, args) in out.wanted.iter().rev() {
                    self.call(*g, args);
                }
            }
        }
    }

    /// Try to prove the rows of `bifs::ROWS` of the functions the program has.
    fn prove_rows(&mut self) {
        for r in 0..ROWS.len() {
            let f = self.bifs.functions[r];
            if f == u32::MAX {
                continue;
            }
            let mut n = 0;
            let (e, e2) = (self.types.variable(1), self.types.variable(2));
            while let Some(args) = bifs::arguments(&mut self.types, &ROWS[r], n, e, e2) {
                self.call(f, &args);
                n += 1;
            }
        }
        self.run();
        self.rows = safety::proved_rows(self.ssa, self.bifs, &self.claims, &mut self.types);
    }
}

pub fn solve(ssa: &SsaProgram, bifs: &Bifs, root: &[bool]) -> Safety {
    let n = ssa.functions.len();
    let mut s = Solver {
        ssa,
        bifs,
        types: Types::new(),
        rows: vec![u32::MAX; n],
        claims: vec![Calls::default(); n],
        shapes: (0..n).map(|_| None).collect(),
        callers: vec![Vec::new(); n],
        todo: Vec::new(),
        queued: HashSet::new(),
        grew: HashMap::new(),
    };
    s.prove_rows();
    for f in (0..n).rev().filter(|f| root[*f]) {
        s.call(f as u32, &vec![ANY; ssa.functions[f].arity as usize]);
    }
    s.run();
    Safety { types: s.types, claims: s.claims }
}

/// Functions checked at a time by one thread.
const STEP: usize = 256;

/// Refuse a program that is not proved memory safe, on `threads` threads.
pub fn prove(ssa: &SsaProgram, threads: usize) -> Result<(), CompileError> {
    let bifs = Bifs::new(ssa);
    let root = safety::roots(ssa);
    let found = solve(ssa, &bifs, &root);
    let n = ssa.functions.len();
    let next = AtomicUsize::new(0);
    // The first function that is refused, whichever thread comes to it.
    let bad: Mutex<Option<(usize, String)>> = Mutex::new(None);
    parallel::broadcast(threads.min(n.div_ceil(STEP)), &|| {
        let mut types = found.types.clone();
        loop {
            let from = next.fetch_add(STEP, Ordering::Relaxed);
            if from >= n {
                return;
            }
            if let Err(r) = safety::check(ssa, &bifs, &root, &found.claims, &mut types, from, (from + STEP).min(n)) {
                let mut bad = bad.lock().unwrap();
                if bad.as_ref().is_none_or(|b| r.function < b.0) {
                    *bad = Some((r.function, format!("{}: it is `{}`", r.message, text(&types, r.ty, &ssa.atom_table))));
                }
                return;
            }
        }
    });
    match bad.into_inner().unwrap() {
        None => Ok(()),
        Some((_, message)) => Err(CompileError::new("safety", message)),
    }
}

/// `ty` in words.
pub fn text(t: &Types, ty: Ty, atoms: &[String]) -> String {
    if ty == ANY {
        return "any".into();
    }
    let n = t.get(ty);
    if n.var != 0 {
        return format!("${}{}", n.var, if n.bits == ANY_BITS { "" } else { "'" });
    }
    let mut s = Vec::new();
    let kinds = [
        (FLOAT, "float"), (NIL, "[]"), (BYTES, "bytes"), (PART, "bits"), (PID, "pid"), (PORT, "port"),
        (REF, "ref"), (RECORD, "record"), (CTX, "CTX"), (POS, "POS"), (TRACE, "TRACE"), (MARKER, "MARKER"),
    ];
    for (k, name) in kinds {
        if n.bits & k != 0 {
            s.push(name.to_string());
        }
    }
    if n.bits & INT != 0 {
        s.push(if n.lo == LEAST && n.hi == MOST { "int".into() } else { format!("{}..{}", n.lo, n.hi) });
    }
    if n.bits & ATOM != 0 {
        s.push(if n.atoms.is_empty() { "atom".into() } else { n.atoms.iter().map(|a| format!("'{}'", atoms[*a as usize])).collect::<Vec<_>>().join("|") });
    }
    if n.bits & CONS != 0 {
        s.push(format!("[{} | {}]", text(t, n.elem, atoms), text(t, n.term, atoms)));
    }
    if n.bits & MAP != 0 {
        s.push(format!("#{{{} => {}}}", text(t, n.key, atoms), text(t, n.val, atoms)));
    }
    if n.bits & FUN != 0 {
        let arity = if n.arity == ANY_ARITY { String::new() } else { format!("/{}", n.arity) };
        s.push(format!("fun{arity} -> {}", text(t, n.ret, atoms)));
    }
    for x in &n.tuples {
        let e: Vec<_> = x.elems.iter().map(|e| text(t, *e, atoms)).collect();
        s.push(format!("{{{}}}{}{}", e.join(", "), if x.exact { "/" } else { "/>=" }, x.size));
    }
    if s.is_empty() { "none".into() } else { s.join(" | ") }
}
