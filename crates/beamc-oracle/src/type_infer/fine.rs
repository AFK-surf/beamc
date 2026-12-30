//! Finds what a proof of memory safety needs (`facts::safe`) besides the facts of the program: what
//! is in the lists, tuples and maps that functions are called with and return, and what they return
//! for which arguments. That starts from nothing and grows until a visit of every function adds
//! nothing. If it is not enough to prove the program safe, `safe::Proof` says where.

use crate::parallel;
use beamc_core::opt::facts::bifs::{self, Bifs, ROWS};
use beamc_core::opt::facts::fine::{self, grown, Answer, Calls, Claims, Local, Program, Shape, NEW};
use beamc_core::opt::facts::safe::{self, Proof, Safety};
use beamc_core::opt::facts::types::*;
use beamc_core::opt::facts::Facts;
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
    facts: &'a Facts,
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
        let ssa = self.ssa;
        let new = || Claims {
            params: args.to_vec(),
            answers: Vec::new(),
            local: Local::new(&ssa.functions[f as usize]),
        };
        let c = &mut self.claims[f as usize];
        if self.types.open(args) {
            if c.open.iter().any(|o| o.params == args) {
                return; // asked for before
            }
            if c.open.len() < ROOM {
                c.open.push(new());
                let k = c.open.len() as u32;
                return self.queue((f, k));
            }
        }
        match &mut c.general {
            None => c.general = Some(new()),
            Some(c) => {
                let times = self.grew.entry((f, 0)).or_default();
                let mut more = false;
                for (p, a) in c.params.iter_mut().zip(args) {
                    let now = grown(&mut self.types, *p, *a, *times, PATIENCE);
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
            let local = std::mem::take(&mut self.claims(this).local);
            let mut c = self.claims(this).clone();
            let p = Program {
                ssa: self.ssa,
                bifs: self.bifs,
                facts: self.facts,
                claims: &self.claims,
                rows: &self.rows,
                room: ROOM,
            };
            let (out, local) = fine::learn(&p, &mut self.types, &mut lits, f, &shape, &c, local);
            c.local = local;
            self.shapes[f] = Some(shape);
            let times = self.grew.get(&this).copied().unwrap_or(0);
            for g in &out.used {
                let cs = &mut self.callers[*g as usize];
                if !cs.contains(&this) {
                    cs.push(this);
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
                    let now = grown(&mut self.types, *p, new, times, PATIENCE);
                    grew |= now != *p;
                    *p = now;
                }
            }
            *self.claims(this) = c;
            if grew {
                self.grew.insert(this, times + 1);
                for k in 0..self.callers[f].len() {
                    self.queue(self.callers[f][k]);
                }
            }
            if !out.wanted.is_empty() {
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
        self.rows = safe::proved_rows(self.ssa, self.bifs, &self.claims, &mut self.types);
    }
}

/// `facts` is what `facts::check` found of `ssa`.
pub fn solve(ssa: &SsaProgram, bifs: &Bifs, facts: &Facts, root: &[bool]) -> Safety {
    let n = ssa.functions.len();
    let mut s = Solver {
        ssa,
        bifs,
        facts,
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

/// Refuse a program that is not proved memory safe, on `threads` threads. `opt::wf` accepts it, and
/// `facts` is what `facts::check` found of it.
pub fn prove(ssa: &SsaProgram, facts: &Facts, threads: usize) -> Result<(), CompileError> {
    let bifs = Bifs::new(ssa);
    let root = safe::roots(ssa);
    let found = solve(ssa, &bifs, facts, &root);
    let proof = Proof::new(ssa, &bifs, facts, &root, &found);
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
            if let Err(r) = proof.check(&mut types, from, (from + STEP).min(n)) {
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
        let again = if x.again { " or itself" } else { "" };
        s.push(format!("{{{}{again}}}{}{}", e.join(", "), if x.exact { "/" } else { "/>=" }, x.size));
    }
    if s.is_empty() { "none".into() } else { s.join(" | ") }
}
