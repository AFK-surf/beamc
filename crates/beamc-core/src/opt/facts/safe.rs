//! The memory-safety check of a program: no instruction reads a tuple, a list, a boxed float or
//! a match context that it is not known to have.
//!
//! The compiled code reads without looking, as the BEAM does, because the compiler of the
//! language proved before that it may; `erlc` checks its own output (`beam_validator.erl`), but
//! a `.beam` file can say anything. An Island may be hostile, so in a program with Islands what
//! `erlc` proves is proved here again, for every module alike, from the code alone: neither the
//! `Type` chunk nor any annotation is believed. If this cannot prove it safe, it is not compiled.
//!
//! The program is one that `opt::wf` accepts.
//!
//! The proof starts from what the optimizer has checked anyway (`facts::check`) and says more of it
//! (`fine`), for every function: given what it is called with, what its values are and what it
//! returns. `beamc_oracle::type_infer` finds these, and is not trusted.

use super::bifs::{self, Bifs, ROWS};
use super::fine::{self, Calls, Claims, Fault, Program, Shape, Violation};
use super::types::{Ty, Types, ANY, NONE};
use super::Facts;
use crate::ssa::SsaProgram;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// What the oracle found.
#[derive(Debug, Clone, Default)]
pub struct Safety {
    pub types: Types,
    /// Of every function.
    pub claims: Vec<Calls>,
}

/// A function that is not proved safe, and why.
#[derive(Debug, Clone)]
pub struct Refused {
    pub function: usize,
    /// The type that was not good enough.
    pub ty: Ty,
    pub message: String,
}

/// Whether anybody may call function `f` with anything: it is exported or runs at load. (The
/// functions of closures are covered where the closure is made.)
pub fn roots(ssa: &SsaProgram) -> Vec<bool> {
    let mut root = Vec::new();
    root.resize(ssa.functions.len(), false);
    let mut k = 0;
    while k < ssa.exports.len() {
        root[ssa.exports[k].3 .0 as usize] = true;
        k += 1;
    }
    k = 0;
    while k < ssa.on_load.len() {
        root[ssa.on_load[k].0 as usize] = true;
        k += 1;
    }
    root
}

/// A program and what is claimed of it.
pub struct Proof<'a> {
    ssa: &'a SsaProgram,
    bifs: &'a Bifs,
    facts: &'a Facts,
    root: &'a [bool],
    found: &'a Safety,
    rows: Vec<u32>,
}

impl<'a> Proof<'a> {
    /// That `found` holds of `ssa`, of which `facts::check` found `facts` to hold.
    pub fn new(ssa: &'a SsaProgram, bifs: &'a Bifs, facts: &'a Facts, root: &'a [bool], found: &'a Safety) -> Proof<'a> {
        let rows = proved_rows(ssa, bifs, &found.claims, &mut found.types.clone());
        Proof { ssa, bifs, facts, root, found, rows }
    }

    /// Prove functions `from..to` safe, given that what is claimed holds of all others: when
    /// every range has been proved, all of it holds. `types` is a copy of `Safety::types`.
    pub fn check(&self, types: &mut Types, from: usize, to: usize) -> Result<(), Refused> {
        let p = self.program();
        let mut lits = Vec::new();
        let mut f = from;
        while f < to {
            check_function(&p, self.root[f], types, &mut lits, f)?;
            f += 1;
        }
        Ok(())
    }

    /// The program, as `fine` has it.
    pub fn program(&self) -> Program<'_> {
        Program { ssa: self.ssa, bifs: self.bifs, facts: self.facts, claims: &self.found.claims, rows: &self.rows, room: 0 }
    }
}

fn check_function(p: &Program<'_>, root: bool, types: &mut Types, lits: &mut Vec<Ty>, f: usize) -> Result<(), Refused> {
    let calls = &p.claims[f];
    let mut any = !root;
    if let Some(c) = &calls.general {
        any |= covers_any(types, &c.params);
    }
    if !any {
        return Err(refused(p.ssa, f, "nothing is proved for arguments of any type"));
    }
    if calls.general.is_none() && calls.open.is_empty() {
        return Ok(());
    }
    let shape = Shape::new(&p.ssa.functions[f]);
    let mut bad = None;
    if let Some(c) = &calls.general {
        bad = fine::check(p, types, lits, f, &shape, c).violation;
    }
    let mut k = 0;
    while bad.is_none() && k < calls.open.len() {
        bad = fine::check(p, types, lits, f, &shape, &calls.open[k]).violation;
        k += 1;
    }
    match bad {
        None => Ok(()),
        Some(v) => Err(Refused { ty: v.ty, ..refused(p.ssa, f, &told(&p.ssa.functions[f], &v)) }),
    }
}

fn covers_any(types: &mut Types, params: &[Ty]) -> bool {
    let mut any = true;
    let mut k = 0;
    while k < params.len() {
        any &= types.leq(ANY, params[k]);
        k += 1;
    }
    any
}

/// By function, the row of `bifs::ROWS` that the claims prove of it, or `u32::MAX`.
pub fn proved_rows(ssa: &SsaProgram, bifs: &Bifs, found: &[Calls], types: &mut Types) -> Vec<u32> {
    let mut rows = Vec::new();
    rows.resize(ssa.functions.len(), u32::MAX);
    let mut r = 0;
    while r < ROWS.len() {
        let f = bifs.functions[r];
        if f != u32::MAX && proves(&found[f as usize].open, types, r) {
            rows[f as usize] = r as u32;
        }
        r += 1;
    }
    rows
}

fn proves(open: &[Claims], types: &mut Types, r: usize) -> bool {
    let mut n = 0;
    let mut ok = true;
    let mut more = true;
    while ok && more {
        let (e, e2) = (types.variable(1), types.variable(2));
        match bifs::arguments(types, &ROWS[r], n, e, e2) {
            None => more = false,
            Some(args) => {
                let says = bifs::returned(types, &ROWS[r], &args, None);
                ok = returns(open, types, &args, says);
                n += 1;
            }
        }
    }
    ok && n > 0
}

/// Whether one of `open` says that `args` make a `ret`.
fn returns(open: &[Claims], types: &mut Types, args: &[Ty], ret: Ty) -> bool {
    let mut one = false;
    let mut k = 0;
    while k < open.len() {
        if open[k].params == args {
            let all = fine::all_answers(types, &open[k]);
            one |= types.leq(all, ret);
        }
        k += 1;
    }
    one
}

/// The error for function `f`.
pub fn refused(ssa: &SsaProgram, f: usize, why: &str) -> Refused {
    let x = &ssa.functions[f];
    Refused {
        function: f,
        ty: NONE,
        message: format!(
            "{}:{}/{} is not memory safe: {}",
            ssa.atom_table[x.mod_atom as usize], ssa.atom_table[x.fun_atom as usize], x.arity, why
        ),
    }
}

/// What `v` says.
pub fn told(f: &crate::ssa::SsaFunction, v: &Violation) -> String {
    let what = match v.fault {
        Fault::Tuple => "reads an element of what may not be a tuple of that size",
        Fault::Cons => "reads the head or tail of what may not be a non-empty list",
        Fault::Float => "reads a float from what may not be one",
        Fault::Context => "matches a binary with what is not a match context",
        Fault::Position => "moves a match context to what is not one of its positions",
        Fault::Term => "uses something that is not a term as one",
        Fault::Trace => "raises again with what is not a stack trace",
        Fault::Marker => "binds what is not a receive marker",
        Fault::Representation => "uses a value in the wrong representation",
        Fault::Call => "calls a function with arguments nothing is proved for",
        Fault::Claim => "has something else than was claimed",
        Fault::Return => "returns something else than was claimed",
    };
    let blk = &f.blocks[v.block as usize];
    let at = if (v.instr as usize) < blk.instrs.len() {
        format!("{:?}", blk.instrs[v.instr as usize])
    } else {
        format!("{:?}", blk.term)
    };
    format!("block {} {} ({})", v.block, what, at)
}
