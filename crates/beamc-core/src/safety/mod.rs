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
//! `check` is the proof: one visit of every function (`flow`), given the types it is called with, those
//! that hold around its loops and what it returns. They are found by `beamc_oracle::safety`, which is not trusted.

// Loops, `resize` and plain comparisons are used on purpose where clippy suggests idioms that
// Charon/Aeneas model less directly.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_is_multiple_of,
    clippy::match_like_matches_macro,
    clippy::manual_unwrap_or
)]

pub mod bifs;
pub mod flow;
pub mod ty;

use crate::ssa::SsaProgram;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use bifs::{Bifs, ROWS};
use flow::{Calls, Claims, Program, Shape, Violation};
use ty::{Ty, Types, ANY, NONE};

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

/// Prove functions `from..to` of `ssa` safe, given that `found` holds of all others: when every
/// range has been proved, all of it holds. `types` is a copy of `found.types`.
pub fn check(
    ssa: &SsaProgram,
    bifs: &Bifs,
    root: &[bool],
    found: &[Calls],
    types: &mut Types,
    from: usize,
    to: usize,
) -> Result<(), Refused> {
    let rows = proved_rows(ssa, bifs, found, types);
    let p = Program { ssa, bifs, claims: found, rows: &rows, room: 0 };
    let mut lits = Vec::new();
    let mut f = from;
    while f < to {
        check_function(&p, root[f], types, &mut lits, f)?;
        f += 1;
    }
    Ok(())
}

fn check_function(
    p: &Program<'_>,
    root: bool,
    types: &mut Types,
    lits: &mut Vec<u32>,
    f: usize,
) -> Result<(), Refused> {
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
        bad = flow::visit(p, types, lits, f, &shape, c).violation;
    }
    let mut k = 0;
    while bad.is_none() && k < calls.open.len() {
        bad = flow::visit(p, types, lits, f, &shape, &calls.open[k]).violation;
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
            let all = flow::all_answers(types, &open[k]);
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
        flow::Fault::Tuple => "reads an element of what may not be a tuple of that size",
        flow::Fault::Cons => "reads the head or tail of what may not be a non-empty list",
        flow::Fault::Float => "reads a float from what may not be one",
        flow::Fault::Context => "matches a binary with what is not a match context",
        flow::Fault::Position => "moves a match context to what is not one of its positions",
        flow::Fault::Term => "uses something that is not a term as one",
        flow::Fault::Trace => "raises again with what is not a stack trace",
        flow::Fault::Marker => "binds what is not a receive marker",
        flow::Fault::Representation => "uses a value in the wrong representation",
        flow::Fault::Call => "calls a function with arguments nothing is proved for",
        flow::Fault::Claim => "goes around a loop with something else than was claimed",
        flow::Fault::Return => "returns something else than was claimed",
    };
    let blk = &f.blocks[v.block as usize];
    let at = if (v.instr as usize) < blk.instrs.len() {
        format!("{:?}", blk.instrs[v.instr as usize])
    } else {
        format!("{:?}", blk.term)
    };
    format!("block {} {} ({})", v.block, what, at)
}
