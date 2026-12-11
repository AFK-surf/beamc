//! Translation validation of SSA → Mach instruction selection.
//!
//! `linear` is the single-pass fragment checker (F0): it checks the final selected
//! `PhysMachFunction` of every function against the lowered SSA function it must implement,
//! one Lean lemma per entry of its template table. (The earlier symbolic-execution validator
//! `verify_selection` is retired; `linear` supersedes it.)

pub mod check;
pub mod linear;

// Spike (bench only): the retired symbolic co-execution validator, restored from 6b2faf4f^ for
// measurement; not wired into the compiler.
pub use check::{form_name, verify_selection_fn, FnVerdict, FORM_COUNT, RULE_COUNT};
