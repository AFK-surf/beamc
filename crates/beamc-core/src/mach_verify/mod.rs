//! Translation validation of SSA → Mach instruction selection.
//!
//! `linear` is the single-pass fragment checker (F0): it checks the final selected
//! `PhysMachFunction` of every function against the lowered SSA function it must implement,
//! one Lean lemma per entry of its template table. (The earlier symbolic-execution validator
//! `verify_selection` is retired; `linear` supersedes it.)

pub mod cert;
pub mod linear;
pub mod segprod;
