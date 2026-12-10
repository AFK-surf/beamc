//! V2 `verify_selection`: translation validation of SSA → Mach instruction selection.
//!
//! The validator never re-runs the selector. It symbolically executes the selected
//! `PhysMachFunction` along its control flow (`sym`: hash-consed word expressions) and,
//! in lock step, the SSA function it must implement, checking at every synchronisation
//! point (block entries, calls, runtime calls, returns, safepoints, side exits) that the
//! machine state is a representation of the SSA state. The specification consists of
//! four small tables, each entry of which is meant to carry one Lean lemma:
//!
//! 1. the symbolic transfer of every `MachOp` (`check::step_op`), mirroring `MachStep`;
//! 2. the symbolic meaning of the supported SSA instructions and terminators
//!    (`check::Form`, `check::expand`);
//! 3. the term-representation rewrite rules (`check::Rule`), each counted when used;
//! 4. the runtime-helper contracts (`check::rt_contract`), trusted (README assumptions).
//!
//! Functions using an SSA form without rules yet are reported as *uncovered* (counted per
//! function and per form) instead of being checked; every mismatch in a covered function is
//! a `CompileError` (fail-closed).

pub mod check;
pub mod linear;

pub use check::{form_name, verify_selection_fn, FnVerdict, FORM_COUNT, RULE_COUNT};
