//! Shared symbolic layer of the translation validators (L2): hash-consed expressions
//! (`sym`) and the representation-free symbolic semantics of SSA (`ssa`). Clients:
//! `mach_verify` (SSA → Mach) and the optimizer validator (SSA → SSA).

pub mod norm;
pub mod ssa;
pub mod sym;
