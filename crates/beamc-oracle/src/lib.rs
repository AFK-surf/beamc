//! Untrusted whole-program analysis, optimization planner & IRC register allocator (Track 3: opus-opt).
//! Completely outside the TCB: every witness emitted here is validated by `beamc-core`.
//!
//! Pipeline (`analyze_program_for`):
//! 1. `type_chunk`: decode OTP `Type` chunks (untrusted widening seeds);
//! 2. `type_infer`: interprocedural range/shape fixpoint -> `value_facts` certificate;
//! 3. `plan`: inline sites, SROA multi-value returns, Dual ABI specializations;
//! 4. `escape`: non-escaping params, stack allocation, move-on-send, FBIP reuse;
//! 5. run the (deterministic) verified optimizer of `beamc-core` with that witness and
//!    allocate registers (`regalloc`, IRC) on *its output*, so the regalloc witness
//!    refers to the exact SSA the backend will see.

pub mod escape;
pub mod plan;
pub mod regalloc;
pub mod type_chunk;
pub mod type_infer;

use beamc_core::beam::BeamProgram;
use beamc_core::opt::facts;
use beamc_core::ssa::SsaProgram;
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;

/// Everything except register allocation (it depends on the optimized program).
pub fn plan_program(beam: &BeamProgram, ssa: &SsaProgram) -> ProgramWitness {
    let mut seeds = Vec::new();
    for m in &beam.modules {
        if let Some(t) = type_chunk::parse(&m.type_chunk) {
            seeds.extend(t.int_bounds());
        }
    }
    let inf = type_infer::infer(ssa, &seeds);
    let value_facts = inf.witnesses(ssa);
    // Escape analysis uses the facts the core will accept.
    let fx = facts::check(ssa, &value_facts);
    let noescape_params = escape::noescape_params(ssa);
    let escape_hints = escape::escape_hints(ssa, &fx, &noescape_params);
    let sroa_returns = plan::sroa_returns(ssa);
    let type_hints = plan::dual_abi(ssa, &inf, &sroa_returns);
    let inline_sites = plan::inline_sites(ssa, &inf);
    ProgramWitness {
        type_hints,
        inline_sites,
        escape_hints,
        regalloc: Vec::new(),
        value_facts,
        sroa_returns,
        noescape_params,
    }
}

/// Full oracle for one target: plan, predict the verified optimizer's output, allocate.
pub fn analyze_program_for(beam: &BeamProgram, ssa: &SsaProgram, target: Target) -> ProgramWitness {
    let mut w = plan_program(beam, ssa);
    if let Ok(opt) = beamc_core::opt::optimize_program(ssa, &w) {
        w.regalloc = opt.functions.iter().map(|f| regalloc::allocate_function(f, target).0).collect();
    }
    w
}

pub fn analyze_program(beam: &BeamProgram, ssa: &SsaProgram) -> ProgramWitness {
    let target = if cfg!(target_arch = "aarch64") {
        if cfg!(target_os = "macos") {
            Target::MacOSAArch64
        } else {
            Target::LinuxAArch64
        }
    } else {
        Target::LinuxX86_64
    };
    analyze_program_for(beam, ssa, target)
}
