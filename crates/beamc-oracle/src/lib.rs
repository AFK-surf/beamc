//! Untrusted whole-program analysis, optimization planner & IRC register allocator (Track 3: opus-opt).
//! Completely outside the TCB: every witness emitted here is validated by `beamc-core`.
//!
//! Pipeline (`analyze_and_optimize_for`):
//! 1. `type_chunk`: decode OTP `Type` chunks (untrusted widening seeds);
//! 2. `type_infer`: interprocedural range/shape fixpoint -> `value_facts` certificate;
//! 3. `plan`: inline sites, SROA multi-value returns, Dual ABI specializations;
//! 4. `escape`: non-escaping params, stack allocation, move-on-send, FBIP reuse;
//! 5. run the (deterministic) verified optimizer of `beamc-core` with that witness and
//!    allocate registers (`regalloc`, IRC) on *its output*, so the regalloc witness
//!    refers to the exact SSA the backend will see.
//!
//! The driver uses `analyze_and_optimize_for` which returns the optimized SSA alongside
//! the witness, so the backend's V4 pass consumes it directly and the deterministic V3
//! optimizer runs **once** per build (Track 6E: eliminates the 74% double-run reported
//! in `docs/CORPUS_AUDIT.md` §1).

pub mod fbip;
pub mod cut_cert;
pub mod escape;
pub mod parallel;
pub mod plan;
pub mod regalloc;
pub mod safety;
pub mod type_chunk;
pub mod type_infer;

use beamc_core::beam::BeamProgram;
use beamc_core::opt::facts;
use beamc_core::ssa::SsaProgram;
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;

/// Everything except register allocation (it depends on the optimized program).
pub fn plan_program(beam: &BeamProgram, ssa: &SsaProgram) -> ProgramWitness {
    plan_program_timed(beam, ssa, &mut |_| {})
}

/// `plan_program`, calling `mark(stage)` as each planning stage completes (the driver's
/// `--timings`): `oracle.type_infer`, `oracle.facts_check`, `oracle.plan` (escape, SROA,
/// Dual ABI and inline plans, computed concurrently).
pub fn plan_program_timed(
    beam: &BeamProgram,
    ssa: &SsaProgram,
    mark: &mut dyn FnMut(&'static str),
) -> ProgramWitness {
    let (inf, value_facts) = infer_values(beam, ssa);
    mark("oracle.type_infer");
    // Escape analysis uses the facts the core will accept.
    let fx = facts::check(ssa, &value_facts);
    mark("oracle.facts_check");
    plan_with_facts(ssa, &inf, value_facts, &fx, mark)
}

/// Planning step 1: whole-program type/range inference and its `value_facts` certificate.
pub fn infer_values(
    beam: &BeamProgram,
    ssa: &SsaProgram,
) -> (type_infer::Inference, Vec<beamc_core::witness::FuncFactsWitness>) {
    // `Type` chunk bounds seed the widening of their own module's functions only
    // (Track 7C: a program-wide union made widening `O(T^2)` with `T ~ program size`).
    // Index `ssa.atom_table` once (O(A)) and parse per-module `Type` chunks in parallel
    // instead of an O(M * A) linear scan over `atom_table`.
    let mut atom_index: std::collections::HashMap<&str, u32> =
        std::collections::HashMap::with_capacity(ssa.atom_table.len());
    for (idx, atom) in ssa.atom_table.iter().enumerate() {
        atom_index.entry(atom.as_str()).or_insert(idx as u32);
    }
    let parsed_seeds: Vec<Option<(u32, Vec<i64>)>> =
        parallel::par_map_n(beam.modules.len(), |mi| {
            let m = &beam.modules[mi];
            let t = type_chunk::parse(&m.type_chunk)?;
            let a = *atom_index.get(m.name.as_str())?;
            let bounds = t.int_bounds();
            (!bounds.is_empty()).then_some((a, bounds))
        });
    let mut module_seeds: std::collections::HashMap<u32, Vec<i64>> = Default::default();
    for (a, bounds) in parsed_seeds.into_iter().flatten() {
        module_seeds.entry(a).or_default().extend(bounds);
    }
    let inf = type_infer::infer_seeded(ssa, &[], &module_seeds);
    let value_facts = inf.witnesses(ssa);
    (inf, value_facts)
}

/// The planning steps that read the program alone (no inference, no facts): the no-escape
/// parameter fixpoint and the SROA return candidates. The driver overlaps the single-threaded
/// no-escape fixpoint with pool-parallel type inference and SROA return scanning.
#[derive(Debug, Clone)]
pub struct PrePlan {
    pub noescape_params: Vec<beamc_core::witness::NoEscapeParam>,
    pub sroa_returns: Vec<beamc_core::witness::SroaReturnPlan>,
    recursive: Option<beamc_core::opt::util::BitSet>,
}

impl PrePlan {
    /// Assemble a `PrePlan` from its two independently computed parts.
    pub fn from_parts(
        noescape_params: Vec<beamc_core::witness::NoEscapeParam>,
        sroa_returns: Vec<beamc_core::witness::SroaReturnPlan>,
    ) -> Self {
        Self {
            noescape_params,
            sroa_returns,
            recursive: None,
        }
    }

    /// Assemble a `PrePlan` reusing a caller-computed [`beamc_core::opt::callgraph::recursive_set`]
    /// so [`plan_with_pre`] does not re-run Tarjan's SCC over the whole call graph inside
    /// `inline_sites`.
    pub fn from_parts_with_rec(
        noescape_params: Vec<beamc_core::witness::NoEscapeParam>,
        sroa_returns: Vec<beamc_core::witness::SroaReturnPlan>,
        recursive: beamc_core::opt::util::BitSet,
    ) -> Self {
        Self {
            noescape_params,
            sroa_returns,
            recursive: Some(recursive),
        }
    }
}

/// `PrePlan` of `ssa` (the two analyses run concurrently when `threads() > 1`).
pub fn pre_plan(ssa: &SsaProgram) -> PrePlan {
    if parallel::threads() <= 1 {
        let noescape_params = escape::noescape_params(ssa);
        let rec = beamc_core::opt::callgraph::recursive_set(ssa);
        let sroa_returns = plan::sroa_returns_with_rec(ssa, &rec);
        return PrePlan::from_parts_with_rec(noescape_params, sroa_returns, rec);
    }
    let (noescape_params, sroa_returns, rec) = std::thread::scope(|s| {
        let ne = s.spawn(|| escape::noescape_params(ssa));
        let rec = beamc_core::opt::callgraph::recursive_set(ssa);
        let sr = plan::sroa_returns_with_rec(ssa, &rec);
        let ne = ne
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e));
        (ne, sr, rec)
    });
    PrePlan::from_parts_with_rec(noescape_params, sroa_returns, rec)
}

/// Planning step 2, given `fx = facts::check(ssa, &value_facts)` (the facts the core will
/// accept; the driver computes it once and hands the same result to the core):
/// escape hints, SROA returns, Dual ABI and inline plans. `mark` as in
/// `plan_program_timed` (`oracle.plan`).
pub fn plan_with_facts(
    ssa: &SsaProgram,
    inf: &type_infer::Inference,
    value_facts: Vec<beamc_core::witness::FuncFactsWitness>,
    fx: &facts::Facts,
    mark: &mut dyn FnMut(&'static str),
) -> ProgramWitness {
    plan_with_pre(ssa, inf, value_facts, fx, pre_plan(ssa), mark)
}

/// `plan_with_facts` with the inference-independent steps already done (`pre_plan(ssa)`).
pub fn plan_with_pre(
    ssa: &SsaProgram,
    inf: &type_infer::Inference,
    value_facts: Vec<beamc_core::witness::FuncFactsWitness>,
    fx: &facts::Facts,
    pre: PrePlan,
    mark: &mut dyn FnMut(&'static str),
) -> ProgramWitness {
    let PrePlan {
        noescape_params,
        sroa_returns,
        recursive,
    } = pre;
    if let Some(ref rec) = recursive {
        debug_assert_eq!(rec.words.len(), ssa.functions.len().div_ceil(64));
    }
    // The escape hints, the Dual ABI plan and the inline plan are independent read-only
    // analyses of the same program: run them concurrently when `threads() > 1` so their
    // sequential gather/merge phases overlap; stay strictly single-threaded when `threads() <= 1`.
    let (escape_hints, type_hints, inline_sites) = if parallel::threads() <= 1 {
        let hints = escape::escape_hints(ssa, fx, &noescape_params);
        let rec = recursive.unwrap_or_else(|| beamc_core::opt::callgraph::recursive_set(ssa));
        let inline_sites = plan::inline_sites_with_rec(ssa, inf, &rec);
        let type_hints = plan::dual_abi(ssa, inf, &sroa_returns);
        (hints, type_hints, inline_sites)
    } else {
        std::thread::scope(|s| {
            let esc = s.spawn(|| escape::escape_hints(ssa, fx, &noescape_params));
            let inl = s.spawn(|| {
                let rec =
                    recursive.unwrap_or_else(|| beamc_core::opt::callgraph::recursive_set(ssa));
                plan::inline_sites_with_rec(ssa, inf, &rec)
            });
            let type_hints = plan::dual_abi(ssa, inf, &sroa_returns);
            let hints = esc
                .join()
                .unwrap_or_else(|e| std::panic::resume_unwind(e));
            let inline_sites = inl
                .join()
                .unwrap_or_else(|e| std::panic::resume_unwind(e));
            (hints, type_hints, inline_sites)
        })
    };
    mark("oracle.plan");
    ProgramWitness {
        type_hints,
        inline_sites,
        escape_hints,
        regalloc: Vec::new(),
        value_facts,
        sroa_returns,
        noescape_params,
        cut_certs: Vec::new(),
    }
}

/// Oracle output: the planning witness (with register allocation) **and** the
/// deterministic verified optimizer's output — so the driver's V4 pass consumes the same
/// `SsaProgram` the regalloc witness is attached to, without re-running V3.
#[derive(Debug, Clone)]
pub struct OracleResult {
    pub witness: ProgramWitness,
    pub optimized_ssa: SsaProgram,
}

/// Plan, optimize (verified core V3), then allocate registers on the optimized program.
///
/// If the verified optimizer rejects the plan (returns `CompileError`), we fall back to
/// an empty witness — the driver treats it as a baseline build. The optimized SSA and
/// the regalloc witness are always consistent (allocation ran on the SSA returned).
pub fn analyze_and_optimize_for(
    beam: &BeamProgram,
    ssa: &SsaProgram,
    target: Target,
) -> OracleResult {
    let mut w = plan_program(beam, ssa);
    let opt = match beamc_core::opt::optimize_program(ssa, &w) {
        Ok(p) => p,
        Err(_) => {
            // Plan is sound by construction, but keep the safety net; the empty witness
            // is a deterministic baseline path.
            w = ProgramWitness::default();
            match beamc_core::opt::optimize_program(ssa, &w) {
                Ok(p) => p,
                Err(_) => ssa.clone(),
            }
        }
    };
    w.regalloc = parallel::allocate_all(&opt, target);
    OracleResult { witness: w, optimized_ssa: opt }
}

/// Legacy entry: the planning witness alone. Prefer `analyze_and_optimize_for` for new
/// code — this helper runs the verified optimizer twice (once here, once in the caller)
/// and only exists for tests that already measure the shared-optimizer path.
pub fn analyze_program_for(beam: &BeamProgram, ssa: &SsaProgram, target: Target) -> ProgramWitness {
    analyze_and_optimize_for(beam, ssa, target).witness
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
