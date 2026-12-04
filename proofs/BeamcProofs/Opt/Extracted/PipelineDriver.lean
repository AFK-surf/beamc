import BeamcProofs.Opt.Extracted.PipelineDriverBoundary
import BeamcProofs.Opt.Extracted.PipelineDriverScalar

namespace BeamcProofs.Opt.Extracted.Pipeline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa

/-- Semantic contracts of the stages scheduled by the extracted Rust driver. -/
structure DriverStageRefinements {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World) : Prop where
  escape : EscapeLink runtime program initial
  fold : ∀ {run out}, opt.opt_fold run = ok out →
    Between runtime program initial run.p out.p
  inlineTco : ∀ {run out}, opt.opt_inline_tco run = ok out →
    Between runtime program initial run.p out.p
  sroaDualAbi : ∀ {run out plan}, opt.opt_sroa_dualabi run plan = ok out →
    Between runtime program initial run.p out.p
  scalar : ScalarStageRefinements runtime program initial
  finish : FinishStageRefinements runtime program initial

theorem optimize_program_with_stats_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : DriverStageRefinements runtime program initial) (checks : OptimizerChecks)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats checks p plan = ok (core.result.Result.Ok (q, stats))) :
    Between runtime program initial p q := by
  unfold opt.optimize_program_with_stats at ran
  obtain ⟨started, begin, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases started with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at ran
  | Ok run =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at ran
    obtain ⟨_, folded, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, firstCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, inlined, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, secondCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, replaced, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨_, finalCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨ready, prepared, ran⟩ := (bind_eq_ok _ _ _).mp ran
    have beforeRounds : Between runtime program initial p ready.p := by
      rw [prepare_rounds_preserves_program prepared,
        checkpoint_preserves_program checks finalCheck]
      apply (begin_refines runtime program initial stages.escape checks begin).trans
      apply (stages.fold folded).trans
      rw [← checkpoint_preserves_program checks firstCheck]
      apply (stages.inlineTco inlined).trans
      rw [← checkpoint_preserves_program checks secondCheck]
      exact stages.sroaDualAbi replaced
    obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
    split at ran
    · obtain ⟨_, rounds, ran⟩ := (bind_eq_ok _ _ _).mp ran
      obtain ⟨⟨_, _⟩, finished, saved⟩ := (bind_eq_ok _ _ _).mp ran
      cases ok_injective saved
      exact finish_refines runtime program initial stages.finish checks
        (beforeRounds.trans (scalar_rounds_refine runtime program initial stages.scalar rounds))
        finished
    · obtain ⟨⟨_, _⟩, finished, saved⟩ := (bind_eq_ok _ _ _).mp ran
      cases ok_injective saved
      exact finish_refines runtime program initial stages.finish checks beforeRounds finished

/-- The real production optimizer preserves finite observable traces and
terminal results for successful executions. The input shape checker and the
facts checker are the explicit operations supplied by the caller. -/
theorem optimize_program_refines {World : Type} (runtime : Runtime World)
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (stages : DriverStageRefinements runtime program initial) (checks : OptimizerChecks)
    {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program checks p plan = ok (core.result.Result.Ok q)) :
    Between runtime program initial p q := by
  unfold opt.optimize_program at ran
  obtain ⟨checked, fromDriver, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases checked with
  | Err err => cases ok_injective ran
  | Ok pair =>
    obtain ⟨_, _⟩ := pair
    cases ok_injective ran
    exact optimize_program_with_stats_refines runtime program initial stages checks fromDriver

/-- An input validator error is returned verbatim before the optimization
pipeline starts. -/
theorem optimize_program_input_rejection (checks : OptimizerChecks) (p : ssa.SsaProgram)
    (plan : witness.ProgramWitness) {error : CompileError}
    (rejected : opt.wf.check_program checks p = ok (core.result.Result.Err error)) :
    opt.optimize_program checks p plan = ok (core.result.Result.Err error) := by
  simp [opt.optimize_program, opt.optimize_program_with_stats, opt.opt_begin, rejected,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]

end BeamcProofs.Opt.Extracted.Pipeline
