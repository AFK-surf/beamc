import BeamcProofs.Opt.Extracted.FinishStaticStage
import BeamcProofs.Opt.Extracted.OptimizerMiddleStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok)

/-- Static checks are indexed by a single extracted execution. Every
intermediate program is taken from that execution. -/
structure StaticInput {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) (external : Exports) where
  foldedCode : Program
  inlinedCode : Program
  preparedCode : Program
  foldLowered : CoreToFullSsa.program execution.foldChecked.p external = some foldedCode
  inlineLowered : CoreToFullSsa.program execution.inlineChecked.p external = some inlinedCode
  prepareLowered : CoreToFullSsa.program execution.prepared.p external = some preparedCode
  inlineKeys : InlineTco.CheckedKeys execution.foldChecked
  fold : OptFold.StaticInput execution.begun external
  inlineTco : InlineTco.StaticInput execution.foldChecked external
  specialize : Sroa.DriverChecks execution.inlineChecked execution.specialized plan external
  rounds : ScalarRounds.StaticInput execution.prepared external
  finish : ∀ {last}, ScalarRounds.ReachedFinish execution.prepared last → Finish.StaticInput last external

theorem with_stats_of_plain {p q : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (.Ok q)) :
    ∃ stats, opt.optimize_program_with_stats p plan = ok (.Ok (q, stats)) := by
  unfold opt.optimize_program at ran
  obtain ⟨result, ranWithStats, matched⟩ := (bind_eq_ok _ _ _).mp ran
  cases result with
  | Err error => cases ok_injective matched
  | Ok pair =>
    obtain ⟨output, stats⟩ := pair
    cases ok_injective matched
    exact ⟨stats, ranWithStats⟩

end BeamcProofs.Opt.Extracted.OptimizerPrefix

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- A certificate for the actual optimizer result, including the branch
that discards a rejected candidate and returns the original program. -/
theorem ProductionOptStage.ofOptimizeProgramStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.optimize_program_with_stats p plan = ok (.Ok (output, stats)))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ execution : OptimizerPrefix.Execution p plan output stats,
      Nonempty (OptimizerPrefix.StaticInput execution external)) :
    ProductionOptStage contract source target := by
  obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run ran
  obtain ⟨checks⟩ := checked execution
  obtain ⟨last, _, reached, finished, lowered, earlier⟩ :=
    ofOptimizeProgramThroughRoundsStatic (contract := contract) execution before checks.foldLowered
      checks.inlineLowered checks.prepareLowered checks.inlineKeys outside checks.fold
      checks.inlineTco checks.specialize checks.rounds
  exact Finish.stage finished before lowered after earlier outside (checks.finish reached)

/-- The plain entry point projects the output of the same checked run. -/
theorem ProductionOptStage.ofOptimizeProgramPlainStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    (ran : opt.optimize_program p plan = ok (.Ok output))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program output external = some target)
    (outside : ScalarPost.ExternalWithoutCode external)
    (checked : ∀ {stats : opt.OptStats},
      opt.optimize_program_with_stats p plan = ok (.Ok (output, stats)) →
      ∀ execution : OptimizerPrefix.Execution p plan output stats,
        Nonempty (OptimizerPrefix.StaticInput execution external)) :
    ProductionOptStage contract source target := by
  obtain ⟨_, executed⟩ := OptimizerPrefix.with_stats_of_plain ran
  exact .ofOptimizeProgramStatic executed before after outside (checked executed)

end BeamcProofs.Opt.FullPassSound
