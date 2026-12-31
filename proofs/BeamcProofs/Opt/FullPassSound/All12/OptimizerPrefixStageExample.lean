import BeamcProofs.Opt.Extracted.OptimizerPrefixStage
import BeamcProofs.Opt.FullPassSound.All12.OptimizerPrefixFoldExample
import BeamcProofs.Opt.FullPassSound.All12.InlineTcoStageExample
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Driver

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptimizerPrefixExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open InlineAndTco InlineAndTco.TailCall
open RealOptimizeProgram (emptyProgramWitness)
open OptimizerFixture (checkpointOfCheck)

theorem fixture_states_of_runs {plan : witness.ProgramWitness}
    (execution : OptimizerPrefix.Execution tcoBeforeProg plan tcoAfterProg tcoExpectedStats)
    (beginRun : opt.opt_begin_checked tcoBeforeProg plan = ok begun)
    (specializeRun : opt.opt_sroa_dualabi converted plan = ok converted) :
    execution.begun = begun ∧ execution.foldChecked = folded ∧
      execution.inlineChecked = converted ∧ execution.prepared = prepared := by
  have started : opt.opt_begin tcoBeforeProg plan = ok (.Ok begun) := by
    simp only [opt.opt_begin, checkInput, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, beginRun]
  have atStarted := core.result.Result.Ok.inj (ok_injective (execution.beginRun.symm.trans started))
  have atBegin : execution.begun = begun := by
    rw [execution.startFold, atStarted]
    rfl
  have atFold : execution.folded = folded := by
    have ran := execution.foldRun
    rw [atBegin, foldEval] at ran
    exact ok_injective ran.symm
  have atFirstCheck : execution.foldChecked = folded := by
    have ran := execution.foldCheck
    rw [atFold, checkpointOfCheck (run := folded) checkInput] at ran
    exact ok_injective ran.symm
  have atInline : execution.inlined = converted := by
    have ran := execution.inlineRun
    rw [atFirstCheck, tcoEval] at ran
    exact ok_injective ran.symm
  have atSecondCheck : execution.inlineChecked = converted := by
    have ran := execution.inlineCheck
    rw [atInline, checkpointOfCheck (run := converted) checkConverted] at ran
    exact ok_injective ran.symm
  have atSpecialize : execution.specialized = converted := by
    have ran := execution.specializeRun
    rw [atSecondCheck, specializeRun] at ran
    exact ok_injective ran.symm
  have atThirdCheck : execution.specializationChecked = converted := by
    have ran := execution.specializeCheck
    rw [atSpecialize, checkpointOfCheck (run := converted) checkConverted] at ran
    exact ok_injective ran.symm
  have atPrepare : execution.prepared = prepared := by
    have ran := execution.prepareRun
    rw [atThirdCheck, prepareEval] at ran
    exact ok_injective ran.symm
  exact ⟨atBegin, atFirstCheck, atSecondCheck, atPrepare⟩

theorem fixture_states
    (execution : OptimizerPrefix.Execution tcoBeforeProg emptyProgramWitness
      tcoAfterProg tcoExpectedStats) :
    execution.begun = begun ∧ execution.foldChecked = folded ∧
      execution.inlineChecked = converted ∧ execution.prepared = prepared :=
  fixture_states_of_runs execution beginEval replaceEval

/-- The dual-width top-level run reaches a changed prefix. Its checked
lowerings are related by the same prefix theorem used for symbolic inputs. -/
theorem self_tail_call_prefix (contract : ProgramPassContract) :
    ∃ (execution : OptimizerPrefix.Execution tcoBeforeProg emptyProgramWitness
        tcoAfterProg tcoExpectedStats) (source target : Program),
      tcoBeforeProg ≠ execution.inlineChecked.p ∧ execution.prepared = prepared ∧
      ssa.verify.verify_code tcoBeforeFn = ok 0#u8 ∧
      ssa.verify.verify_code withLoopHeader = ok 0#u8 ∧
      CoreToFullSsa.program (funIndex := none) tcoBeforeProg InlineTcoExample.external = some source ∧
      CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p InlineTcoExample.external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨execution⟩ := OptimizerPrefix.execution_of_run withStats_eval
  obtain ⟨atBegin, atFold, atInline, atPrepare⟩ := fixture_states execution
  obtain ⟨source, before⟩ := InlineTcoExample.lower_before
  obtain ⟨target, after⟩ := InlineTcoExample.lower_after
  have loweredFold : CoreToFullSsa.program (funIndex := none) execution.foldChecked.p InlineTcoExample.external =
      some source := by rw [atFold]; exact before
  have loweredInline : CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p InlineTcoExample.external =
      some target := by rw [atInline]; exact after
  refine ⟨execution, source, target, ?_, atPrepare, InlineTcoExample.before_verified,
    InlineTcoExample.after_verified, before, loweredInline, ?_⟩
  · rw [atInline]
    exact InlineTcoExample.changed
  · apply ProductionOptStage.ofOptimizeProgramPrefixStatic execution before loweredFold loweredInline
    · rw [atFold]
      exact InlineTco.CheckedKeys.of_empty rfl
    · intro _ _ _ _ impossible
      cases impossible
    · rw [atBegin]
      exact fold_checks before
    · rw [atFold]
      exact InlineTcoExample.checked_fixture after
    · exact Fold.ExportsNotApplyUnder.of_arity (by decide)

end BeamcProofs.Opt.FullPassSound.OptimizerPrefixExample
