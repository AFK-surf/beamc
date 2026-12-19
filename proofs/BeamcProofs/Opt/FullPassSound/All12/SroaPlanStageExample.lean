import BeamcProofs.Opt.FullPassSound.All12.SroaPlanChecks
import BeamcProofs.Opt.FullPassSound.All12.SroaPlanDomain
import BeamcProofs.Sim.EndToEnd.OptimizerStatic

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Sim.EndToEnd
open OptimizerFixture (checkpointOfCheck)

theorem with_stats_run :
    opt.optimize_program_with_stats input plan = ok (.Ok (output, effects)) :=
  OptimizerFixture.optimizeProgramOfStages checked_input begin_run fold_run
    (checkpointOfCheck checked_input) inline_run (checkpointOfCheck checked_input)
    sroa_run (checkpointOfCheck checked_output) prepare_run rounds_enabled rounds_run finish_run

theorem plain_run : opt.optimize_program input plan = ok (.Ok output) := by
  simp only [opt.optimize_program, with_stats_run, bind_ok]
  rfl

private theorem execution_checks {contract : ProgramPassContract} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (execution : OptimizerPrefix.Execution input plan output effects) :
    Nonempty (OptimizerPrefix.StaticInput contract execution external) := by
  have beginActual : opt.opt_begin input plan = ok (.Ok begun) := by
    simp only [opt.opt_begin, checked_input, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, begin_run]
  have atStarted : execution.started = begun :=
    core.result.Result.Ok.inj (ok_injective (execution.beginRun.symm.trans beginActual))
  have atBegin : execution.begun = begun := by
    rw [execution.startFold, atStarted]
    rfl
  have atFold : execution.folded = folded :=
    ok_injective (execution.foldRun.symm.trans (atBegin.symm ▸ fold_run))
  have atFoldChecked : execution.foldChecked = folded :=
    ok_injective (execution.foldCheck.symm.trans
      (atFold.symm ▸ checkpointOfCheck (run := folded) checked_input))
  have atInline : execution.inlined = folded :=
    ok_injective (execution.inlineRun.symm.trans (atFoldChecked.symm ▸ inline_run))
  have atInlineChecked : execution.inlineChecked = folded :=
    ok_injective (execution.inlineCheck.symm.trans
      (atInline.symm ▸ checkpointOfCheck (run := folded) checked_input))
  have atSpecialize : execution.specialized = replaced :=
    ok_injective (execution.specializeRun.symm.trans (atInlineChecked.symm ▸ sroa_run))
  have atSpecializeChecked : execution.specializationChecked = replaced :=
    ok_injective (execution.specializeCheck.symm.trans
      (atSpecialize.symm ▸ checkpointOfCheck (run := replaced) checked_output))
  have atPrepare : execution.prepared = prepared :=
    ok_injective (execution.prepareRun.symm.trans (atSpecializeChecked.symm ▸ prepare_run))
  refine ⟨{
    foldedCode := source
    inlinedCode := source
    preparedCode := target
    foldLowered := atFoldChecked.symm ▸ before
    inlineLowered := atInlineChecked.symm ▸ before
    prepareLowered := atPrepare.symm ▸ after
    inlineKeys := InlineTco.CheckedKeys.of_empty (atFoldChecked.symm ▸ (show folded.keys.val = [] from rfl))
    fold := atBegin.symm ▸ fold_checks (contract := contract) before
    callees := Fold.ExportsNotApplyUnder.of_arity (by decide)
    inlineTco := atFoldChecked.symm ▸ tco_checks before
    specialize := ⟨atSpecialize.symm ▸ (show replaced.specs.val = [] from rfl),
      atInlineChecked.symm ▸ (fun _ => ⟨plan_ready, function_ids, verified_input, plan_room⟩)⟩
    rounds := atPrepare.symm ▸ round_checks after
    finish := ?_ }⟩
  intro last reached
  have same : last = prepared := by
    rcases reached with ⟨disabled, _⟩ | ⟨_, loopRun⟩
    · rw [atPrepare, rounds_enabled] at disabled
      cases ok_injective disabled
    · rw [atPrepare] at loopRun
      exact ok_injective (loopRun.symm.trans rounds_run)
  rw [same]
  exact @finish_checks

/-- The real optimizer adopts an unboxed-return worker and keeps the exported
wrapper, after checking the input and transformed programs on both word widths. -/
theorem installs_tuple_return_worker :
    plan.sroa_returns.val ≠ [] ∧ output ≠ input ∧
      output.functions.val[1]? = some worker ∧ worker.conv = .UnboxedWorker ∧
      opt.optimize_program input plan = ok (.Ok output) ∧
      opt.wf.check_program input = ok (.Ok ()) ∧
      opt.wf.check_program output = ok (.Ok ()) ∧
      ssa.verify.verify_code sourceFunction = ok 0#u8 ∧ opt.verify_all output = ok true := by
  exact ⟨by simp [plan, vec], changed.symm, rfl, rfl, plain_run, checked_input,
    checked_output, source_code_verified, verify_output⟩

theorem run_verified {World : Type} {runtime : Runtime World} {contract : ProgramPassContract}
    (valid : contract runtime) {call : ExportedCall} {process : Process World}
    {source target : Program} {sourcePoint targetPoint : Point}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) output external = some target)
    (linked : source.RuntimeLinked runtime) (callValid : call.ValidFor source)
    (sourceEntry : call.entry source = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    VerifiedOptimizerRun runtime input plan output source target
      (State.initial sourcePoint process call.args) (State.initial targetPoint process call.args) := by
  have outside : ScalarPost.ExternalWithoutCode external := by
    intro _ _ _ _ impossible
    cases impossible
  apply VerifiedOptimizerRun.of_optimize_program_plain_static valid plain_run before after outside
    ?_ (Pipeline.refines_refl runtime source _) linked callValid sourceEntry targetEntry
  intro stats ran execution
  have sameStats : stats = effects :=
    congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective (ran.symm.trans with_stats_run)))
  subst stats
  exact execution_checks before after execution

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
