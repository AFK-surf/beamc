import BeamcProofs.Opt.Extracted.OptimizerStaticStage
import BeamcProofs.Opt.FullPassSound.All12.OptimizerFinishExample
import BeamcProofs.Opt.FullPassSound.All12.OptimizerMiddleStageExample

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptimizeProgramStaticExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open InlineAndTco InlineAndTco.TailCall
open InlineTcoExample (external)
open RealOptimizeProgram (emptyProgramWitness)

theorem plain_run : opt.optimize_program tcoBeforeProg emptyProgramWitness = ok (.Ok tcoAfterProg) := by
  simp only [opt.optimize_program, withStats_eval, bind_ok]
  rfl

theorem output_changed : tcoBeforeProg ≠ tcoAfterProg := by
  intro same
  have blocks := congrArg (fun p : ssa.SsaProgram =>
    p.functions.val.head?.map (fun f => f.blocks.val.length)) same
  change some 1 = some 2 at blocks
  cases blocks

theorem fixture_checks_of_runs {contract : ProgramPassContract} {plan : witness.ProgramWitness} {source mid target : Program}
    (before : CoreToFullSsa.program (funIndex := none) tcoBeforeProg external = some source)
    (between : CoreToFullSsa.program (funIndex := none) converted.p external = some mid)
    (after : CoreToFullSsa.program (funIndex := none) tcoAfterProg external = some target)
    (execution : OptimizerPrefix.Execution tcoBeforeProg plan tcoAfterProg tcoExpectedStats)
    (beginRun : opt.opt_begin_checked tcoBeforeProg plan = ok begun)
    (specializeRun : opt.opt_sroa_dualabi converted plan = ok converted)
    (noPlans : plan.sroa_returns.val = []) :
    Nonempty (OptimizerPrefix.StaticInput contract execution external) := by
  obtain ⟨atBegin, atFold, atInline, atPrepare⟩ :=
    OptimizerPrefixExample.fixture_states_of_runs execution beginRun specializeRun
  have ran := execution.specializeRun
  rw [atInline, specializeRun] at ran
  have atSpecialize : execution.specialized = converted := ok_injective ran.symm
  refine ⟨{
    foldedCode := source
    inlinedCode := mid
    preparedCode := mid
    foldLowered := atFold.symm ▸ before
    inlineLowered := atInline.symm ▸ between
    prepareLowered := atPrepare.symm ▸ between
    inlineKeys := InlineTco.CheckedKeys.of_empty (atFold.symm ▸ (show folded.keys.val = [] from rfl))
    fold := atBegin.symm ▸ OptimizerPrefixExample.fold_checks (contract := contract) before
    callees := Fold.ExportsNotApplyUnder.of_arity (by decide)
    inlineTco := atFold.symm ▸ InlineTcoExample.checked_fixture between
    specialize := ⟨atSpecialize.symm ▸ (show converted.specs.val = [] from rfl),
      fun different => (different noPlans).elim⟩
    rounds := atPrepare.symm ▸ OptimizerMiddleExample.round_checks between after
    finish := ?_ }⟩
  intro last reached
  have active : opt.rounds_enabled prepared = ok true := by
    have skip : opt.skip prepared = ok false := rfl
    simp [opt.rounds_enabled, skip, bind_ok]
  have same : last = stable := by
    rcases reached with ⟨disabled, _⟩ | ⟨_, loopRun⟩
    · rw [atPrepare, active] at disabled
      cases ok_injective disabled
    · rw [atPrepare] at loopRun
      exact ok_injective (loopRun.symm.trans roundsEval)
  rw [same]
  exact @OptimizerFinishExample.checked external

theorem fixture_checks {contract : ProgramPassContract} {source mid target : Program}
    (before : CoreToFullSsa.program (funIndex := none) tcoBeforeProg external = some source)
    (between : CoreToFullSsa.program (funIndex := none) converted.p external = some mid)
    (after : CoreToFullSsa.program (funIndex := none) tcoAfterProg external = some target)
    (execution : OptimizerPrefix.Execution tcoBeforeProg emptyProgramWitness tcoAfterProg tcoExpectedStats) :
    Nonempty (OptimizerPrefix.StaticInput contract execution external) :=
  fixture_checks_of_runs (contract := contract) before between after execution beginEval replaceEval rfl

/-- Both platform widths execute the real optimizer on a self tail call.
The optimizer adopts the changed loop after both input and output checks. -/
theorem self_tail_call_optimizer (contract : ProgramPassContract) :
    ∃ source target,
      opt.optimize_program_with_stats tcoBeforeProg emptyProgramWitness =
        ok (.Ok (tcoAfterProg, tcoExpectedStats)) ∧
      opt.optimize_program tcoBeforeProg emptyProgramWitness = ok (.Ok tcoAfterProg) ∧
      tcoBeforeProg ≠ tcoAfterProg ∧
      tcoExpectedStats.fell_back = false ∧
      opt.wf.check_program tcoBeforeProg = ok (.Ok ()) ∧
      opt.wf.check_program tcoAfterProg = ok (.Ok ()) ∧
      ssa.verify.verify_code tcoBeforeFn = ok 0#u8 ∧
      opt.verify_all tcoAfterProg = ok true ∧
      CoreToFullSsa.program (funIndex := none) tcoBeforeProg external = some source ∧
      CoreToFullSsa.program (funIndex := none) tcoAfterProg external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨source, before⟩ := InlineTcoExample.lower_before
  obtain ⟨mid, middle⟩ := InlineTcoExample.lower_after
  obtain ⟨target, after⟩ := InlineTcoExample.lower_stable
  have noExternal : ScalarPost.ExternalWithoutCode external := by
    intro _ _ _ _ impossible
    cases impossible
  refine ⟨source, target, withStats_eval, plain_run, output_changed, rfl, checkInput, wellFormedFinal,
    InlineTcoExample.before_verified, codeVerified, before, after, ?_⟩
  apply ProductionOptStage.ofOptimizeProgramPlainStatic plain_run before after noExternal
  intro stats ran execution
  have sameStats : stats = tcoExpectedStats :=
    congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective (ran.symm.trans withStats_eval)))
  subst stats
  exact fixture_checks before middle after execution

end BeamcProofs.Opt.FullPassSound.OptimizeProgramStaticExample
