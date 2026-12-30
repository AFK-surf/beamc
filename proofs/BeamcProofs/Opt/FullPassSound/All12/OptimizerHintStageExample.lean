import BeamcProofs.Opt.FullPassSound.All12.OptimizeProgramStaticExample
import BeamcProofs.Opt.FullPassSound.All12.OptimizerHintRunExample
import BeamcProofs.Sim.EndToEnd.OptimizerStatic

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptimizerHintExample

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Sim.EndToEnd
open InlineAndTco InlineAndTco.TailCall
open InlineTcoExample (external)

theorem run_verified {World : Type} {runtime : Runtime World} {contract : ProgramPassContract}
    (valid : contract runtime) {call : ExportedCall} {process : Process World}
    {source target : Program} {sourcePoint targetPoint : Point}
    (before : CoreToFullSsa.program (funIndex := none) tcoBeforeProg external = some source)
    (after : CoreToFullSsa.program (funIndex := none) tcoAfterProg external = some target)
    (linked : source.RuntimeLinked runtime) (callValid : call.ValidFor source)
    (sourceEntry : call.entry source = some sourcePoint)
    (targetEntry : call.entry target = some targetPoint) :
    VerifiedOptimizerRun runtime tcoBeforeProg planWithHint tcoAfterProg source target
      (State.initial sourcePoint process call.args) (State.initial targetPoint process call.args) := by
  have noExternal : ScalarPost.ExternalWithoutCode external := by
    intro _ _ _ _ impossible
    cases impossible
  obtain ⟨between, lowered⟩ := InlineTcoExample.lower_after
  have plain : opt.optimize_program tcoBeforeProg planWithHint = ok (.Ok tcoAfterProg) := by
    simp only [opt.optimize_program, run_with_hint, bind_ok]
    rfl
  apply VerifiedOptimizerRun.of_optimize_program_plain_static valid plain before after noExternal
    ?_ (Pipeline.refines_refl runtime source _) linked callValid sourceEntry targetEntry
  intro stats run execution
  have sameStats : stats = tcoExpectedStats :=
    congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective (run.symm.trans run_with_hint)))
  subst stats
  exact OptimizeProgramStaticExample.fixture_checks_of_runs before lowered after execution
    begin_with_hint replace_with_hint rfl

theorem tail_call_rewrite_with_nonempty_hints :
    planWithHint.type_hints.val ≠ [] ∧ tcoAfterProg ≠ tcoBeforeProg ∧
      opt.optimize_program_with_stats tcoBeforeProg planWithHint =
        ok (.Ok (tcoAfterProg, tcoExpectedStats)) := by
  refine ⟨?_, OptimizeProgramStaticExample.output_changed.symm, run_with_hint⟩
  intro empty
  cases empty

end BeamcProofs.Opt.FullPassSound.OptimizerHintExample
