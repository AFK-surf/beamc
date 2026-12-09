import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.FinishExecution
import BeamcProofs.Opt.Extracted.FinishForwarding

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.Finish

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open Pipeline (replaceFunction)

structure RowChecks (p : ssa.SsaProgram) (i : Usize) (f cleaned g : ssa.SsaFunction)
    (external : Exports) (source : Program) where
  cleanedCode : Program
  resultCode : Program
  cleanedLowered : CoreToFullSsa.program (replaceFunction p i cleaned) external = some cleanedCode
  resultLowered : CoreToFullSsa.program (replaceFunction p i g) external = some resultCode
  checkedForward : FinishForwarding.StaticInput cleaned
  first : f ≠ cleaned → ∀ phases : Cleanup.Execution f cleaned,
    Nonempty (Cleanup.StaticInput p i phases external source)
  last : cleaned ≠ g → ∀ phases : Cleanup.Execution cleaned g,
    Nonempty (Cleanup.StaticInput (replaceFunction p i cleaned) i phases external cleanedCode)

/-- Each visited function has a checked no-edit forwarding scan and static
certificates for any cleanup rewrites. Inputs describe actual function rows
and lowerings, with no dynamic replay data. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {p : ssa.SsaProgram} {i : Usize} {f cleaned forwarded g : ssa.SsaFunction} {n : U32},
    Sweep initial.p p i → p.functions.val[i.val]? = some f →
    opt.rewrite.cleanup f = ok cleaned →
    opt.rewrite.forward_single_pred_params cleaned = ok (n, forwarded) →
    opt.rewrite.cleanup forwarded = ok g →
    ∀ {source : Program}, CoreToFullSsa.program p external = some source →
    n = 0#u32 ∧ Nonempty (RowChecks p i f cleaned g external source)

private theorem cleanup_stage {contract : ProgramPassContract} {p : ssa.SsaProgram}
    {i : Usize} {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
    (selected : p.functions.val[i.val]? = some f) (ran : opt.rewrite.cleanup f = ok g)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p i g) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : f ≠ g → ∀ phases : Cleanup.Execution f g,
      Nonempty (Cleanup.StaticInput p i phases external source)) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [Cleanup.replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · exact .ofCleanupStatic ran selected before after outside
      (fun phases => Classical.choice (checked same phases))

private theorem row_stage {contract : ProgramPassContract} {initial : opt.OptRun}
    {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction} {external : Exports} {source : Program}
    (prior : Sweep initial.p p i) (selected : p.functions.val[i.val]? = some f)
    (ran : opt.finish_one f = ok g) (before : CoreToFullSsa.program p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) (checked : StaticInput initial external) :
    ∃ target, CoreToFullSsa.program (replaceFunction p i g) external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨cleaned, forwarded, n, first, forward, last⟩ := Pipeline.finish_one_stages ran
  obtain ⟨rfl, ⟨row⟩⟩ := checked prior selected first forward last before
  have forwardSame := FinishForwarding.unchanged forward row.checkedForward
  subst forwarded
  have firstStage : ProductionOptStage contract source row.cleanedCode :=
    cleanup_stage selected first before row.cleanedLowered outside row.first
  have after : CoreToFullSsa.program (replaceFunction (replaceFunction p i cleaned) i g) external =
      some row.resultCode := by
    rw [Cleanup.replace_twice]
    exact row.resultLowered
  have lastStage : ProductionOptStage contract row.cleanedCode row.resultCode :=
    cleanup_stage (Cleanup.replace_selected selected _) last row.cleanedLowered after outside row.last
  exact ⟨row.resultCode, row.resultLowered,
    ⟨fun runtime valid => (firstStage.sound runtime valid).trans (lastStage.sound runtime valid)⟩⟩

private theorem sweep_stage {contract : ProgramPassContract} {initial : opt.OptRun}
    {p : ssa.SsaProgram} {i : Usize} {external : Exports} {source : Program}
    (sweep : Sweep initial.p p i)
    (before : CoreToFullSsa.program initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) (checked : StaticInput initial external) :
    ∃ target, CoreToFullSsa.program p external = some target ∧ ProductionOptStage contract source target := by
  induction sweep with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | step prior selected ran _ ih =>
    obtain ⟨mid, lowered, earlier⟩ := ih
    obtain ⟨target, after, step⟩ := row_stage (contract := contract) prior selected ran lowered outside checked
    exact ⟨target, after, ⟨fun runtime valid => (earlier.sound runtime valid).trans (step.sound runtime valid)⟩⟩

theorem stage {contract : ProgramPassContract} {run : opt.OptRun} {plan : witness.ProgramWitness}
    {original output : ssa.SsaProgram} {stats : opt.OptStats} {external : Exports}
    {source initial target : Program}
    (ran : opt.opt_finish run original plan = ok (output, stats))
    (before : CoreToFullSsa.program original external = some source)
    (atFinish : CoreToFullSsa.program run.p external = some initial)
    (after : CoreToFullSsa.program output external = some target)
    (earlier : ProductionOptStage contract source initial)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput run external) : ProductionOptStage contract source target := by
  rcases selected_of_run ran with rfl | ⟨_, rfl⟩ | ⟨rows, flagged, _, swept, flags, _, _, rfl⟩
  · exact .ofIdentity contract (Option.some.inj (before.symm.trans after))
  · have same := Option.some.inj (atFinish.symm.trans after)
    exact same ▸ earlier
  · obtain ⟨_, sweep⟩ := sweep_of_run swept
    obtain ⟨code, lowering, later⟩ := sweep_stage (contract := contract) sweep atFinish outside checked
    rw [sweep_program rows, flags_preserve_lowering flags external, after] at lowering
    cases Option.some.inj lowering
    exact ⟨fun runtime valid => (earlier.sound runtime valid).trans (later.sound runtime valid)⟩

end BeamcProofs.Opt.Extracted.Finish
