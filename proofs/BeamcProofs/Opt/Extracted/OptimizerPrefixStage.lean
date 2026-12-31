import BeamcProofs.Opt.Extracted.OptimizerPrefixExecution
import BeamcProofs.Opt.Extracted.PipelineDriverChecks
import BeamcProofs.Opt.Extracted.EscapeRefinement
import BeamcProofs.Opt.Extracted.OptFoldStaticStage
import BeamcProofs.Opt.Extracted.InlineTcoStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa

theorem begin_preserves_lowering {p : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {begun : opt.OptRun} (run : opt.opt_begin p plan = ok (.Ok begun)) (external : Exports) :
    CoreToFullSsa.program (funIndex := none) begun.p external = CoreToFullSsa.program (funIndex := none) p external := by
  obtain ⟨_, _, _, started⟩ := Pipeline.begin_checks run
  rcases Pipeline.begin_with_facts_result started with same | ⟨_, _, _, _, escaped⟩
  · rw [same]
  · exact (EscapeFlags.program_projection (EscapeFlags.apply_rows escaped).1 external).symm

/-- `opt_begin` keeps the export table (it only installs escape flags in functions). -/
theorem opt_begin_exports_within {p : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {begun : opt.OptRun} (run : opt.opt_begin p plan = ok (.Ok begun)) :
    BeamcProofs.Opt.FullPassSound.Fold.ExportsWithin begun.p p := by
  obtain ⟨_, _, _, started⟩ := Pipeline.begin_checks run
  rcases Pipeline.begin_with_facts_result started with same | ⟨_, _, _, _, escaped⟩
  · rw [same]
    exact .refl p
  · exact .of_functions (EscapeApply.apply_updates_only_functions escaped)

theorem Execution.begin_exports_within {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) :
    BeamcProofs.Opt.FullPassSound.Fold.ExportsWithin execution.begun.p p := by
  have started := opt_begin_exports_within execution.beginRun
  rw [execution.startFold]
  exact started

theorem Execution.begin_lowering {p output : ssa.SsaProgram} {plan : witness.ProgramWitness}
    {stats : opt.OptStats} (execution : Execution p plan output stats) (external : Exports) :
    CoreToFullSsa.program (funIndex := none) execution.begun.p external = CoreToFullSsa.program (funIndex := none) p external := by
  rw [execution.startFold]
  exact begin_preserves_lowering execution.beginRun external

end BeamcProofs.Opt.Extracted.OptimizerPrefix

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- The extracted begin pass keeps the lowered program, including when it
installs escape flags. Fold and Inline/TCO then use the static checks of the
sweeps that ran, through the second checkpoint. -/
theorem ProductionOptStage.ofOptimizeProgramPrefixStatic {contract : ProgramPassContract}
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats)
    {external : Exports} {source folded target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (afterFold : CoreToFullSsa.program (funIndex := none) execution.foldChecked.p external = some folded)
    (afterInline : CoreToFullSsa.program (funIndex := none) execution.inlineChecked.p external = some target)
    (inlineKeys : InlineTco.CheckedKeys execution.foldChecked)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (foldChecks : OptFold.StaticInput contract execution.begun external)
    (inlineChecks : InlineTco.StaticInput execution.foldChecked external)
    (callees : Fold.ExportsNotApplyUnder contract p) :
    ProductionOptStage contract source target := by
  have begun : CoreToFullSsa.program (funIndex := none) execution.begun.p external = some source :=
    (execution.begin_lowering external).trans before
  have foldCode : CoreToFullSsa.program (funIndex := none) execution.folded.p external = some folded := by
    simpa only [Pipeline.checkpoint_preserves_program execution.foldCheck] using afterFold
  have inlineCode : CoreToFullSsa.program (funIndex := none) execution.inlined.p external = some target := by
    simpa only [Pipeline.checkpoint_preserves_program execution.inlineCheck] using afterInline
  have fold : ProductionOptStage contract source folded :=
    .ofOptFoldStatic execution.foldRun begun foldCode outside foldChecks
      (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.within callees execution.begin_exports_within)
  have inline : ProductionOptStage contract folded target :=
    .ofOptInlineTcoStatic execution.inlineRun inlineKeys afterFold inlineCode outside inlineChecks
  exact ⟨fun runtime valid => (fold.sound runtime valid).trans (inline.sound runtime valid)⟩

/-- **The fold stage of `OptimizerParts`** (`foldStage`): `opt_begin`, the fold sweep with its
cleanups and the checkpoint, from the static fold checks of the actual sweep. The begin pass
keeps the lowered program, so the stage is the resumable fold chain
(`ProductionOptStageR.ofOptFoldStatic`) bridged to `StageResumable`. -/
theorem OptimizerPrefix.foldStage_resumable {World : Type} (runtime : Runtime World)
    {contract : ProgramPassContract} (valid : contract runtime)
    {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats)
    {external : Exports} {source folded : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (afterFold : CoreToFullSsa.program (funIndex := none) execution.foldChecked.p external = some folded)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (foldChecks : OptFold.StaticInput contract execution.begun external)
    (callees : Fold.ExportsNotApplyUnder contract p) :
    Top.StageResumable runtime external none p execution.foldChecked.p := by
  have begun : CoreToFullSsa.program (funIndex := none) execution.begun.p external = some source :=
    (execution.begin_lowering external).trans before
  have foldCode : CoreToFullSsa.program (funIndex := none) execution.folded.p external = some folded := by
    simpa only [Pipeline.checkpoint_preserves_program execution.foldCheck] using afterFold
  have stage : ProductionOptStageR contract source folded :=
    .ofOptFoldStatic execution.foldRun begun foldCode outside foldChecks
      (BeamcProofs.Opt.FullPassSound.Fold.ExportsNotApplyUnder.within callees execution.begin_exports_within)
  exact stage.stageResumable (runtime := runtime) valid before afterFold

end BeamcProofs.Opt.FullPassSound
