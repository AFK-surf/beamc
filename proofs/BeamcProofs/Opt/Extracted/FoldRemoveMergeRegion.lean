import BeamcProofs.Opt.Extracted.FoldRemoveUnreachableRegion
import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Preserve.PruneUses

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound

/-- A successful production merge on the function installed by Fold and
dead-block removal, with all three passes using the same function slot. -/
structure FoldRemoveMergeRegion (input output : ssa.SsaProgram) (fi : Usize)
    (external : Exports) (source target : Program) where
  pruned : ssa.SsaProgram
  prunedCode : Program
  foldRemove : FoldRemoveUnreachableRegion input pruned fi external source prunedCode
  merged : ssa.SsaFunction
  count : U32
  merge : opt.rewrite.merge_blocks foldRemove.compacted = ok (count, merged)
  installed : output = {pruned with functions := pruned.functions.set fi merged}
  targetLowered : CoreToFullSsa.program (funIndex := none) output external = some target
  /-- The verifier facts of the function `remove_unreachable` starts from; the merge input's
  facts follow by `prune_preserves`. -/
  selectedFacts : BeamcProofs.Opt.Preserve.VerifiedFacts foldRemove.selected
  /-- Not yet established at runtime: an open premise. -/
  selectedRows : BeamcProofs.Opt.Preserve.RowsFit foldRemove.selected.blocks.val
  mergeFrame : Cleanup.MergeFrame pruned foldRemove.compacted prunedCode

namespace FoldRemoveMergeRegion

variable {input output : ssa.SsaProgram} {fi : Usize} {external : Exports}
  {source target : Program}

theorem merge_stage (checked : FoldRemoveMergeRegion input output fi external source target) :
    ProductionOptStage (fun _ => True) checked.prunedCode target := by
  have selected : checked.pruned.functions.val[fi.val]? = some checked.foldRemove.compacted :=
    (congrArg (fun p : ssa.SsaProgram => p.functions.val[fi.val]?) checked.foldRemove.installed).trans
      (Cleanup.replace_selected checked.foldRemove.selectedAt checked.foldRemove.compacted)
  obtain ⟨facts, rows⟩ := BeamcProofs.Opt.Preserve.prune_preserves checked.selectedFacts
    checked.selectedRows checked.foldRemove.removal
  exact .ofMergeBlocksVerified checked.merge selected checked.installed checked.foldRemove.targetLowered
    checked.targetLowered
    (fun m n a pc found => (checked.foldRemove.externalOutside m n a pc found).elim)
    facts (BeamcProofs.Opt.Preserve.so_instr_sum_lt rows)
    (fun _ built => BeamcProofs.Opt.Preserve.build_segments_slist_lt built)
    checked.mergeFrame.ids checked.mergeFrame.exported

private theorem invocation_preserved {World : Type} {runtime : Runtime World}
    (checked : FoldRemoveMergeRegion input output fi external source target)
    (runtimeLinked : source.RuntimeLinked runtime) (atomNames : runtime.atomNames = source.atomTable)
    (call : ExportedCall) (valid : call.ValidFor source) :
    checked.prunedCode.RuntimeLinked runtime ∧ call.ValidFor checked.prunedCode := by
  have folded := checked.foldRemove.fold_stage.sound runtime atomNames
  obtain ⟨region, _, reference⟩ := checked.foldRemove.relocated_region
  have signatures := region.layout.closure_signatures region.reference.funs
  rw [← region.funs, reference] at signatures
  have atoms : checked.prunedCode.atomTable = source.atomTable :=
    calc
      _ = checked.pruned.atom_table.val := (CoreToFullSsa.program_tables checked.foldRemove.targetLowered).1
      _ = checked.foldRemove.folded.atom_table.val := by
        have installedAtoms := congrArg (fun p : ssa.SsaProgram => p.atom_table.val) checked.foldRemove.installed
        exact installedAtoms
      _ = checked.foldRemove.foldedCode.atomTable :=
        (CoreToFullSsa.program_tables checked.foldRemove.foldedLowered).1.symm
      _ = _ := folded.atoms
  exact ⟨Program.runtimeLinked_of_atoms atoms runtimeLinked, by
    simpa only [ExportedCall.ValidFor, signatures, folded.signatures] using valid⟩

/-- Replay the same export through Fold, dead-block relocation, and the
production merge. Every boundary uses the actual lowered output of its pass. -/
theorem refines_export {World : Type} {runtime : Runtime World}
    (checked : FoldRemoveMergeRegion input output fi external source target)
    (runtimeLinked : source.RuntimeLinked runtime)
    (atoms : runtime.atomNames = source.atomTable) (call : ExportedCall) (process : Process World)
    {entry : Point} (valid : call.ValidFor source) (opened : call.entry source = some entry)
    (inside : ∀ point, call.entry checked.foldRemove.foldedCode = some point →
      checked.foldRemove.closed.inside point) :
    ∃ finalEntry, call.entry target = some finalEntry ∧
      ForwardRewrite.Refines runtime source target (State.initial entry process call.args)
        (State.initial finalEntry process call.args) := by
  obtain ⟨middle, middleEntry, firstRefines⟩ := checked.foldRemove.refines_export
    runtimeLinked atoms call process valid opened inside
  obtain ⟨midLinked, midValid⟩ := checked.invocation_preserved runtimeLinked atoms call valid
  have merged := checked.merge_stage.sound runtime trivial
  obtain ⟨finalEntry, finalFound⟩ : ∃ point, call.entry target = some point := by
    have available := merged.exports call
    rw [middleEntry] at available
    cases found : call.entry target with
    | none => simp [found] at available
    | some point => exact ⟨point, rfl⟩
  have suffix := forward_refines_of_observable
    (merged.finite midLinked call process midValid finalFound middleEntry)
  exact ⟨finalEntry, finalFound, firstRefines.trans suffix⟩

/-- Consume the compiler's successful optimizer result at the same endpoints
as the three checked passes. -/
theorem verified_optimizer_export {World : Type} {runtime : Runtime World}
    (checked : FoldRemoveMergeRegion input output fi external source target)
    {plan : witness.ProgramWitness} (run : Sim.EndToEnd.OptimizerResult input plan output)
    (runtimeLinked : source.RuntimeLinked runtime)
    (atoms : runtime.atomNames = source.atomTable) (call : ExportedCall) (process : Process World)
    {entry : Point} (valid : call.ValidFor source) (opened : call.entry source = some entry)
    (inside : ∀ point, call.entry checked.foldRemove.foldedCode = some point →
      checked.foldRemove.closed.inside point) :
    ∃ finalEntry, call.entry target = some finalEntry ∧
      Sim.EndToEnd.VerifiedOptimizerRun runtime input plan output source target
        (State.initial entry process call.args) (State.initial finalEntry process call.args) := by
  obtain ⟨finalEntry, finalExport, refinement⟩ :=
    checked.refines_export runtimeLinked atoms call process valid opened inside
  exact ⟨finalEntry, finalExport, ⟨run,
    ⟨external, external, source, State.initial entry process call.args,
      checked.foldRemove.sourceLowered, checked.targetLowered, Pipeline.refines_refl _ _ _, refinement⟩⟩⟩

end FoldRemoveMergeRegion
end BeamcProofs.Opt.Extracted
