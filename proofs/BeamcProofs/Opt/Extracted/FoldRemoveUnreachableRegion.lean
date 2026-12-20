import BeamcProofs.Opt.Extracted.OptFoldStaticStage
import BeamcProofs.Opt.Extracted.OptimizerTerminal
import BeamcProofs.Opt.Extracted.RemoveUnreachableRegionStage
import BeamcProofs.Sim.EndToEnd.OptimizerRun
import BeamcProofs.Opt.FullPassSound.Fold.CalleesNotApplyNames

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open RemoveUnreachableConcrete (RuEnv RuProgramWf)

/-- Two adjacent extracted passes on the same function slot. Fold's actual
output supplies the function and the linked program used by dead-block removal. -/
structure FoldRemoveUnreachableRegion (input output : ssa.SsaProgram) (fi : Usize)
    (external : Exports) (source target : Program) where
  folded : ssa.SsaProgram
  initialFacts : opt.facts.Facts
  finalFacts : opt.facts.Facts
  fold : opt.fold.fold_function input fi initialFacts true = ok (folded, finalFacts)
  foldChecks : OptFold.LiteralChecks input folded fi initialFacts
  /-- No export of the input is named `erlang:apply/2,3` in the linked atom table (the lifter's
  `visible_exports` drops it: `Top.LiftedNoApply.foldRemoveUnreachableRegion` builds a region on the
  lifter's output with it from the lift). -/
  exportsNotApply : FullPassSound.Fold.ExportsNotApplyNamed source.atomTable input
  selected : ssa.SsaFunction
  compacted : ssa.SsaFunction
  selectedAt : folded.functions.val[fi.val]? = some selected
  removal : opt.rewrite.remove_unreachable selected = ok compacted
  installed : output = {folded with functions := folded.functions.set fi compacted}
  foldedCode : Program
  sourceLowered : CoreToFullSsa.program (funIndex := none) input external = some source
  foldedLowered : CoreToFullSsa.program (funIndex := none) folded external = some foldedCode
  targetLowered : CoreToFullSsa.program (funIndex := none) output external = some target
  externalOutside : ∀ m n a pc, external m n a ≠ .function pc
  wellFormed : RuProgramWf folded fi external
  closed : ClosedCodeRegion foldedCode foldedCode
  sites : ∀ (layout : RemoveUnreachable.Layout selected compacted)
    (env : RuEnv layout wellFormed selectedAt installed foldedLowered targetLowered),
    RemoveUnreachable.RegionInput env closed

namespace FoldRemoveUnreachableRegion

variable {input output : ssa.SsaProgram} {fi : Usize} {external : Exports}
  {source target : Program}

theorem fold_stage (checked : FoldRemoveUnreachableRegion input output fi external source target) :
    ProductionOptStage (fun runtime => runtime.atomNames = source.atomTable) source checked.foldedCode :=
  .ofFoldLiteralInputsWithBitmap checked.fold checked.foldChecks.selected
    checked.sourceLowered checked.foldedLowered checked.externalOutside
    checked.foldChecks.declarations checked.foldChecks.checked checked.foldChecks.structural
    checked.foldChecks.bounds checked.foldChecks.shapes checked.foldChecks.static
    checked.foldChecks.ranges checked.foldChecks.literal
    (FullPassSound.Fold.ContractCalleesNotApply.of_atomNames checked.exportsNotApply)
    (.inr checked.foldChecks.active)

theorem relocated_region (checked : FoldRemoveUnreachableRegion input output fi external source target) :
    ∃ region : RelocatedCodeRegion checked.foldedCode target,
      region.closed.inside = checked.closed.inside ∧ region.reference = checked.foldedCode :=
  RemoveUnreachable.relocated_of_run checked.wellFormed checked.selectedAt checked.installed checked.removal
    checked.foldedLowered checked.targetLowered checked.closed checked.sites

/-- Select the same export at the actual fold/removal boundary. Fold
replays at that exported entry with its checked facts, then the closed
region supplies the exact relocation of the adopted run. -/
theorem refines_export {World : Type} {runtime : Runtime World}
    (checked : FoldRemoveUnreachableRegion input output fi external source target)
    (runtimeLinked : source.RuntimeLinked runtime)
    (atoms : runtime.atomNames = source.atomTable) (call : ExportedCall) (process : Process World)
    {entry : Point} (valid : call.ValidFor source) (opened : call.entry source = some entry)
    (inside : ∀ point, call.entry checked.foldedCode = some point → checked.closed.inside point) :
    ∃ finalEntry, call.entry target = some finalEntry ∧
      ForwardRewrite.Refines runtime source target (State.initial entry process call.args)
        (State.initial finalEntry process call.args) := by
  have folded := checked.fold_stage.sound runtime atoms
  obtain ⟨middle, middleEntry⟩ : ∃ point, call.entry checked.foldedCode = some point := by
    have available := folded.exports call
    rw [opened] at available
    cases found : call.entry checked.foldedCode with
    | none => simp [found] at available
    | some point => exact ⟨point, rfl⟩
  obtain ⟨region, sameRegion, reference⟩ := checked.relocated_region
  have selected := region.layout.exportedCall_entry call region.exports
  rw [reference, middleEntry] at selected
  have start : region.Starts (State.initial middle process call.args) := by
    change ClosedCodeRegion.StateInside region.closed.inside _
    rw [sameRegion]
    exact checked.closed.starts_initial (inside middle middleEntry) process call.args
  have foldRefines := forward_refines_of_observable
    (folded.finite runtimeLinked call process valid middleEntry opened)
  have removalRefines := region.refines (runtime := runtime) (atoms.trans folded.atoms.symm) start
  rw [region.layout.initial] at removalRefines
  exact ⟨region.layout.point middle, selected, foldRefines.trans removalRefines⟩

/-- Both extracted passes certify the same linked endpoints as the successful
top-level optimizer result. The compiler consumes this as a verified run. -/
theorem verified_optimizer_export {World : Type} {runtime : Runtime World}
    (checked : FoldRemoveUnreachableRegion input output fi external source target)
    {plan : witness.ProgramWitness} (run : Sim.EndToEnd.OptimizerResult input plan output)
    (runtimeLinked : source.RuntimeLinked runtime)
    (atoms : runtime.atomNames = source.atomTable) (call : ExportedCall) (process : Process World)
    {entry : Point} (valid : call.ValidFor source) (opened : call.entry source = some entry)
    (inside : ∀ point, call.entry checked.foldedCode = some point → checked.closed.inside point) :
    ∃ finalEntry, call.entry target = some finalEntry ∧
      Sim.EndToEnd.VerifiedOptimizerRun runtime input plan output source target
        (State.initial entry process call.args) (State.initial finalEntry process call.args) := by
  obtain ⟨finalEntry, finalExport, refinement⟩ :=
    checked.refines_export runtimeLinked atoms call process valid opened inside
  exact ⟨finalEntry, finalExport, ⟨run,
    ⟨external, external, source, State.initial entry process call.args,
      checked.sourceLowered, checked.targetLowered, Pipeline.refines_refl _ _ _, refinement⟩⟩⟩

end FoldRemoveUnreachableRegion
end BeamcProofs.Opt.Extracted
