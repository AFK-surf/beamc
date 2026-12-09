import BeamcProofs.Sim.EndToEnd.LiftOptimizer

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Pipeline (Between DriverStageRefinements)

/-- Use the linked lift as the optimizer's semantic projection. A failed
link or an unsupported row uses the stage interface's default program. -/
noncomputable def linkedOptimizerProgram (external : ssa.SsaProgram → Exports)
    (fallback : FullSsa.Program) (p : ssa.SsaProgram) : FullSsa.Program :=
  open Classical in
  match LiftSsaExt.program p (external p) with
  | some lifted => if LiftVertical.Representable lifted then LiftVertical.project lifted else fallback
  | none => fallback

theorem linkedOptimizerProgram_eq {external : ssa.SsaProgram → Exports}
    {fallback : FullSsa.Program} {p : ssa.SsaProgram} {lifted : LiftSsaExt.Program}
    (linked : LiftSsaExt.program p (external p) = some lifted)
    (coverage : LiftVertical.Representable lifted) :
    linkedOptimizerProgram external fallback p = LiftVertical.project lifted := by
  simp [linkedOptimizerProgram, linked, coverage]

/-- Instantiate the extracted optimizer driver with the same lifting
projection at every stage, including intermediate programs. -/
theorem OptimizerResult.refines_linked_lift {World : Type} {runtime : Runtime World}
    {external : ssa.SsaProgram → Exports} {fallback : FullSsa.Program}
    {entry : FullSsa.Program → State World} {p plan q}
    (ran : OptimizerResult p plan q)
    (stages : DriverStageRefinements runtime (linkedOptimizerProgram external fallback)
      (fun code => entry (linkedOptimizerProgram external fallback code)))
    {before after : LiftSsaExt.Program}
    (linkedBefore : LiftSsaExt.program p (external p) = some before)
    (linkedAfter : LiftSsaExt.program q (external q) = some after)
    (beforeCoverage : LiftVertical.Representable before)
    (afterCoverage : LiftVertical.Representable after) :
    ForwardRewrite.Refines runtime (LiftVertical.project before) (LiftVertical.project after)
      (entry (LiftVertical.project before)) (entry (LiftVertical.project after)) := by
  have sound : Between runtime (linkedOptimizerProgram external fallback)
      (fun code => entry (linkedOptimizerProgram external fallback code)) p q := by
    cases ran with
    | plain ran => exact Pipeline.optimize_program_refines runtime _ _ stages ran
    | withStats ran => exact Pipeline.optimize_program_with_stats_refines runtime _ _ stages ran
  simpa only [Between, linkedOptimizerProgram_eq linkedBefore beforeCoverage,
    linkedOptimizerProgram_eq linkedAfter afterCoverage] using sound

/-- Selected native execution refines the linked lift when the extracted
optimizer's stages are certified on the lifting projection. The input may
come from either arm of the production linker. -/
theorem selected_production_optimizer_refines_linked_lift
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    {external : ssa.SsaProgram → Exports} {fallback : FullSsa.Program}
    {entry : FullSsa.Program → State World} {p plan q}
    (ran : OptimizerResult p plan q)
    (stages : DriverStageRefinements runtime (linkedOptimizerProgram external fallback)
      (fun code => entry (linkedOptimizerProgram external fallback code)))
    {before after : LiftSsaExt.Program}
    (linkedBefore : LiftSsaExt.program p (external p) = some before)
    (linkedAfter : LiftSsaExt.program q (external q) = some after)
    (beforeCoverage : LiftVertical.Representable before)
    (afterCoverage : LiftVertical.Representable after)
    (selected : TraceSelection isa abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project after) layout))
    {native} (initial : selected.represents (entry (LiftVertical.project after)) native) :
    SelectedLiftRefinement selected native p (external p) before (entry (LiftVertical.project before)) :=
  selected_lift_refines linkedBefore beforeCoverage
    (ran.refines_linked_lift stages linkedBefore linkedAfter beforeCoverage afterCoverage) selected initial

end BeamcProofs.Sim.EndToEnd
