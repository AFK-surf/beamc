import BeamcProofs.Sim.EndToEnd.LiftOptimizerCore
import BeamcProofs.Sim.EndToEnd.Optimizer

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Spec FullMachine
open Spec.Mach (LTS)
open BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Pipeline (DriverProjection ProductionDriverInputs refines_refl)

/-- Instantiate the bridge with either successful production optimizer entry
point. Successful linking at the optimizer's actual input supplies the
frontend projection and discharges representability. -/
theorem selected_production_optimizer_refines_lift
    {World : Type} {isa : LTS} {abi : EventABI isa.St World}
    {runtime : Runtime World} {reds : RedsBackend isa.St} {costs layout}
    {ctx : DriverProjection World} (inputs : ProductionDriverInputs ctx runtime)
    {p plan q} (ran : OptimizerResult p plan q) {input target : FullSsa.Program}
    {lifted : LiftSsaExt.Program}
    (linked : LiftSsaExt.program p (ctx.external p) = some lifted)
    (before : CoreToFullSsa.program p (ctx.external p) = some input)
    (after : CoreToFullSsa.program q (ctx.external q) = some target)
    (selected : TraceSelection isa abi runtime reds costs
      (SsaToMach.FullTrace.step runtime target layout))
    {native} (initial : selected.represents (ctx.entry target) native) :
    SelectedLiftRefinement selected native p (ctx.external p) lifted (ctx.entry input) := by
  obtain ⟨coverage, aligned⟩ := LiftVertical.linked_project_eq linked before
  have checked : VerifiedOptimizerRun runtime p plan q input target (ctx.entry input) (ctx.entry target) :=
    .of_driver inputs ran before after (refines_refl runtime input (ctx.entry input))
  exact selected_lift_refines linked coverage (aligned.symm ▸ checked.refines) selected initial

end BeamcProofs.Sim.EndToEnd
