import BeamcProofs.Sim.BeamToSsa.LiftTryCallEval
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)

theorem caller_analysis : LiftFunction.Prepared input callerInfo analyzed :=
  ⟨callerLabels, callerSplit, callerLayout, callerEffects, callerEffects, callerHandlers, caller_labels,
    caller_split, caller_layout, caller_effects, caller_pruned, caller_handlers, caller_liveness⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
