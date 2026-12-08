import BeamcProofs.Sim.BeamToSsa.LiftBranchFunctionEmission32
import BeamcProofs.Sim.BeamToSsa.LiftBranchFunctionEmission64

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace Branch

theorem emitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.lift_all (analyzed l) l = ok (.Ok (), emitted l) := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact emitAll32 bits plan mc
  · exact emitAll64 bits plan mc

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
