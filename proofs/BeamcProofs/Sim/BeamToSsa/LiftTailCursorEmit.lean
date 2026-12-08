import BeamcProofs.Sim.BeamToSsa.LiftTailCursorEmitTransfer
import BeamcProofs.Sim.BeamToSsa.LiftTailCursorEmitLoop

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

namespace TailCursor

theorem fullEmission (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (analyzed f plan mc) (input f plan mc) = ok (.Ok (), emitted f plan mc) := by
  cases f
  · exact emitTransfer plan mc
  · exact emitLoop plan mc

end TailCursor

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
