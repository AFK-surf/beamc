import BeamcProofs.Sim.BeamToSsa.LiftBranchPrepare

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

namespace Branch

theorem verify :
    ssa.verify.verify_function function = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv)

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
