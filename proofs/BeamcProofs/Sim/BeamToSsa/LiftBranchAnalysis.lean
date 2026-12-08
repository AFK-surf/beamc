import BeamcProofs.Sim.BeamToSsa.LiftBranchSplit
import BeamcProofs.Sim.BeamToSsa.LiftBranchEffects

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

theorem analysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (liftInput plan mc) info (analyzed (liftInput plan mc)) := by
  let l := liftInput plan mc
  obtain ⟨allocation, splitRun, layoutRun⟩ := allocateAndSplit plan mc
  obtain ⟨effectRun, pruned, handlerRun, liveness⟩ := analyzeEffects plan mc
  exact ⟨vec (List.replicate 5 ssa.program.NONE), split l, layout l, effects l, effects l,
    handlers l, allocation, splitRun, layoutRun, effectRun, pruned, handlerRun, liveness⟩

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
