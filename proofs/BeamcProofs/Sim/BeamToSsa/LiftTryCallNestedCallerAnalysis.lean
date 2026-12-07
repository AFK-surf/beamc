import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFixture
import BeamcProofs.Sim.BeamToSsa.LiftTryCallAnalyze

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result BeamcCore.Lift beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def input : LiftInput := ⟨atomVector.deref, extraAtoms, beamModule, moduleContext, plan.literals.deref⟩

private def labels : alloc.vec.Vec U32 := vec (List.replicate 8 ssa.program.NONE)

def analyzed : FnLift :=
  { TryCall.analyzed with label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32,
      ssa.program.NONE, ssa.program.NONE, ssa.program.NONE, ssa.program.NONE] }

private def handled : FnLift := { analyzed with live := vec [] }
private def effects : FnLift := { handled with entry_state := vec [] }
private def layout : FnLift := { effects with effs := vec [] }
private def split : FnLift := { layout with lay := ⟨0#u32, 0#u32, 0#u32⟩ }

theorem caller_analysis : LiftFunction.Prepared input callerInfo analyzed := by
  refine ⟨labels, split, layout, effects, effects, handled, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
