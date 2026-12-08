import BeamcProofs.Sim.BeamToSsa.LiftIndirectCallEffects

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

def handled (isCaller : Bool) : FnLift :=
  let callerRows := vec [some (vec []), some (vec []), some (vec []), some (vec [])]
  let calleeRows := vec [some (vec []), some (vec [])]
  { effects isCaller with entry_state := if isCaller then callerRows else calleeRows }

def ready (isCaller : Bool) : FnLift :=
  { handled isCaller with live := if isCaller then vec [0#u64, 3#u64, 2#u64, 1#u64] else vec [0#u64, 1#u64] }

theorem prepared (isCaller : Bool) : LiftFunction.Prepared input (info isCaller) (ready isCaller) := by
  have checked := analyzed isCaller
  refine ⟨labels, split isCaller, layout isCaller, effects isCaller,
    effects isCaller, handled isCaller, checked.1, checked.2.1, checked.2.2, effects_ok isCaller, ?_, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.IndirectCall
