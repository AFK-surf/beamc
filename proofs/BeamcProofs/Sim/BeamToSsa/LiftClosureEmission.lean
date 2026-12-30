import BeamcProofs.Sim.BeamToSsa.LiftClosureAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 600

private def blankInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [], .Unreachable⟩

def scheduled (isCaller : Bool) : FnLift :=
  { ready isCaller with
    blocks := vec [echoRawEntry, blankInfo, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 0#u32, none, none] }

def afterInfo (isCaller : Bool) : FnLift :=
  { scheduled isCaller with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def emitted (isCaller : Bool) : FnLift :=
  { afterInfo isCaller with
    blocks := vec [echoRawEntry, echoRawDead,
      if isCaller then { callerBody with id := 2#u32 } else echoRawReturn]
    val_types := (function isCaller).val_types
    regs := vec [some (if isCaller then 6#u32 else 1#u32), none, none] }

theorem emit_info (isCaller : Bool) :
    FnLift.lift_block (scheduled isCaller) input 0#usize = ok (.Ok (), afterInfo isCaller) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_body (isCaller : Bool) :
    FnLift.lift_block (afterInfo isCaller) input 1#usize = ok (.Ok (), emitted isCaller) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ClosureCall
