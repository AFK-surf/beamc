import BeamcProofs.Sim.BeamToSsa.LiftCatchArityEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def raiseBlock : ssa.SsaBlock := { raiseDefault 7#u32 with id := 5#u32 }
private def landingBlock : ssa.SsaBlock := { landing with id := 7#u32, term := .Jump 6#u32 (vec [9#u32]) }

def afterRaise : FnLift :=
  { afterSecond with
    blocks := vec [echoRawEntry, infoBlock, dispatchBlock, hitBlock 3#u32 5#u32 22#i64, hitBlock 4#u32 6#u32 33#i64,
      raiseBlock, blank 6#u32 (vec [3#u32]), landingBlock]
    val_types := function.val_types
    regs := vec [some 2#u32, none, none, none] }

def emitted : FnLift :=
  { afterRaise with
    blocks := vec [echoRawEntry, infoBlock, dispatchBlock, hitBlock 3#u32 5#u32 22#i64, hitBlock 4#u32 6#u32 33#i64,
      raiseBlock, { handlerReturn with id := 6#u32 }, landingBlock]
    regs := vec [some 3#u32, none, none, none]
    hstack := vec [] }

private theorem emit_badmatch32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterSecond input 4#usize = ok (.Ok (), afterRaise) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_badmatch64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterSecond input 4#usize = ok (.Ok (), afterRaise) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_badmatch : FnLift.lift_block afterSecond input 4#usize = ok (.Ok (), afterRaise) :=
  System.Platform.numBits_eq.elim emit_badmatch32 emit_badmatch64

theorem emit_end : FnLift.lift_block afterRaise input 5#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
