import BeamcProofs.Sim.BeamToSsa.LiftTryCallEmission

/-! The protected call example's handler block, evaluated: its block start
and its four production dispatch steps (`try_case`, the restoring move,
`deallocate` and `return`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift lift_function)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 2000

def handlerCursor : FnLift :=
  { afterBody with cur := some 3#u32, regs := vec [none, none, none, some 2#u32, none], hstack := vec [tryRow] }

theorem handler_started : LiftLiteral.BlockStarts afterBody 2#usize (handlerCursor, 12#usize) := by
  refine ⟨emptyRegs, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

def caseRow : ssa.SsaBlock :=
  { handlerStart with instrs := vec [.Prim (vec [6#u32, 7#u32, 8#u32]) .GetException (vec []) none] }

def afterCase : FnLift :=
  { handlerCursor with
    blocks := vec [echoRawEntry, infoEnd, bodyEnd, caseRow, trampoline]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term, .Term]
    regs := vec [some 6#u32, some 7#u32, some 8#u32, some 2#u32, none]
    hstack := vec [] }

theorem case_dispatch : FnLift.lift_instr handlerCursor input 12#usize 2#usize = ok (.Ok 0#usize, afterCase) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

def restored : FnLift := { afterCase with regs := vec [some 2#u32, some 7#u32, some 8#u32, some 2#u32, none] }

def deallocated : FnLift := { afterCase with regs := vec [some 2#u32, some 7#u32, some 8#u32, none, none] }

def handlerCursors : Nat → FnLift
  | 0 => handlerCursor
  | 1 => afterCase
  | 2 => restored
  | 3 => deallocated
  | _ => callerEmitted

def handlerIndex : Nat → Usize
  | 0 => 12#usize
  | 1 => 13#usize
  | 2 => 14#usize
  | 3 => 15#usize
  | _ => 16#usize

theorem handler_block (i : Nat) (inside : i < 4) :
    LiftCfgSim.blockBody input 2#usize (handlerCursors i, handlerIndex i) =
      ok (.cont (handlerCursors (i + 1), handlerIndex (i + 1))) := by
  rcases i with _ | _ | _ | _ | i
  all_goals try omega
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

theorem handler_done : LiftCfgSim.blockBody input 2#usize (callerEmitted, 16#usize) =
    ok (.done (.Ok (), callerEmitted)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
