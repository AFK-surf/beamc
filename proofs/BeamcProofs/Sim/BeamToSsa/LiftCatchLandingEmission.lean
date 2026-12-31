import BeamcProofs.Sim.BeamToSsa.LiftCatchLandingLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

def entryRow : ssa.SsaBlock := echoRawEntry

def infoRow (done : Bool) : ssa.SsaBlock :=
  if done then ⟨1#u32, vec [], vec [.ConstAtom 3#u32 8#u32], .Raise 2#u64 3#u32⟩ else ⟨1#u32, vec [], vec [], .Unreachable⟩

def protectedRow (done : Bool) : ssa.SsaBlock :=
  if done then ⟨2#u32, vec [1#u32], vec [.ConstSmall 4#u32 1#i64, .CallBif 6#u32 25#u32 35#u32 (vec [1#u32, 4#u32]) (some 4#u32)],
    .Jump 3#u32 (vec [6#u32])⟩ else ⟨2#u32, vec [1#u32], vec [], .Unreachable⟩

def landingRow (done : Bool) : ssa.SsaBlock :=
  ⟨3#u32, vec [2#u32], vec [], if done then .Return (vec [2#u32]) else .Unreachable⟩

def trampoline : ssa.SsaBlock := ⟨4#u32, vec [], vec [.Prim (vec [5#u32]) .CatchValue (vec []) none],
    .Jump 3#u32 (vec [5#u32])⟩

def emptyRegs : alloc.vec.Vec (Option U32) := vec [none, none, none, none]

def scheduled : FnLift :=
  { analyzed with
    blocks := vec [entryRow, infoRow false, protectedRow false, landingRow false]
    val_types := vec [.Term, .Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32]
    param_regs := vec [vec [], vec [0#u32], vec [0#u32]]
    regs := vec [some 0#u32, none, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [entryRow, infoRow true, protectedRow false, landingRow false]
    val_types := vec [.Term, .Term, .Term, .Term]
    regs := emptyRegs }

def afterBody : FnLift :=
  { afterInfo with
    blocks := vec [entryRow, infoRow true, protectedRow true, landingRow false, trampoline]
    val_types := vec [.Term, .Term, .Term, .Term, .Term, .Term, .Term]
    regs := vec [some 6#u32, none, none, none]
    hstack := vec [handlerRow] }

def emitted : FnLift :=
  { afterBody with
    blocks := vec [entryRow, infoRow true, protectedRow true, landingRow true, trampoline]
    regs := vec [some 2#u32, none, none, none]
    hstack := vec [] }

theorem info_emit : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem protected_emit : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterBody) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem landing_emit : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

def cursor : FnLift :=
  { afterBody with cur := some 3#u32, regs := vec [some 2#u32, none, none, none], hstack := vec [handlerRow] }

def afterCatch : FnLift := { cursor with hstack := vec [] }

theorem catch_dispatch : FnLift.lift_instr cursor input 7#usize 2#usize = ok (.Ok 0#usize, afterCatch) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem deallocate_dispatch : FnLift.lift_instr afterCatch input 8#usize 2#usize = ok (.Ok 0#usize, afterCatch) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem return_dispatch : FnLift.lift_instr afterCatch input 9#usize 2#usize = ok (.Ok 0#usize, emitted) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample
