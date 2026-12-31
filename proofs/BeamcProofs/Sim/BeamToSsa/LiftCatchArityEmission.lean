import BeamcProofs.Sim.BeamToSsa.LiftCatchArityLiveness

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩

def infoBlock : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 4#u32 8#u32], .Raise 2#u64 4#u32⟩

def dispatchBlock : ssa.SsaBlock :=
  { dispatch with
    id := 2#u32
    term := .Switch 1#u32 .TupleArity
      (vec [⟨.Small 2#i64, 3#u32, vec []⟩, ⟨.Small 3#i64, 4#u32, vec []⟩]) 5#u32 (vec [1#u32]) }

def hitBlock (id dest : U32) (value : I64) : ssa.SsaBlock :=
  { hit id dest value with term := .Jump 6#u32 (vec [dest]) }

def scheduled : FnLift :=
  { ready with
    blocks := vec [echoRawEntry, blank 1#u32, echoRawBefore, blank 3#u32, blank 4#u32,
      blank 5#u32 (vec [2#u32]), blank 6#u32 (vec [3#u32])]
    val_types := vec (List.replicate 4 .Term)
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32]
    param_regs := vec [vec [], vec [0#u32], vec [], vec [], vec [0#u32], vec [0#u32]]
    regs := vec [some 0#u32, none, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [echoRawEntry, infoBlock, echoRawBefore, blank 3#u32, blank 4#u32,
      blank 5#u32 (vec [2#u32]), blank 6#u32 (vec [3#u32])]
    val_types := vec (List.replicate 5 .Term)
    regs := vec [none, none, none, none] }

def afterDispatch : FnLift :=
  { afterInfo with
    blocks := vec [echoRawEntry, infoBlock, dispatchBlock, blank 3#u32, blank 4#u32,
      blank 5#u32 (vec [2#u32]), blank 6#u32 (vec [3#u32])]
    regs := vec [some 1#u32, none, none, none]
    hstack := vec [handlerRow] }

def afterFirst : FnLift :=
  { afterDispatch with
    blocks := vec [echoRawEntry, infoBlock, dispatchBlock, hitBlock 3#u32 5#u32 22#i64, blank 4#u32,
      blank 5#u32 (vec [2#u32]), blank 6#u32 (vec [3#u32])]
    val_types := vec (List.replicate 6 .Term)
    regs := vec [some 5#u32, none, none, none] }

def afterSecond : FnLift :=
  { afterFirst with
    blocks := vec [echoRawEntry, infoBlock, dispatchBlock, hitBlock 3#u32 5#u32 22#i64, hitBlock 4#u32 6#u32 33#i64,
      blank 5#u32 (vec [2#u32]), blank 6#u32 (vec [3#u32])]
    val_types := vec (List.replicate 7 .Term)
    regs := vec [some 6#u32, none, none, none] }

theorem emit_info : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_dispatch : FnLift.lift_block afterInfo input 1#usize = ok (.Ok (), afterDispatch) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_first : FnLift.lift_block afterDispatch input 2#usize = ok (.Ok (), afterFirst) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem emit_second : FnLift.lift_block afterFirst input 3#usize = ok (.Ok (), afterSecond) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
