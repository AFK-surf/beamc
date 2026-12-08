import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def handled : FnLift :=
  { effects with entry_state := vec [some (vec []), some (vec []), some (vec []), some (vec []), some (vec [])] }

def ready : FnLift := { handled with live := vec [0#u64, 1#u64, 0#u64, 0#u64, 0#u64] }

private theorem pruned : FnLift.prune_guard_failures effects input = ok (.Ok (), effects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem handlers : FnLift.handler_analysis effects input = ok (.Ok (), handled) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem liveRegisters : FnLift.liveness handled = ok ready := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem prepared : LiftFunction.Prepared input info ready :=
  ⟨labels, split, layout, effects, effects, handled, analyzed.1, analyzed.2.1, analyzed.2.2,
    effects_ok, pruned, handlers, liveRegisters⟩

def rawEntry : ssa.SsaBlock := { entry with term := .Jump 2#u32 (vec [0#u32]) }
def blank (id : U32) (params : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, params, vec [], .Unreachable⟩
def rawInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 2#u32 8#u32], .Raise 2#u64 2#u32⟩
private def blankBody : ssa.SsaBlock := blank 2#u32 (vec [1#u32])

def scheduled : FnLift :=
  { ready with
    blocks := vec [rawEntry, blank 1#u32, blankBody, blank 3#u32, blank 4#u32, blank 5#u32]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32, 5#u32]
    param_regs := vec [vec [], vec [0#u32], vec [], vec [], vec []]
    regs := vec [some 0#u32, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [rawEntry, rawInfo, blankBody, blank 3#u32, blank 4#u32, blank 5#u32]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

private theorem emit_info_32 (bits : System.Platform.numBits = 32) : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_info_64 (bits : System.Platform.numBits = 64) : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_info : FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) :=
  System.Platform.numBits_eq.elim emit_info_32 emit_info_64

private def rawBody : ssa.SsaBlock := { guard 6#u32 7#u32 4#u32 with id := 2#u32 }
private def rawEdge : ssa.SsaBlock := edge 6#u32 3#u32
private def rawUnpack : ssa.SsaBlock := unpack 7#u32 8#u32 5#u32
private def rawFields : ssa.SsaBlock := fields 8#u32

/-- The expected block arena before and after the main matcher. The
three failure blocks are checked independently of its emission. -/
def afterBody : FnLift :=
  { afterInfo with
    blocks := vec [rawEntry, rawInfo, rawBody, blank 3#u32, blank 4#u32, blank 5#u32, rawEdge, rawUnpack, rawFields]
    val_types := vec [.Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term, .Term, .Bool, .Term]
    regs := vec [some 10#u32, some 6#u32, some 8#u32] }

def afterNonbit : FnLift :=
  { afterBody with
    blocks := vec [rawEntry, rawInfo, rawBody, resultBlock 3#u32 11#u32 (-1)#i64,
      blank 4#u32, blank 5#u32, rawEdge, rawUnpack, rawFields]
    val_types := vec [.Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term, .Term, .Bool, .Term, .Term]
    regs := vec [some 11#u32, none, none] }

def afterShort : FnLift :=
  { afterNonbit with
    blocks := vec [rawEntry, rawInfo, rawBody, resultBlock 3#u32 11#u32 (-1)#i64,
      resultBlock 4#u32 12#u32 (-2)#i64, blank 5#u32, rawEdge, rawUnpack, rawFields]
    val_types := vec [.Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term, .Term, .Bool, .Term, .Term, .Term]
    regs := vec [some 12#u32, none, none] }

def emitted : FnLift :=
  { afterShort with
    blocks := vec [rawEntry, rawInfo, rawBody, resultBlock 3#u32 11#u32 (-1)#i64,
      resultBlock 4#u32 12#u32 (-2)#i64, resultBlock 5#u32 13#u32 (-3)#i64, rawEdge, rawUnpack, rawFields]
    val_types := function.val_types
    regs := vec [some 13#u32, none, none] }

private theorem emit_nonbit_32 (bits : System.Platform.numBits = 32) : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterNonbit) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_nonbit_64 (bits : System.Platform.numBits = 64) : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterNonbit) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_nonbit : FnLift.lift_block afterBody input 2#usize = ok (.Ok (), afterNonbit) :=
  System.Platform.numBits_eq.elim emit_nonbit_32 emit_nonbit_64

private theorem emit_short_32 (bits : System.Platform.numBits = 32) : FnLift.lift_block afterNonbit input 3#usize = ok (.Ok (), afterShort) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_short_64 (bits : System.Platform.numBits = 64) : FnLift.lift_block afterNonbit input 3#usize = ok (.Ok (), afterShort) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_short : FnLift.lift_block afterNonbit input 3#usize = ok (.Ok (), afterShort) :=
  System.Platform.numBits_eq.elim emit_short_32 emit_short_64

private theorem emit_trailing_32 (bits : System.Platform.numBits = 32) : FnLift.lift_block afterShort input 4#usize = ok (.Ok (), emitted) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_trailing_64 (bits : System.Platform.numBits = 64) : FnLift.lift_block afterShort input 4#usize = ok (.Ok (), emitted) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_trailing : FnLift.lift_block afterShort input 4#usize = ok (.Ok (), emitted) :=
  System.Platform.numBits_eq.elim emit_trailing_32 emit_trailing_64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack
