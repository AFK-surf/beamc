import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem allocatedLabels :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem computedLayout : FnLift.compute_layout split input = ok layout := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem analyzed :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize input.m.label_count) ssa.program.NONE = ok labels ∧
    FnLift.split_blocks (LiftFunction.initialState input info labels) input = ok (.Ok (), split) ∧
    FnLift.compute_layout split input = ok layout :=
  ⟨allocatedLabels, splitBlocks, computedLayout⟩

private def handled : FnLift :=
  { effects with entry_state := vec [some (vec []), some (vec []), some (vec []), some (vec []), some (vec [])] }

def ready : FnLift := { handled with live := vec [0#u64, 3#u64, 31#u64, 21#u64, 16#u64] }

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

def rawEntry : ssa.SsaBlock := entry 2#u32

def rawInfo : ssa.SsaBlock := ⟨1#u32, vec [], vec [.ConstAtom 13#u32 8#u32], .Raise 2#u64 13#u32⟩

def blank (id : U32) (params : alloc.vec.Vec U32) : ssa.SsaBlock := ⟨id, params, vec [], .Unreachable⟩

def scheduled : FnLift :=
  { ready with
    blocks := vec [rawEntry, blank 1#u32 (vec []), blank 2#u32 (vec [2#u32, 3#u32]),
      blank 3#u32 (vec [4#u32, 5#u32, 6#u32, 7#u32, 8#u32]), blank 4#u32 (vec [9#u32, 10#u32, 11#u32]),
      blank 5#u32 (vec [12#u32])]
    val_types := vec (List.replicate 13 .Term)
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32, 5#u32]
    param_regs := vec [vec [], vec [0#u32, 1#u32], vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32],
      vec [0#u32, 2#u32, 4#u32], vec [4#u32]]
    regs := vec [some 0#u32, some 1#u32, none, none, none] }

def afterInfo : FnLift :=
  { scheduled with
    blocks := vec [rawEntry, rawInfo, blank 2#u32 (vec [2#u32, 3#u32]),
      blank 3#u32 (vec [4#u32, 5#u32, 6#u32, 7#u32, 8#u32]), blank 4#u32 (vec [9#u32, 10#u32, 11#u32]),
      blank 5#u32 (vec [12#u32])]
    val_types := vec (List.replicate 14 .Term)
    regs := vec [none, none, none, none, none] }

private theorem emit_info_32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_info_64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_info :
    FnLift.lift_block scheduled input 0#usize = ok (.Ok (), afterInfo) :=
  System.Platform.numBits_eq.elim emit_info_32 emit_info_64

def afterLess : FnLift :=
  { afterInfo with
    blocks := vec [rawEntry, rawInfo, less 2#u32 6#u32 3#u32,
      blank 3#u32 (vec [4#u32, 5#u32, 6#u32, 7#u32, 8#u32]), blank 4#u32 (vec [9#u32, 10#u32, 11#u32]),
      blank 5#u32 (vec [12#u32]), resultBlock 6#u32 14#u32]
    val_types := vec (List.replicate 18 .Term ++ [.Bool])
    regs := vec [some 14#u32, some 3#u32, some 14#u32, some 15#u32, some 16#u32] }

def afterNonnegative : FnLift :=
  { afterLess with
    blocks := vec [rawEntry, rawInfo, less 2#u32 6#u32 3#u32, nonnegative 3#u32 7#u32 4#u32,
      blank 4#u32 (vec [9#u32, 10#u32, 11#u32]), blank 5#u32 (vec [12#u32]),
      resultBlock 6#u32 14#u32, resultBlock 7#u32 7#u32]
    val_types := vec (List.replicate 18 .Term ++ [.Bool, .Term, .Bool])
    regs := vec [some 7#u32, some 5#u32, some 6#u32, some 7#u32, some 8#u32] }

def afterEqual : FnLift :=
  { afterNonnegative with
    blocks := vec [rawEntry, rawInfo, less 2#u32 6#u32 3#u32, nonnegative 3#u32 7#u32 4#u32,
      equal 4#u32 8#u32 5#u32, blank 5#u32 (vec [12#u32]),
      resultBlock 6#u32 14#u32, resultBlock 7#u32 7#u32, resultBlock 8#u32 10#u32]
    val_types := function.val_types
    regs := vec [some 10#u32, none, some 10#u32, none, some 11#u32] }

def emitted : FnLift :=
  { afterEqual with
    blocks := vec [rawEntry, rawInfo, less 2#u32 6#u32 3#u32, nonnegative 3#u32 7#u32 4#u32,
      equal 4#u32 8#u32 5#u32, resultBlock 5#u32 12#u32 (vec [12#u32]),
      resultBlock 6#u32 14#u32, resultBlock 7#u32 7#u32, resultBlock 8#u32 10#u32]
    regs := vec [some 12#u32, none, none, none, some 12#u32] }

private theorem emit_result_32 (bits : System.Platform.numBits = 32) :
    FnLift.lift_block afterEqual input 4#usize = ok (.Ok (), emitted) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit_result_64 (bits : System.Platform.numBits = 64) :
    FnLift.lift_block afterEqual input 4#usize = ok (.Ok (), emitted) := by
  conv_lhs => cbv
  finish_lift_reduction

theorem emit_result :
    FnLift.lift_block afterEqual input 4#usize = ok (.Ok (), emitted) :=
  System.Platform.numBits_eq.elim emit_result_32 emit_result_64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
