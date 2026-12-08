import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftFunction

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
def startCatch : beam.BeamInstr := ⟨62#u16, vec [.YReg 0#u32, .Label 3#u32]⟩
def endCatch : beam.BeamInstr := ⟨63#u16, vec [.YReg 0#u32]⟩
def beamModule : beam.BeamModule :=
  { TryCall.beamModule with
    code := vec [label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
      label 2#u64, ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 1#u64]⟩, startCatch, TryCall.add,
      label 3#u64, endCatch, ⟨18#u16, vec [.Unsigned 1#u64]⟩, ⟨19#u16, vec []⟩, ⟨3#u16, vec []⟩]
    label_count := 4#u32
    function_count := 1#u32 }

def info : ssa.program.FuncInfo := ⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 1#u32⟩
def input : LiftInput := { TryCall.input with
  m := beamModule
  mc := { TryCall.moduleContext with label_func := vec [ssa.program.NONE, ssa.program.NONE, 0#u32, ssa.program.NONE] } }

def labels : alloc.vec.Vec U32 := vec (List.replicate 4 ssa.program.NONE)
def initial : FnLift := LiftFunction.initialState input info labels

def split : FnLift :=
  { initial with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 6#usize]
    bend := vec [2#usize, 6#usize, 10#usize]
    label_block := vec [ssa.program.NONE, 0#u32, 1#u32, 2#u32] }

def layout : FnLift := { split with lay := ⟨3#u32, 1#u32, 0#u32⟩ }

theorem split_ok : FnLift.split_blocks initial input = ok (.Ok (), split) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem layout_ok : FnLift.compute_layout split input = ok layout := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

def handlerRow : U32 × U32 × Bool := (0#u32, 3#u32, true)

def effects : FnLift :=
  { layout with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
    { echoEffect with kill_y := true }, { echoEffect with defs := vec [3#u32], push := some handlerRow },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], raises := true }, echoEffect,
    { echoEffect with kills := vec [3#u32], pop := some 0#u32 }, { echoEffect with kill_y := true },
    { echoEffect with uses := vec [0#u32], terminator := true }] }

def handlers : FnLift :=
  { effects with entry_state := vec [some (vec []), some (vec []), some (vec [handlerRow])] }

def analyzed : FnLift := { handlers with live := vec [0#u64, 1#u64, 1#u64] }

theorem effects_ok : FnLift.compute_effects layout input = ok (.Ok (), effects) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample
