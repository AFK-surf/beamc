import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

def callerInfo : ssa.program.FuncInfo := infos.val[0]

private def labels : alloc.vec.Vec U32 := vec (List.replicate 6 ssa.program.NONE)

private def split : FnLift :=
  let noBlock := ssa.program.NONE
  { LiftFunction.initialState input callerInfo labels with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 11#usize]
    bend := vec [2#usize, 11#usize, 16#usize]
    label_block := vec [noBlock, 0#u32, 1#u32, 2#u32, noBlock, noBlock] }

private def layout : FnLift := { split with lay := ⟨3#u32, 2#u32, 0#u32⟩ }

def tryRow : U32 × U32 × Bool := (1#u32, 3#u32, false)

private def commonEffects : List Eff :=
  [echoEffect, { echoEffect with terminator := true }, echoEffect,
    { echoEffect with kill_y := true },
    { echoEffect with uses := vec [0#u32], defs := vec [3#u32] },
    { echoEffect with defs := vec [4#u32], push := some tryRow },
    { echoEffect with defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { echoEffect with kills := vec [4#u32], pop := some 1#u32 }]

private def restoreEffect : Eff := { echoEffect with uses := vec [3#u32], defs := vec [0#u32] }
private def resetEffect : Eff := { echoEffect with kill_y := true }
private def returnEffect : Eff := { echoEffect with uses := vec [0#u32], terminator := true }

private def caseEffect : Eff :=
  { echoEffect with
    defs := vec [0#u32, 1#u32, 2#u32]
    kills := vec [4#u32]
    kill_x := true
    pop := some 1#u32 }

private def effects : FnLift :=
  { layout with
    effs := vec (commonEffects ++
      [resetEffect, returnEffect, echoEffect, caseEffect, restoreEffect, resetEffect, returnEffect]) (by
        change 16 ≤ Usize.max
        scalar_tac) }

private def handlers : FnLift :=
  { effects with entry_state := vec [some (vec []), some (vec []), some (vec [tryRow])] }

def analyzed : FnLift := { handlers with live := vec [0#u64, 1#u64, 8#u64] }

theorem caller_analysis : LiftFunction.Prepared input callerInfo analyzed := by
  refine ⟨labels, split, layout, effects, effects, handlers, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
