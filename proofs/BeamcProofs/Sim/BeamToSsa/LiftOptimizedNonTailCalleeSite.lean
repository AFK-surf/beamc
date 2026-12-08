import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailSites

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse LiftReachableFrames
open LiftOptimizedEcho.Fixture (vec echoRawBefore echoRawEntry echoEntrySuccessors)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (before pathState)
open BeamcCore.Lift.ssa.lift (FnLift)

noncomputable def callee_placement (prep : Prepared) :
    FramePlacement (core prep.plan.ctx.atoms.names) (sourceState 6).frame (ssaState 6).frame where
    fn := callee
    lifted := calleeLift prep
    context := context
    block := 1#usize
    bytecode := 13#usize
    state := calleeCursor (input prep)
    base := 6
    offset := 0
    current := 2#u32
    dense := 1#u32
    original := original false
    prefixRow := echoRawBefore
    row := callee.blocks.val[1]
    entry := callee.blocks.val[0]
    visited := visited
    sameModule := by with_unfolding_all rfl
    sourcePc := by with_unfolding_all rfl
    emission := callee_start prep
    active := rfl
    prefixAt := rfl
    originalAt := rfl
    reachable := reachable_body false
    visitedWidth := rfl
    visitedRows := visited_rows false
    rank := by with_unfolding_all rfl
    sourceMod := rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := rfl
    entryAt := rfl
    instructionPrefix := List.nil_prefix
    widthLower := by decide
    widthUpper := by decide
    offsetEq := rfl
    targetPc := by with_unfolding_all rfl
    registers := by
      constructor
      · intro i inside id bound
        change i < 3 at inside
        change ([some 1#u32, none, none] : List (Option U32))[i]? = some (some id) at bound
        interval_cases i <;> cases bound
        with_unfolding_all rfl
      · intro i inside
        change i < 0 at inside
        omega
    registerWidth := ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
    handlers := ⟨.nil, rfl, rfl⟩

theorem callee_label (prep : Prepared) :
    PendingBlockLabel (core prep.plan.ctx.atoms.names) (sourceState 5).frame (ssaState 6).frame := by
  exact ⟨callee_placement prep, 12#usize, beamModule.code.val[12], rfl, rfl, rfl, rfl, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
