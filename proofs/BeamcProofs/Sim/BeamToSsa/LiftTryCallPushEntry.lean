import BeamcProofs.Sim.BeamToSsa.LiftTryCallSaved
import BeamcProofs.Sim.BeamToSsa.LiftPushLandings

/-! A real call site of `push_entry_production`: the `try` of the protected
call example. The production analysis records, at the handler block, the
stack after the `try` pushes its handler. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift)
open scoped LiftOptimizedEcho.Fixture.Evaluation

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallPushEntry (a) : LiftMixed.ProgOf (core a) := ⟨none⟩

/-- The `try` is the third instruction of the emitted body block. -/
theorem try_emits : linked.emitsIn 1#usize 5#usize saved :=
  ⟨2#usize, afterInfo, afterBody, (beforeBody, 3#usize),
    (afterBody, 11#usize), info_schedule, body_emit, rfl,
    .emit .refl ⟨3#u32, rfl, by with_unfolding_all decide⟩ handler_emit rfl,
    started, body_path 0 2 (by decide), body_path 2 6 (by decide),
    body_done⟩

/-- The SSA frame at the body block's start, before the call's argument. -/
def ssaAtTry (value : FullVal) (extra : Nat) : Frame :=
  { (ssaBeforeCall .lifted value extra).frame with point := ⟨31, 2⟩ }

def tryPlacement (value : FullVal) (extra : Nat) :
    FramePlacement (core atomVector) (sourceState value extra 3).frame (ssaAtTry value extra) where
  fn := caller
  lifted := linked
  context := context
  block := 1#usize
  bytecode := 5#usize
  state := saved
  base := 0
  offset := 0
  current := 2#u32
  dense := 1#u32
  original := bodyEnd
  prefixRow := bodyStart
  row := caller.blocks.val[1]
  entry := caller.blocks.val[0]
  visited := visited
  sameModule := by with_unfolding_all rfl
  sourcePc := by with_unfolding_all rfl
  emission := try_emits
  active := rfl
  prefixAt := rfl
  originalAt := rfl
  reachable := reachable_body
  visitedWidth := rfl
  visitedRows := visited_rows
  rank := by with_unfolding_all rfl
  sourceMod := by with_unfolding_all rfl
  functionMod := by with_unfolding_all rfl
  linked := by with_unfolding_all rfl
  rowAt := rfl
  entryAt := rfl
  instructionPrefix := ⟨_, rfl⟩
  widthLower := by decide
  widthUpper := by decide
  offsetEq := rfl
  targetPc := by with_unfolding_all rfl
  registers := by
    constructor
    · intro i within id bound
      change i < 3 at within
      rcases i with _ | _ | _ | i
      · cases bound
        with_unfolding_all rfl
      · cases bound
      · cases bound
      · omega
    · intro i within id bound
      change i < 2 at within
      rcases i with _ | _ | i
      · cases bound
        with_unfolding_all rfl
      · cases bound
      · omega
    · intro i within id bound
      change i < 3 at within
      rcases i with _ | _ | _ | i
      · cases bound
        with_unfolding_all rfl
      · cases bound
      · cases bound
      · omega
    · intro i within id bound
      change i < 2 at within
      rcases i with _ | _ | i
      · cases bound
        with_unfolding_all rfl
      · cases bound
      · omega
    · intro i within id bound
      change i < 0 at within
      omega
    · intro i within id bound
      change i < 0 at within
      omega
  registerWidth := ⟨rfl, by change 5 ≤ U32.max; scalar_tac⟩
  handlers := ⟨.nil, rfl, rfl, rfl⟩
  contextOrigin := fun _ h => nomatch h

/-- The handler block's entry stack is the `try`'s handler row, as the
production analysis records it from the `try` cursor. -/
theorem handler_entry : linked.start.entry_state.val[2]? = some (some (vec [tryRow])) := by
  obtain ⟨e, st', read, apply, entry⟩ := LiftPushLandings.push_entry_production (tryPlacement .nil 0)
    (by change 3 ≤ U32.max; scalar_tac) (st0 := vec []) (stop := 11#usize) rfl rfl (by decide) rfl
    (.inl rfl) rfl (by with_unfolding_all rfl) (target := 2#usize)
    ⟨2#u32, rfl, by with_unfolding_all decide, rfl⟩
  have effect : FnLift.eff saved 5#usize = ok { echoEffect with defs := vec [4#u32], push := some tryRow } := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction
  obtain rfl := Result.ok_injective (read.symm.trans effect)
  have pushed : FnLift.apply_stack saved.hstack { echoEffect with defs := vec [4#u32], push := some tryRow } =
      ok (true, vec [tryRow]) := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (apply.symm.trans pushed))
  exact entry

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
