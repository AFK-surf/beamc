import BeamcProofs.Sim.BeamToSsa.LiftTryCallEmission
import BeamcProofs.Sim.BeamToSsa.LiftTryCallSsa
import BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open LiftMixed LiftReachableFrames
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option maxHeartbeats 2500000

private def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32, 2#u32, 3#u32]

private def successorIds : Nat → alloc.vec.Vec U32
  | 0 => vec [2#u32]
  | 2 => vec [4#u32]
  | 4 => vec [3#u32]
  | _ => vec []

private theorem actual_successors (i : Nat) {row : ssa.SsaBlock} (atRow : rawRows.val[i]? = some row) :
    ssa.verify.block_succs row (alloc.vec.Vec.new U32) = ok (successorIds i) := by
  have within := (List.getElem?_eq_some_iff.mp atRow).1
  change i < 5 at within
  rcases i with _ | _ | _ | _ | _ | i
  all_goals try omega
  all_goals
    cases atRow
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem reachable_body : LiftReachability.Reachable rawRows 2 :=
  .edge .entry ⟨echoRawEntry, successorIds 0, 2#u32, rfl, actual_successors 0 rfl, by simp [successorIds, vec], rfl⟩

private theorem reachable_trampoline : LiftReachability.Reachable rawRows 4 :=
  .edge reachable_body ⟨bodyEnd, successorIds 2, 4#u32, rfl, actual_successors 2 rfl,
    by simp [successorIds, vec], rfl⟩

private theorem reachable_handler : LiftReachability.Reachable rawRows 3 :=
  .edge reachable_trampoline ⟨rawRows.val[4], successorIds 4, 3#u32, rfl, actual_successors 4 rfl,
    by simp [successorIds, vec], rfl⟩

private theorem reachability (i : Nat) :
    LiftReachability.Reachable rawRows i ↔ i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  constructor
  · intro reached
    induction reached with
    | entry => exact .inl rfl
    | @edge origin target _ edge ih =>
      obtain ⟨_, _, id, found, computed, member, valueAt⟩ := edge
      obtain rfl := Result.ok_injective ((actual_successors origin found).symm.trans computed)
      rcases ih with rfl | rfl | rfl | rfl
      · obtain rfl := List.mem_singleton.mp member
        exact .inr (.inl valueAt.symm)
      · obtain rfl := List.mem_singleton.mp member
        exact .inr (.inr (.inr valueAt.symm))
      · cases member
      · obtain rfl := List.mem_singleton.mp member
        exact .inr (.inr (.inl valueAt.symm))
  · rintro (rfl | rfl | rfl | rfl)
    · exact .entry
    · exact reachable_body
    · exact reachable_handler
    · exact reachable_trampoline

private theorem visited_rows (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable rawRows i := by
  rw [reachability]
  rcases i with _ | _ | _ | _ | _ | i
  · change 0#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change ssa.verify.NONE ≠ ssa.verify.NONE ↔ _
    simp
  · change 1#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change 2#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · change 3#u32 ≠ ssa.verify.NONE ↔ _
    with_unfolding_all decide
  · simp [BeamcProofs.Ssa.marked, BeamcProofs.Ssa.slot, visited, vec]

private def context : Frontend.Context :=
  (Frontend.moduleContext linkage beamModule []).get (by with_unfolding_all rfl)

private def sourceResume (value : FullVal) : Frame :=
  { (sourceCaller value).frame with regs := (sourceCaller value).frame.regs.write 0 .nil }
private def targetResume (value : FullVal) : Frame :=
  let before := ssaBeforeCall .lifted value 0
  { before.advance.frame with regs := before.frame.regs.write 6 .nil }

private def placement (value : FullVal) :
    FramePlacement (core atomVector) (sourceResume value) (targetResume value) where
  fn := caller
  lifted := linked
  context := context
  block := 1#usize
  bytecode := 8#usize
  state := resumeCursor
  base := 0
  offset := 2
  current := 2#u32
  dense := 1#u32
  original := bodyEnd
  prefixRow := resumeRow
  row := caller.blocks.val[1]
  entry := caller.blocks.val[0]
  visited := visited
  sameModule := by with_unfolding_all rfl
  sourcePc := by with_unfolding_all rfl
  emission := resume_emits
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
  instructionPrefix := List.prefix_rfl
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
  registerWidth := ⟨rfl, by change 5 ≤ U32.max; scalar_tac⟩
  handlers := ⟨.cons ⟨rfl, by with_unfolding_all rfl, rfl⟩ .nil, rfl, rfl⟩

private theorem slots : ReturnSlots resumeCursor caller.blocks.val[0].params.val 6 := by
  constructor
  · intro i within id bound
    change i < 3 at within
    rcases i with _ | _ | _ | i
    · cases bound
      with_unfolding_all decide
    · cases bound
    · cases bound
    · omega
  · intro i within id bound
    change i < 2 at within
    rcases i with _ | _ | i
    · cases bound
      with_unfolding_all decide
    · cases bound
    · omega

theorem saved_frames (value : FullVal) :
    SavedFramesAgree (core atomVector) Stage.lifted.code (sourceCaller value) (targetCaller .lifted value) := by
  with_unfolding_all
    exact saved_frame_of_resume rfl rfl rfl (.guarded sourceHandler Stage.lifted.callEdge.handler [] rfl rfl rfl)
      (placement value) slots

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
