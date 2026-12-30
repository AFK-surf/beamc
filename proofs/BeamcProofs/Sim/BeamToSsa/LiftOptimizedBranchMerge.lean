import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchStepPaths
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchProjection
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedRelations

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard LiftReverse LiftOptimized
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)


private def liveSlot : Nat → Option (Nat × Nat)
  | 0 | 1 => some (0, 0)
  | 2 => some (2, 0)
  | 4 => some (4, 4)
  | 6 => some (5, 5)
  | _ => none

def branchRelocation : ProgramSimulation.Relocation where
  points p q := p.modAtom = q.modAtom ∧ q.pc = p.pc - (if p.pc ≤ 1 then 0 else 1)
  slots p _ slot := (liveSlot p.pc).bind fun (src, dst) => if slot = src then some dst else none
  injective := by
    intro p _ a b dst left right
    cases h : liveSlot p.pc with
    | none => simp [h] at left
    | some pair =>
      obtain ⟨x, y⟩ := pair
      simp only [h, Option.bind_some] at left right
      split at left <;> split at right <;> simp_all

private theorem oneBranchJoin (plan : MergeBlocks.Output function merged 1#u32) :
    ∃ edit : MergeBlocks.Join function.blocks plan.rows 0#usize plan.initial plan.table,
      edit.b = 1#usize ∧ edit.predecessor = function.blocks.val[0] ∧
      edit.successor = function.blocks.val[1] ∧ plan.preds.val[edit.b.val]? = some 1#u32 := by
  obtain ⟨a, edit, incoming⟩ := single_merge_history plan.history rfl
  have inside := (List.getElem?_eq_some_iff.mp edit.beforePred).1
  change a.val < 4 at inside
  have first : a.val = 0 := by
    have indices : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
    rcases indices with h | h | h | h
    · exact h
    all_goals
      have row := edit.beforePred
      have edge := edit.jump
      rw [h] at row
      rw [← Option.some.inj row] at edge
      cases edge
  obtain rfl : a = 0#usize := UScalar.eq_of_val_eq first
  have predecessor : edit.predecessor = function.blocks.val[0] := (Option.some.inj edit.beforePred).symm
  have jump := edit.jump
  rw [predecessor] at jump
  have dest := congrArg UScalar.val (ssa.SsaTerm.Jump.inj jump).1
  rw [edit.indexVal] at dest
  have successor : edit.b = 1#usize := UScalar.eq_of_val_eq dest.symm
  have row := edit.beforeSucc
  rw [successor] at row
  exact ⟨edit, successor, predecessor, (Option.some.inj row).symm, incoming⟩

private def removedEntry (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output function merged 1#u32)
    (edit : MergeBlocks.Join function.blocks plan.rows 0#usize plan.initial plan.table)
    (pred : edit.predecessor = function.blocks.val[0]) (succ : edit.successor = function.blocks.val[1])
    (b : edit.b = 1#usize) (incoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    MergeBlocks.RemovedEdge plan (LiftVertical.project (target atoms)) (branchChecked runtime process value) := by
  have params : edit.successor.params = vec [1#u32] :=
    (congrArg ssa.SsaBlock.params succ).trans (by with_unfolding_all rfl)
  have args : edit.args = vec [0#u32] := by
    have jumped := edit.jump
    rw [pred] at jumped
    have exactJump : ssa.SsaTerm.Jump 1#u32 (vec [0#u32]) = .Jump (UScalar.cast .U32 edit.b) edit.args := jumped
    exact (ssa.SsaTerm.Jump.inj exactJump).2.symm
  exact
    { before := function.blocks, after := plan.rows, oldTable := plan.initial, newTable := plan.table
      oldCount := 0#u32, newCount := 1#u32, a := 0#usize, edit := edit
      prefixPlan := .refl _, suffixPlan := .refl _
      nonEntry := by rw [b]; decide
      oneIncoming := incoming, increment := by with_unfolding_all rfl
      f := function, rows := rfl, base := 0, entry := [0#u32], localEntry := fun _ => none
      point := by rw [pred]; with_unfolding_all rfl
      arity := by
        rw [params, args]
        rfl
      code := by rw [pred]; with_unfolding_all rfl
      values := [(2, value)]
      read := by
        rw [params, args]
        with_unfolding_all rfl }

private theorem branchSelectSite (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (hit : Bool) (sameTest : value.exactEq (.int 0) = hit) :
    ProgramSimulation.Site runtime (LiftVertical.project (target atoms)) (optimized atoms) branchRelocation
      (branchEntered runtime process value) (branchChecked runtime process value) := by
  let s := branchEntered runtime process value
  let t := branchChecked runtime process value
  have reads : (compareRow (.param 1) 4).args.mapM (FullSsa.Operand.read t.frame.regs) =
      some [value, .int 0] := by with_unfolding_all rfl
  have operands : List.Forall₂ (ProgramSimulation.OperandAgreement (branchRelocation.slots s.frame.point t.frame.point))
      (compareRow (.param 3) 5).args (compareRow (.param 1) 4).args :=
    .cons (.register rfl) (.cons (.constant _) .nil)
  cases hit
  · exact .primitive (before := compareRow (.param 3) 5) (after := compareRow (.param 1) 4)
      (results := []) (first := []) (last := [])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) operands reads
      (comparison runtime _ sameTest _ _ _) (comparison runtime _ sameTest _ _ _) rfl rfl
      ⟨rfl, rfl⟩ (fun _ _ equation => by cases equation) .nil rfl
  · exact .guard (before := compareRow (.param 3) 5) (after := compareRow (.param 1) 4)
      (first := []) (last := [])
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) operands reads
      (comparison runtime _ sameTest _ _ _) (comparison runtime _ sameTest _ _ _) rfl rfl rfl rfl
      ⟨rfl, rfl⟩ (fun _ _ equation => by cases equation)

private def mergeIndex : Nat → Nat
  | 0 => 0
  | 1 | 2 => 1
  | 3 => 2
  | _ => 3

theorem branchMergeLinks (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) :
    ProgramSimulation.StateAgreement branchRelocation (branchStart process value) (branchStart process value) ∧
    ∀ (plan : MergeBlocks.Output function merged 1#u32) s t,
      ProgramSimulation.PairedReachable (FullSsa.step runtime (LiftVertical.project (target atoms)))
        (FullSsa.step runtime (optimized atoms)) (branchStart process value) (branchStart process value) s t →
      ProgramSimulation.StateAgreement branchRelocation s t →
      MergeBlocks.Site runtime (LiftVertical.project (target atoms)) (optimized atoms) branchRelocation plan s t := by
  let start := branchStart process value
  have sameStart : ProgramSimulation.Registers (branchRelocation.slots start.frame.point start.frame.point)
      start.frame.regs start.frame.regs := by
    intro l r linked
    change (if l = 0 then some 0 else none) = some r at linked
    split at linked <;> simp_all
  refine ⟨⟨⟨⟨rfl, rfl⟩, sameStart, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩, ?_⟩
  intro plan s t paired related
  let hit := value.exactEq (.int 0)
  obtain ⟨before, beforeEnd⟩ := beforeSteps atoms runtime process value hit rfl
  obtain ⟨after, afterEnd⟩ := afterSteps atoms runtime process value hit rfl
  obtain ⟨i, _, iBound, rfl⟩ := reachable_index (fun i h => ⟨_, before i h⟩) ⟨_, _, beforeEnd⟩
    (Nat.zero_le _) paired.reachable.1
  obtain ⟨j, _, jBound, rfl⟩ := reachable_index (fun j h => ⟨_, after j h⟩) ⟨_, _, afterEnd⟩
    (Nat.zero_le _) paired.reachable.2
  have index : j = mergeIndex i := by
    have atPoint := related.frame.location.2
    have classify {b : Bool} :
        (afterState runtime process value b j).frame.point.pc =
          (beforeState runtime process value b i).frame.point.pc -
            (if (beforeState runtime process value b i).frame.point.pc ≤ 1 then 0 else 1) →
          j = mergeIndex i := by
      cases b <;> interval_cases i <;> interval_cases j <;>
        first | exact fun _ => rfl | intro bad; cases bad
    exact classify atPoint
  subst j
  interval_cases i
  · exact .unchanged (.reductions (by with_unfolding_all rfl) (by with_unfolding_all rfl)
      ⟨rfl, rfl⟩ sameStart)
  · obtain ⟨edit, b, pred, succ, inc⟩ := oneBranchJoin plan
    let removed := removedEntry atoms runtime process value plan edit pred succ b inc
    have entered : (removed.transfer runtime).2 = branchEntered runtime process value := by
      have destination : removed.edit.b.val = 1 := congrArg UScalar.val b
      simp only [MergeBlocks.RemovedEdge.transfer, destination]
      with_unfolding_all rfl
    let checked := branchChecked runtime process value
    have relatedAfter : ProgramSimulation.StateAgreement branchRelocation
        (branchEntered runtime process value) checked := by
      refine ⟨⟨⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
      intro l r linked
      change (if l = 2 then some 0 else none) = some r at linked
      split at linked
      · rename_i same
        obtain rfl := Option.some.inj linked.symm
        subst l
        with_unfolding_all rfl
      · cases linked
    have selected := branchSelectSite atoms runtime process value hit rfl
    exact .merged removed
      (Eq.mpr (congrArg (fun s => MergeBlocks.Site runtime (LiftVertical.project (target atoms))
        (optimized atoms) branchRelocation plan s checked) entered) (.unchanged selected))
      (Eq.mpr (congrArg (fun s => ProgramSimulation.StateAgreement branchRelocation s checked) entered)
        relatedAfter)
  · exact .unchanged (branchSelectSite atoms runtime process value hit rfl)
  · apply MergeBlocks.Site.unchanged
    cases direction : hit
    all_goals
      rw [direction] at related
      exact ProgramSimulation.Site.constant_move related (by with_unfolding_all rfl)
        (by with_unfolding_all rfl) ⟨rfl, rfl⟩ (by
          intro l r h
          change (if l = _ then some _ else none) = some r at h
          split at h
          · rename_i same
            obtain rfl := Option.some.inj h.symm
            subst l
            with_unfolding_all rfl
          · cases h) rfl
  · cases hit
    all_goals
      exact .unchanged (.returns (by with_unfolding_all rfl) (by with_unfolding_all rfl)
        (.cons (.register rfl) .nil))

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
