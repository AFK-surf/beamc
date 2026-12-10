import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailSteps
import BeamcProofs.Sim.BeamToSsa.LiftSavedFrameRelocation
import BeamcProofs.Sim.BeamToSsa.LiftClosedRewriteStages
import BeamcProofs.Opt.Extracted.RemoveUnreachable

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open LiftOptimized (reachable_index)
open LiftOptimizedEcho.Fixture (vec)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedEcho.Fixture.TailCall (mergedCallee compactedCallee merge_callee compact_callee)

def relocation (joined : Bool) : ProgramSimulation.Relocation where
  points p q := p.modAtom = q.modAtom ∧ q.pc = if joined && p.pc == 8 then 7 else p.pc
  slots p _ slot := if joined && p.pc == 8 then (if slot = 2 then some 0 else none) else some slot
  injective := by
    intro p _ x y dst left right
    change (if joined && p.pc == 8 then (if x = 2 then some 0 else none) else some x) = some dst at left
    change (if joined && p.pc == 8 then (if y = 2 then some 0 else none) else some y) = some dst at right
    by_cases moved : (joined && p.pc == 8) = true
    · rw [ite_eq_left moved] at left right
      split at left <;> split at right <;> simp_all
    · rw [ite_eq_right moved] at left right
      exact Option.some.inj (left.trans right.symm)

private theorem same_registers (joined : Bool) {pc : Nat} (outside : pc ≠ 8) (regs : RegFile) :
    ProgramSimulation.Registers ((relocation joined).slots ⟨31, pc⟩ ⟨31, pc⟩) regs regs := by
  intro l r bound
  have equal : l = r := by cases joined <;> simpa [relocation, outside] using bound
  rw [equal]

private theorem same_entry (joined : Bool) (process : Process World) (value : FullVal) :
    ProgramSimulation.StateAgreement (relocation joined) (start process value) (start process value) :=
  ⟨⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 0 ≠ 8) _, rfl, rfl, rfl, rfl⟩,
    .nil, rfl⟩

private theorem saved_agrees (joined : Bool) (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.ContinuationAgreement (relocation joined) (saved runtime process value)
      (saved runtime process value) :=
  ⟨⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 4 ≠ 8) _, rfl, rfl, rfl, rfl⟩,
    .cons (by cases joined <;> rfl) .nil, ⟨rfl, rfl⟩⟩

/-- Both optimizer relocations keep the caller's saved registers and return location. -/
theorem saved_call_relocations (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) :
    List.Forall₂ (LiftReachableFrames.SavedContinuationRelocation (relocation true)
      (.reference (before atoms)) (.reference (merged atoms)))
      (pathState false runtime process value 6).stack (pathState true runtime process value 5).stack ∧
    List.Forall₂ (LiftReachableFrames.SavedContinuationRelocation (relocation false)
      (.reference (merged atoms)) (.reference (compacted atoms)))
      (pathState true runtime process value 5).stack (pathState true runtime process value 5).stack :=
  ⟨.cons (.of_unprotected (saved_agrees true runtime process value)) .nil,
   .cons (.of_unprotected (saved_agrees false runtime process value)) .nil⟩

private theorem early_site {source target : FullSsa.Program} {beforeAfter : Bool}
    (sourceRows : CodeRows source beforeAfter) (targetRows : CodeRows target true) (joined : Bool)
    (runtime : Runtime World) (process : Process World) (value : FullVal) (i : Nat) (inside : i < 5) :
    ProgramSimulation.Site runtime source target (relocation joined)
      (pathState beforeAfter runtime process value i) (pathState true runtime process value i) := by
  have sourceCode := code_at sourceRows runtime process value i (by cases beforeAfter <;> simp [addIndex] <;> omega)
  have targetCode := code_at targetRows runtime process value i (by change i ≤ 7; omega)
  interval_cases i
  · exact .reductions sourceCode targetCode ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 1 ≠ 8) _)
  · refine .conditional (choose := true) (read := [(2, value)]) sourceCode targetCode (.constant _) rfl ?_
    exact ⟨rfl, .cons ⟨by cases joined <;> rfl, .register (by cases joined <;> rfl)⟩ .nil,
      ⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 2 ≠ 8) _⟩
  · exact .constant_move
      ⟨⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 2 ≠ 8) _, rfl, rfl, rfl, rfl⟩,
        .nil, rfl⟩ sourceCode targetCode ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 3 ≠ 8) _) (by cases joined <;> rfl)
  · refine .localCall (before := [.param 5]) (after := [.param 5]) (reps := none)
      (sm := .keepMany [5]) (tm := .keepMany [5]) sourceCode targetCode
      (.cons (.register (by cases joined <;> rfl)) .nil) ?_ (.cons (saved_agrees joined runtime process value) .nil)
    intro args
    exact ⟨⟨rfl, by cases joined <;> rfl⟩, same_registers joined (by decide : 6 ≠ 8) _, rfl, rfl, rfl, rfl⟩
  · exact .reductions sourceCode targetCode ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 7 ≠ 8) _)

private theorem addition_site {source target : FullSsa.Program} {beforeAfter : Bool}
    (sourceRows : CodeRows source beforeAfter) (targetRows : CodeRows target true) (joined : Bool)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.Site runtime source target (relocation joined)
      (resumed runtime process value) (resumed runtime process value) := by
  have sourceCode := add_fetch sourceRows runtime process value
  have targetCode := add_fetch targetRows runtime process value
  have operands : List.Forall₂ (ProgramSimulation.OperandAgreement
      ((relocation joined).slots (resumed runtime process value).frame.point
        (resumed runtime process value).frame.point)) addition.args addition.args :=
    .cons (.register (by cases joined <;> rfl)) (.cons (.register (by cases joined <;> rfl)) .nil)
  by_cases numeric : ∃ n, value = .int n
  · obtain ⟨n, rfl⟩ := numeric
    exact .primitive (args := [.int n, passed]) (results := [.int (n + 27)]) (first := []) (last := [])
      sourceCode targetCode operands rfl rfl rfl rfl rfl ⟨rfl, by cases joined <;> rfl⟩
      (same_registers joined (by decide : 5 ≠ 8) _) (.cons (by cases joined <;> rfl) .nil) rfl
  · have eval : addition.op.eval runtime 31 (resumed runtime process value).process [value, passed] =
        .failed badarith (resumed runtime process value).process [] := by
      cases value <;> first | exact (numeric ⟨_, rfl⟩).elim | rfl
    exact .raisePrimitive sourceCode targetCode operands rfl eval eval rfl rfl rfl

private theorem final_site {source target : FullSsa.Program} {beforeAfter : Bool}
    (sourceRows : CodeRows source beforeAfter) (targetRows : CodeRows target true) (joined : Bool)
    (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.Site runtime source target (relocation joined)
      (summed runtime process value) (summed runtime process value) :=
  .returns (return_fetch sourceRows runtime process value) (return_fetch targetRows runtime process value)
    (.cons (.register (by cases joined <;> rfl)) .nil)

private theorem callee_return (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) :
    ProgramSimulation.Site runtime (before atoms) (merged atoms) (relocation true)
      (calleeBody runtime process value) (calleeChecked runtime process value) :=
  .returns (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil)

private theorem callee_agrees (runtime : Runtime World) (process : Process World) (value : FullVal) :
    ProgramSimulation.StateAgreement (relocation true)
      (calleeBody runtime process value) (calleeChecked runtime process value) := by
  refine ⟨⟨⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl⟩, .cons (saved_agrees true runtime process value) .nil, rfl⟩
  intro left right bound
  change (if left = 2 then some 0 else none) = some right at bound
  split at bound
  · rename_i slot
    obtain rfl : left = 2 := slot
    obtain rfl := Option.some.inj bound.symm
    rfl
  · cases bound

private def removed_edge (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output callee mergedCallee 1#u32)
    (edit : MergeBlocks.Join callee.blocks plan.rows 0#usize plan.initial plan.table)
    (b : edit.b = 1#usize) (pred : edit.predecessor = callee.blocks.val[0])
    (succ : edit.successor = callee.blocks.val[1]) (incoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    MergeBlocks.RemovedEdge plan (before atoms) (calleeChecked runtime process value) := by
  have args : edit.args = vec [0#u32] := by
    have jumped := edit.jump
    rw [pred] at jumped
    have exactJump : ssa.SsaTerm.Jump 1#u32 (vec [0#u32]) = .Jump (UScalar.cast .U32 edit.b) edit.args := jumped
    exact (ssa.SsaTerm.Jump.inj exactJump).2.symm
  have params : edit.successor.params = vec [1#u32] :=
    (congrArg ssa.SsaBlock.params succ).trans (by with_unfolding_all rfl)
  exact
    { before := callee.blocks, after := plan.rows, oldTable := plan.initial, newTable := plan.table
      oldCount := 0#u32, newCount := 1#u32, a := 0#usize, edit := edit
      prefixPlan := .refl _, suffixPlan := .refl _
      nonEntry := by rw [b]; decide
      oneIncoming := incoming, increment := by with_unfolding_all rfl
      f := callee, rows := rfl, base := 6, entry := [0#u32], localEntry := fun _ => none
      point := by rw [pred]; with_unfolding_all rfl
      arity := by rw [args, params]; rfl
      code := by rw [pred]; with_unfolding_all rfl
      values := [(2, passed)]
      read := by rw [args, params]; with_unfolding_all rfl }

private theorem merge_index {i j : Nat} (hi : i ≤ 8) (hj : j ≤ 7)
    (related : pc true j = (if pc false i = 8 then 7 else pc false i)) :
    j = if i ≤ 5 then i else i - 1 := by
  interval_cases i <;> interval_cases j <;> first | rfl | cases related

private theorem merge_cover (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (plan : MergeBlocks.Output callee mergedCallee 1#u32)
    (s t : State World)
    (reached : ProgramSimulation.PairedReachable (FullSsa.step runtime (before atoms))
      (FullSsa.step runtime (merged atoms)) (start process value) (start process value) s t)
    (related : ProgramSimulation.StateAgreement (relocation true) s t) :
    MergeBlocks.Site runtime (before atoms) (merged atoms) (relocation true) plan s t := by
  obtain ⟨i, hi, rfl⟩ := reach_path (before_rows atoms) runtime process value reached.reachable.1
  obtain ⟨j, hj, rfl⟩ := reach_path (merged_rows atoms) runtime process value reached.reachable.2
  have points := related.frame.location
  rw [path_point false runtime process value i hi, path_point true runtime process value j hj] at points
  have equal := merge_index hi hj (by
    simpa only [relocation, Bool.true_and, beq_iff_eq] using points.2)
  change i ≤ 8 at hi
  subst j
  by_cases early : i < 5
  · have same : (if i ≤ 5 then i else i - 1) = i := ite_eq_left (by omega)
    rw [same]
    exact .unchanged (early_site (before_rows atoms) (merged_rows atoms) true runtime process value i early)
  · interval_cases i
    · obtain ⟨edit, b, pred, succ, inc⟩ :=
          LiftClosedRewriteStages.single_merge_two_blocks plan rfl (fun _ _ mismatch => by cases mismatch)
      let removed := removed_edge atoms runtime process value plan edit b pred succ inc
      have transfer : (removed.transfer runtime).2 = calleeBody runtime process value := by
        have destination : removed.edit.b.val = 1 := congrArg UScalar.val b
        simp only [MergeBlocks.RemovedEdge.transfer, destination]
        with_unfolding_all rfl
      refine .merged removed ?_ ?_
      · exact transfer ▸ .unchanged (callee_return atoms runtime process value)
      · exact transfer ▸ callee_agrees runtime process value
    · exact .unchanged (callee_return atoms runtime process value)
    · exact .unchanged (addition_site (before_rows atoms) (merged_rows atoms) true runtime process value)
    · exact .unchanged (final_site (before_rows atoms) (merged_rows atoms) true runtime process value)

private theorem compact_cover (atoms : alloc.vec.Vec String) (runtime : Runtime World)
    (process : Process World) (value : FullVal) (s t : State World)
    (reached : ProgramSimulation.PairedReachable (FullSsa.step runtime (merged atoms))
      (FullSsa.step runtime (compacted atoms)) (start process value) (start process value) s t)
    (related : ProgramSimulation.StateAgreement (relocation false) s t) :
    ProgramSimulation.Site runtime (merged atoms) (compacted atoms) (relocation false) s t := by
  obtain ⟨i, hi, rfl⟩ := reach_path (merged_rows atoms) runtime process value reached.reachable.1
  obtain ⟨j, hj, rfl⟩ := reach_path (compacted_rows atoms) runtime process value reached.reachable.2
  have points := related.frame.location
  rw [path_point true runtime process value i hi, path_point true runtime process value j hj] at points
  change i ≤ 7 at hi
  change j ≤ 7 at hj
  have same : i = j := by
    have eq : pc true j = pc true i := points.2
    interval_cases i <;> interval_cases j <;> first | rfl | cases eq
  subst j
  by_cases early : i < 5
  · exact early_site (merged_rows atoms) (compacted_rows atoms) false runtime process value i early
  · interval_cases i
    · exact .returns (by with_unfolding_all rfl) (by with_unfolding_all rfl) (.cons (.register rfl) .nil)
    · exact addition_site (merged_rows atoms) (compacted_rows atoms) false runtime process value
    · exact final_site (merged_rows atoms) (compacted_rows atoms) false runtime process value

private theorem no_closures (atoms : alloc.vec.Vec String) :
    (before atoms).funs = (fun _ _ => none) ∧ (merged atoms).funs = (fun _ _ => none) ∧
      (compacted atoms).funs = (fun _ _ => none) := by
  rw [(CoreToFullSsa.program_tables (before_projected atoms)).2,
    (CoreToFullSsa.program_tables (merged_projected atoms)).2,
    (CoreToFullSsa.program_tables (compacted_projected atoms)).2]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext m i
    rcases i with _ | _ | i
    · with_unfolding_all change (if (0 : Nat) ≠ 0 ∨ 31 ≠ m then none else none) = _
      split <;> rfl
    · with_unfolding_all change (if (1 : Nat) ≠ 1 ∨ 31 ≠ m then none else none) = _
      split <;> rfl
    · with_unfolding_all rfl

private theorem boundaries (atoms : alloc.vec.Vec String) :
    StageBoundary (before atoms) (merged atoms) ∧ StageBoundary (merged atoms) (compacted atoms) := by
  obtain ⟨fBefore, fMerged, fCompacted⟩ := no_closures atoms
  exact ⟨⟨fun call => congrArg Option.isSome (call_entry atoms call).1,
    congrArg funSignatures (fMerged.trans fBefore.symm), by with_unfolding_all rfl⟩,
    ⟨fun call => congrArg Option.isSome (call_entry atoms call).2,
    congrArg funSignatures (fCompacted.trans fMerged.symm), by with_unfolding_all rfl⟩⟩

private theorem absence_of_infinite_run {code : FullSsa.Program}
    (rowsAt : CodeRows code true)
    (entry : ∀ {call : ExportedCall} {p : Point}, call.entry code = some p →
      ∃ value, p = ⟨31, 0⟩ ∧ call.args = [value])
    (runtime : Runtime World) (call : ExportedCall) (process : Process World) {t : Point}
    (ht : call.entry code = some t) :
    ∀ states events, ¬ InfiniteRun (FullSsa.step runtime code) (State.initial t process call.args) states events := by
  obtain ⟨value, rfl, args⟩ := entry ht
  rw [args]
  intro states events infinite
  obtain ⟨_, _, next, _, _, last⟩ := terminal_path rowsAt runtime process value
  exact LiftClosedRewriteStages.no_infinite_of_terminal_path next last infinite

/-- Merge the callee's forwarding edge, then remove its dead row. Both
closed stages preserve the caller's saved frame across CALL and RET. -/
theorem pipeline (atoms : alloc.vec.Vec String) :
    ProductionPipeline (fun _ => True) (before atoms) (compacted atoms) := by
  obtain ⟨mergeBoundary, compactBoundary⟩ := boundaries atoms
  have mergedEntry {call : ExportedCall} {p : Point} (h : call.entry (merged atoms) = some p) :=
    entry_shape atoms ((call_entry atoms call).1.symm.trans h)
  have compactedEntry {call : ExportedCall} {p : Point} (h : call.entry (compacted atoms) = some p) :=
    mergedEntry ((call_entry atoms call).2.symm.trans h)
  refine .cons (LiftClosedRewriteStages.ofTerminatingTarget (merged_projected atoms) mergeBoundary ?_
      (absence_of_infinite_run (merged_rows atoms) mergedEntry))
    (.single (LiftClosedRewriteStages.ofTerminatingTarget (compacted_projected atoms) compactBoundary ?_
      (absence_of_infinite_run (compacted_rows atoms) compactedEntry)))
  · intro World runtime _ _ call process t s _ ht hs
    obtain rfl := Option.some.inj (ht.symm.trans ((call_entry atoms call).1.trans hs))
    obtain ⟨value, rfl, args⟩ := entry_shape atoms hs
    rw [args]
    exact MergeBlocks.semantic_refinement runtime merge_callee _ _ _ _ _
      (same_entry true process value) (merge_cover atoms runtime process value)
  · intro World runtime _ _ call process t s _ ht hs
    obtain rfl := Option.some.inj (ht.symm.trans ((call_entry atoms call).2.trans hs))
    obtain ⟨value, rfl, args⟩ := mergedEntry hs
    rw [args]
    refine RemoveUnreachable.semantic_refinement runtime compact_callee _ _ _ (same_entry false process value)
      ?_ (fun _ => compact_cover atoms runtime process value)
    intro equal
    have lengths := congrArg (fun f : ssa.SsaFunction => f.blocks.val.length) equal
    cases lengths

theorem optimized_differs (atoms : alloc.vec.Vec String) : compacted atoms ≠ before atoms := by
  intro equal
  have lengths := congrArg (fun code : FullSsa.Program => (code.blocks 31).size) equal
  change 8 = 9 at lengths
  cases lengths

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailStages
