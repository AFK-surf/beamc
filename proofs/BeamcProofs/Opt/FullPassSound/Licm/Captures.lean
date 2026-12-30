import BeamcProofs.Opt.FullPassSound.Licm.RoundShape
import BeamcProofs.Opt.FullPassSound.Licm.Coordinates
import BeamcProofs.Opt.FullPassSound.Licm.Eligible
import BeamcProofs.Opt.FullPassSound.Shared.ReferenceTables

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Gvn (closureCapture)

private theorem retarget_capture (old fresh : U32) (i : ssa.SsaInstr) :
    closureCapture (retargetInstruction old fresh i) = closureCapture i := by
  cases i <;> rfl

private theorem flatMap_as_flatten {α β : Type} (items : List α) (f : α → List β) :
    items.flatMap f = (items.map f).flatten := by
  induction items with
  | nil => rfl
  | cons first rest ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

private def rowCaptures (block : ssa.SsaBlock) : List (Nat × Nat) :=
  block.instrs.val.filterMap closureCapture

private def functionCaptures (f : ssa.SsaFunction) : List (Nat × Nat) :=
  f.blocks.val.flatMap rowCaptures

private theorem PreparedAppend.captures {f prepared : ssa.SsaFunction} {header ph : Usize}
    {outside : List U32} (shape : PreparedAppend f prepared header ph outside) :
    functionCaptures prepared = functionCaptures f := by
  have rows : prepared.blocks.val.map rowCaptures = f.blocks.val.map rowCaptures ++ [[]] := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases found : f.blocks.val[i]? with
    | none =>
      have after : f.blocks.val.length ≤ i := List.getElem?_eq_none_iff.mp found
      rw [List.getElem?_append_right (by simpa only [List.length_map] using after), List.length_map]
      by_cases atPh : i = ph.val
      · subst i
        rw [shape.newRow]
        simp [shape.preheaderIndex, emptyPreheader, rowCaptures]
      · have past : prepared.blocks.val.length ≤ i := by
          rw [shape.blocks]
          rw [shape.preheaderIndex] at atPh
          omega
        have beyond : 1 ≤ i - f.blocks.val.length := by
          rw [shape.preheaderIndex] at atPh
          omega
        rw [List.getElem?_eq_none past, Option.map_none, List.getElem?_eq_none beyond]
    | some row =>
      have old : i < (f.blocks.val.map rowCaptures).length := by
        simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp found).1
      rw [List.getElem?_append_left old, List.getElem?_map, found]
      have identified := shape.rows i row found
      split at identified
      · obtain ⟨other, after, rewritten⟩ := identified
        rw [after, Option.map_some, Option.map_some]
        unfold rowCaptures
        rw [rewritten.instructions, List.filterMap_map]
        have captures : closureCapture ∘ retargetInstruction
            (UScalar.cast .U32 header) (UScalar.cast .U32 ph) = closureCapture := by
          funext op
          exact retarget_capture _ _ op
        rw [captures]
      · rw [identified]
  unfold functionCaptures
  rw [flatMap_as_flatten, flatMap_as_flatten, rows]
  simp

private theorem capture_of_speculation {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {op : ssa.SsaInstr}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f)
    (selected : opt.licm.speculatable p fi fx op = ok true) : closureCapture op = none := by
  cases op <;> try rfl
  case MakeFun dst callee captures =>
    exact False.elim (production_makeFun_not_hoisted p fi fx f dst callee captures read selected)

private theorem captures_empty {items : List ssa.SsaInstr}
    (noneIn : ∀ op ∈ items, closureCapture op = none) : items.filterMap closureCapture = [] := by
  induction items with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filterMap_cons, noneIn hd List.mem_cons_self,
      ih (fun op found => noneIn op (List.mem_cons_of_mem _ found))]

private theorem selected_instructions_have_no_captures
    {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {body : opt.util.BitSet} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {positions : List (U32 × U32)} {instructions : List ssa.SsaInstr}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f)
    (ordered : CandidatesInOrder p fi fx f body defs positions)
    (paired : positions.mapM (instructionAt f) = some instructions) :
    ∀ op ∈ instructions, closureCapture op = none := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp paired
  suffices consume : ∀ pos selected, List.Forall₂ (fun site opcode =>
      instructionAt f site = some opcode) pos selected →
      (∀ site ∈ pos, ∃ earlier, HoistCandidate p fi fx f body defs earlier site) →
      ∀ op ∈ selected, closureCapture op = none by
    exact consume _ _ aligned (fun site found => ordered.member found)
  intro pos selected related
  induction related with
  | nil => simp
  | @cons site op rest tail same aligned ih =>
    intro candidates opcode included
    rcases List.mem_cons.mp included with rfl | later
    · obtain ⟨_, original, lookup, _, speculate, _⟩ := candidates site List.mem_cons_self
      have identical := Option.some.inj (lookup.symm.trans same)
      subst original
      exact capture_of_speculation read speculate
    · exact ih (fun position member => candidates position (List.mem_cons_of_mem _ member)) opcode later

private theorem MotionShape.captures {f target : ssa.SsaFunction} {positions : CandidatePositions}
    {ph : Usize} (shape : MotionShape f target positions ph)
    (skips : ∀ row column block op, f.blocks.val[row]? = some block →
      block.instrs.val[column]? = some op → candidateAt positions.val row column = true →
      closureCapture op = none)
    (added : ∀ op ∈ shape.inserted, closureCapture op = none) :
    functionCaptures target = functionCaptures f := by
  have rows : target.blocks.val.map rowCaptures = f.blocks.val.map rowCaptures := by
    apply List.ext_getElem?
    intro row
    simp only [List.getElem?_map]
    cases found : f.blocks.val[row]? with
    | none =>
      have past := List.getElem?_eq_none_iff.mp found
      rw [List.getElem?_eq_none (shape.widths.symm ▸ past)]
    | some block =>
      obtain ⟨next, nextAt, _, _, _, code⟩ := shape.rows row block found
      rw [nextAt, Option.map_some, Option.map_some]
      unfold rowCaptures
      rw [code, List.filterMap_append, keepInstructions_compaction,
        RowCompaction.compact_filterMap _ _ _ (fun col op atOp omitted =>
          skips row col block op found atOp (by cases marked : candidateAt positions.val row col <;> simp_all))]
      split
      · rw [captures_empty added, List.append_nil]
      · simp
  unfold functionCaptures
  rw [flatMap_as_flatten, flatMap_as_flatten, rows]

/-- Neither preheader creation nor the production motion changes the
closure capture records consumed by the linked reference compiler. -/
theorem HoistRound.capture_counts {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi p q fx fx')
    (supported : ∀ block ∈ round.source.blocks.val, ReferenceTerm block.term)
    (fits : round.source.blocks.val.length < 2 ^ 32)
    (colFits : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32) :
    referenceCaptureCounts q = referenceCaptureCounts p := by
  have capturesBefore : functionCaptures round.original = functionCaptures round.source := by
    obtain ⟨_, _, beforeMotion | beforeMotion⟩ := round.prepared_shape supported
    · rw [beforeMotion.1]
    · obtain ⟨prepared⟩ := beforeMotion
      exact prepared.captures
  obtain ⟨motion, fromSource, sameCoordinates⟩ := round.motion_shape supported fits colFits
  obtain ⟨defs, _, _, ordered⟩ := round.candidate_order colFits
  have skipped row col block opcode (oldRow : round.original.blocks.val[row]? = some block)
      (oldOp : block.instrs.val[col]? = some opcode)
      (removed : candidateAt round.candidates.val row col = true) : closureCapture opcode = none := by
    obtain ⟨pos, listed, matched⟩ := List.any_eq_true.mp removed
    obtain ⟨sameRow, sameColumn⟩ := Bool.and_eq_true_iff.mp matched
    have originalAt : instructionAt round.original pos = some opcode := by
      simp only [instructionAt, beq_iff_eq.mp sameRow, beq_iff_eq.mp sameColumn,
        oldRow, oldOp, Option.bind_some]
    have sourceAt := (sameCoordinates pos listed).symm.trans originalAt
    obtain ⟨_, actual, lookup, _, allowed, _⟩ := ordered.member listed
    have identical := Option.some.inj (lookup.symm.trans sourceAt)
    subst actual
    exact capture_of_speculation round.sourceRead allowed
  have capturesAfter := motion.captures skipped
    (selected_instructions_have_no_captures round.sourceRead ordered fromSource)
  obtain ⟨edit, oldFn, newFn⟩ := round.replacement
  obtain ⟨sourceList, targetList⟩ := edit.source_target_function_lists
  change q.functions.val.flatMap functionCaptures = p.functions.val.flatMap functionCaptures
  conv_lhs => rw [targetList]
  conv_rhs => rw [sourceList]
  simp only [List.flatMap_append, List.flatMap_cons, oldFn, newFn, capturesBefore, capturesAfter]

end BeamcProofs.Opt.FullPassSound.Licm
