import BeamcProofs.Opt.FullPassSound.Licm.MotionRows
import BeamcProofs.Opt.FullPassSound.Licm.Production

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem row_shape_at {before after : ssa.SsaFunction} {row : Nat}
    {original : ssa.SsaBlock}
    (same : after.blocks.val.map rowShape = before.blocks.val.map rowShape)
    (read : before.blocks.val[row]? = some original) :
    ∃ changed, after.blocks.val[row]? = some changed ∧ rowShape changed = rowShape original := by
  have found := congrArg (fun rows : List _ => rows[row]?) same
  rw [List.getElem?_map, List.getElem?_map, read] at found
  cases changedAt : after.blocks.val[row]? with
  | none => rw [changedAt] at found; cases found
  | some changed =>
    rw [changedAt] at found
    exact ⟨changed, rfl, Option.some.inj found⟩

private theorem filter_indexed_agreement (keep : Nat → Bool)
    (left right : List α) (start : Nat)
    (len : left.length = right.length)
    (agree : ∀ index, keep (start + index) = true → left[index]? = right[index]?) :
    ((left.zipIdx start).filter (fun pair => keep pair.2)).map Prod.fst =
      ((right.zipIdx start).filter (fun pair => keep pair.2)).map Prod.fst := by
  induction left generalizing right start with
  | nil =>
    cases right with
    | nil => rfl
    | cons _ _ => simp at len
  | cons one rest ih =>
    cases right with
    | nil => simp at len
    | cons other tail =>
      have tailAgrees : ∀ i, keep (start + 1 + i) = true → rest[i]? = tail[i]? := by
        intro i inRange
        have kept : keep (start + (i + 1)) = true := by
          rwa [show start + (i + 1) = start + 1 + i by omega]
        exact agree (i + 1) kept
      have sameTail := ih tail (start + 1) (by simpa using len) tailAgrees
      simp only [List.zipIdx_cons, List.filter_cons]
      cases kept : keep start
      · simp only [Bool.false_eq_true, ite_false, sameTail]
      · have changed : one = other :=
          Option.some.inj (agree 0 (by simpa only [Nat.add_zero] using kept))
        simp only [ite_true, List.map_cons, changed, sameTail]

private theorem unselected_coordinates
    {before after : ssa.SsaFunction} {positions : CandidatePositions} {row : Nat}
    {old new : ssa.SsaBlock}
    (rowFit : row < 2 ^ 32) (columnsFit : old.instrs.val.length ≤ 2 ^ 32)
    (width : new.instrs.val.length = old.instrs.val.length)
    (original : before.blocks.val[row]? = some old)
    (marked : after.blocks.val[row]? = some new)
    (untouched : ∀ pos, pos ∉ positions.val → instructionAt after pos = instructionAt before pos) :
    ∀ col, candidateAt positions.val row col = false →
      new.instrs.val[col]? = old.instrs.val[col]? := by
  intro col kept
  by_cases inside : col < old.instrs.val.length
  · let r : U32 := UScalar.ofNatCore row rowFit
    let c : U32 := UScalar.ofNatCore col (inside.trans_le columnsFit)
    have absent : (r, c) ∉ positions.val := by
      intro member
      have atPos : candidateAt positions.val row col = true := by
        apply List.any_eq_true.mpr
        exact ⟨(r, c), member, by simp [r, c, UScalar.ofNatCore_val_eq]⟩
      rw [kept] at atPos
      contradiction
    have unchanged := untouched (r, c) absent
    simpa only [instructionAt, r, c, Prod.fst, Prod.snd, UScalar.ofNatCore_val_eq,
      original, marked, Option.bind_some] using unchanged
  · have out : old.instrs.val.length ≤ col := by omega
    rw [List.getElem?_eq_none out, List.getElem?_eq_none (width ▸ out)]

private theorem keepInstructions_eq {before after : ssa.SsaFunction}
    {positions : CandidatePositions} {row : Nat} {old new : ssa.SsaBlock}
    (rowFit : row < 2 ^ 32) (columnsFit : old.instrs.val.length ≤ 2 ^ 32)
    (width : new.instrs.val.length = old.instrs.val.length)
    (original : before.blocks.val[row]? = some old)
    (marked : after.blocks.val[row]? = some new)
    (untouched : ∀ pos, pos ∉ positions.val → instructionAt after pos = instructionAt before pos) :
    keepInstructions positions.val row new.instrs.val =
      keepInstructions positions.val row old.instrs.val := by
  unfold keepInstructions
  apply filter_indexed_agreement (fun index => !(candidateAt positions.val row index)) _ _ 0 width
  intro i kept
  have stays : candidateAt positions.val row i = false := by
    simpa using kept
  exact unselected_coordinates rowFit columnsFit width original marked untouched i stays

private theorem row_shape_fields {a b : ssa.SsaBlock} (same : rowShape a = rowShape b) :
    a.id = b.id ∧ a.params = b.params ∧ a.term = b.term ∧ a.instrs.val.length = b.instrs.val.length :=
  ⟨congrArg Prod.fst same, congrArg (fun t => t.2.1) same,
    congrArg (fun t => t.2.2.1) same, congrArg (fun t => t.2.2.2) same⟩

private theorem absent_row_unmodified {before after : ssa.SsaFunction}
    {positions : CandidatePositions} {row : Nat} {old new : ssa.SsaBlock}
    (rowFit : row < 2 ^ 32) (columnsFit : old.instrs.val.length ≤ 2 ^ 32)
    (width : new.instrs.val.length = old.instrs.val.length)
    (original : before.blocks.val[row]? = some old)
    (marked : after.blocks.val[row]? = some new)
    (untouched : ∀ pos, pos ∉ positions.val → instructionAt after pos = instructionAt before pos)
    (absent : ∀ pos ∈ positions.val, pos.1.val ≠ row) :
    new.instrs.val = old.instrs.val := by
  apply List.ext_getElem?
  intro c
  apply unselected_coordinates rowFit columnsFit width original marked untouched
  apply Bool.eq_false_iff.mpr
  intro included
  obtain ⟨pos, chosen, tested⟩ := List.any_eq_true.mp included
  exact absent pos chosen (beq_iff_eq.mp (Bool.and_eq_true_iff.mp tested).1)

/-- A successful production motion leaves one original row for every input
row. Only selected instructions disappear and the actual ordered hoists
are appended to the chosen insertion row. -/
structure MotionShape (source result : ssa.SsaFunction) (positions : CandidatePositions)
    (ph : Usize) where
  inserted : List ssa.SsaInstr
  fromSource : positions.val.mapM (instructionAt source) = some inserted
  widths : result.blocks.val.length = source.blocks.val.length
  rows : ∀ i block, source.blocks.val[i]? = some block →
    ∃ new, result.blocks.val[i]? = some new ∧
      new.id = block.id ∧ new.params = block.params ∧ new.term = block.term ∧
      new.instrs.val = keepInstructions positions.val i block.instrs.val ++
        if i = ph.val then inserted else []

theorem production_motion_shape {source result : ssa.SsaFunction} {positions : CandidatePositions}
    {body : opt.util.BitSet} {ph : Usize} {count : U32}
    (rowBound : source.blocks.val.length ≤ 2 ^ 32)
    (colBound : ∀ block ∈ source.blocks.val, block.instrs.val.length ≤ 2 ^ 32)
    (distinct : positions.val.Nodup)
    (inLoop : ∀ pos ∈ positions.val, bmem body pos.1.val = true)
    (atPreheader : ph.val < source.blocks.val.length)
    (run : moveCandidates source ph body positions = ok (result, count)) :
    Nonempty (MotionShape source result positions ph) := by
  unfold moveCandidates at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨marked, taken⟩, taking, run⟩ := run
  change Std.bind (opt.licm.licm_loop0_loop3 body positions marked 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨fn, m, n, a, conv, parameters, returns, rows, types⟩, compact, run⟩ := run
  change Std.bind (opt.licm.licm_loop0_loop4 ph rows taken 0#usize) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨⟨final, restored⟩, appended, run⟩ := run
  simp only [lift, bind_ok] at run
  change ok ((⟨fn, m, n, a, conv, parameters, returns, final, types⟩ : ssa.SsaFunction),
    UScalar.cast .U32 restored.len) = _ at run
  cases Result.ok_injective run
  obtain ⟨takenFrom, untouched, rowShapeEq⟩ := takeHoists distinct taking
  have markedLength : marked.blocks.val.length = source.blocks.val.length := by
    simpa only [List.length_map] using congrArg List.length rowShapeEq
  have compactShape := compactHoistRows compact
  have row (i : Nat) (block : ssa.SsaBlock) (read : source.blocks.val[i]? = some block) :
      ∃ kept, rows.val[i]? = some kept ∧ kept.id = block.id ∧ kept.params = block.params ∧
        kept.term = block.term ∧ kept.instrs.val = keepInstructions positions.val i block.instrs.val := by
    obtain ⟨temporary, atTemporary, tmpShape⟩ := row_shape_at rowShapeEq read
    obtain ⟨idEq, paramsEq, termEq, lengthEq⟩ := row_shape_fields tmpShape
    obtain ⟨kept, found, idKept, paramsKept, termKept, instructions⟩ := compactShape.row i temporary atTemporary
    have width := (List.getElem?_eq_some_iff.mp read).1.trans_le rowBound
    have cols := colBound block (List.mem_of_getElem? read)
    refine ⟨kept, found, idKept.trans idEq, paramsKept.trans paramsEq, termKept.trans termEq, ?_⟩
    cases member : bmem body i
    · have absent : ∀ pos ∈ positions.val, pos.1.val ≠ i := by
        intro pos selected atRow
        have actual := inLoop pos selected
        simp only [atRow, member] at actual
        contradiction
      have outside : ¬ bmem body i = true := by simp only [member, Bool.false_eq_true, not_false_eq_true]
      have untouchedCode := instructions.trans (ite_eq_right outside)
      rw [untouchedCode, absent_row_unmodified width cols lengthEq read atTemporary untouched absent]
      symm
      have noRemoval : ∀ index, candidateAt positions.val i index = false := by
        intro index
        apply Bool.eq_false_iff.mpr
        intro tested
        obtain ⟨pos, selected, compatible⟩ := List.any_eq_true.mp tested
        exact absent pos selected (beq_iff_eq.mp (Bool.and_eq_true_iff.mp compatible).1)
      simp [keepInstructions, noRemoval]
    · have filtered := instructions.trans (ite_eq_left member)
      exact filtered.trans (keepInstructions_eq width cols lengthEq read atTemporary untouched)
  obtain ⟨entry, origin⟩ : ∃ entry, source.blocks.val[ph.val]? = some entry :=
    ⟨_, List.getElem?_eq_getElem atPreheader⟩
  obtain ⟨initial, located, _, _, _, _⟩ := row ph.val entry origin
  obtain ⟨widths, _, sameRows, ins, inserted, appendedCode⟩ := append_hoists located appended
  refine ⟨⟨taken.val, takenFrom, widths.trans (compactShape.length.trans markedLength), ?_⟩⟩
  intro i block read
  obtain ⟨kept, found, hid, binds, branches, code⟩ := row i block read
  by_cases here : i = ph.val
  · subst i
    have same : kept = initial := Option.some.inj (found.symm.trans located)
    subst kept
    refine ⟨{ initial with instrs := ins }, inserted, hid, binds, branches, ?_⟩
    simp only [appendedCode, code, ite_true]
  · exact ⟨kept, (sameRows i here).trans found, hid, binds, branches, by simp [here, code]⟩

end BeamcProofs.Opt.FullPassSound.Licm
