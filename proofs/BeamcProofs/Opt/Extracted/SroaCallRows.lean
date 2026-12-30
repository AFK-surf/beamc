import BeamcProofs.Opt.Extracted.SroaProjectionRows
import BeamcProofs.Opt.Extracted.RewriteSubst
/-
  The rows of a caller after one call edit.

  A call edit replaces one function of the arena: the caller with fresh
  result values, the call redirected to the worker, the projections of its
  tuple dropped and their uses substituted (`CallEdit.after_set`). Each row
  of the edited caller has the caller's parameters, its terminator with
  substituted uses, and as instructions the caller's other instructions, or
  the redirected call, with substituted uses (`CallEdit.rows`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Functions Instructions)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

/-- The redirected call of a call edit. -/
abbrev CallEdit.newCall (edit : CallEdit before after gi fi wid arity tuple) : ssa.SsaInstr :=
  .CallDirect edit.results (UScalar.cast .U32 wid) edit.args edit.fail

/-- **A call edit replaces only the caller.** -/
theorem CallEdit.after_set (edit : CallEdit before after gi fi wid arity tuple) :
    after.val = before.val.set gi.val edit.updated := by
  refine (congrArg (fun v : Functions => v.val) edit.finish).trans ?_
  rw [alloc.vec.Vec.set_val_eq]
  apply List.ext_getElem?
  intro j
  by_cases atGi : j = gi.val
  · subst atGi
    have inside : gi.val < before.val.length := (List.getElem?_eq_some_iff.mp edit.callerAt).1
    have inside' : gi.val < edit.allocated.val.length := (List.getElem?_eq_some_iff.mp edit.currentAt).1
    rw [List.getElem?_set_self inside, List.getElem?_set_self inside']
  · rw [List.getElem?_set_ne (Ne.symm atGi), List.getElem?_set_ne (Ne.symm atGi), edit.allocations.other j atGi]

/-- The caller with fresh result values. -/
theorem CallEdit.current_shape (edit : CallEdit before after gi fi wid arity tuple) :
    edit.current = { edit.caller with val_types := edit.current.val_types } ∧
      edit.current.val_types.val = edit.caller.val_types.val ++ List.replicate edit.results.val.length .Term ∧
      ∀ (j : Nat) id, edit.results.val[j]? = some id → id.val = (edit.caller.val_types.val.length + j) % 2 ^ 32 := by
  obtain ⟨fn', at', header, types, ids⟩ := edit.allocations.extended edit.caller edit.callerAt
  rw [edit.currentAt] at at'
  cases Option.some.inj at'
  exact ⟨header, types, ids⟩

theorem CallEdit.current_blocks (edit : CallEdit before after gi fi wid arity tuple) :
    edit.current.blocks = edit.caller.blocks := by
  have shape := edit.allocations.blocks gi.val
  rw [edit.currentAt, edit.callerAt] at shape
  exact Option.some.inj shape

theorem CallEdit.updated_shape (edit : CallEdit before after gi fi wid arity tuple) :
    edit.updated = { edit.caller with val_types := edit.current.val_types, blocks := edit.updated.blocks } := by
  obtain ⟨_, header, _, _⟩ := RewriteSubst.apply_subst_rows edit.substitute
  rw [header]
  conv => lhs; rw [edit.current_shape.1]

/-- The rows of the caller with the call redirected. -/
theorem CallEdit.replaced_rows (edit : CallEdit before after gi fi wid arity tuple) {j : Nat} {row : ssa.SsaBlock}
    (at_ : edit.replaced.val[j]? = some row) :
    ∃ original, edit.caller.blocks.val[j]? = some original ∧ row = { original with instrs := row.instrs } ∧
      ∀ x ∈ row.instrs.val, x ∈ original.instrs.val ∨ x = edit.newCall := by
  rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, edit.current_blocks] at at_
  rw [List.getElem?_set] at at_
  split at at_
  · rename_i same
    split at at_
    · cases Option.some.inj at_
      have oldAt := edit.oldAt
      rw [same] at oldAt
      refine ⟨edit.old, oldAt, rfl, fun x member => ?_⟩
      simp only [alloc.vec.Vec.set_val_eq] at member
      rcases List.mem_or_eq_of_mem_set member with old | new
      · exact .inl old
      · exact .inr new
    · cases at_
  · exact ⟨row, at_, rfl, fun x member => .inl member⟩

/-- **The rows of the edited caller.** -/
theorem CallEdit.rows (edit : CallEdit before after gi fi wid arity tuple) {values : ssa.ValId → α}
    (start : TableRespects values edit.substBefore)
    (erased : ∀ dst index value,
      (∃ row ∈ edit.replaced.val, ssa.SsaInstr.TupleGet dst tuple index ∈ row.instrs.val) →
      edit.results.val[index.val]? = some value → values dst = values value) :
    edit.updated.blocks.val.length = edit.caller.blocks.val.length ∧
      TableRespects values edit.substAfter ∧
      ∀ (j : Nat) row, edit.updated.blocks.val[j]? = some row →
        ∃ original, edit.caller.blocks.val[j]? = some original ∧ row.params = original.params ∧
          opt.ir.term_subst_uses original.term edit.aliases = ok row.term ∧
          ∀ x' ∈ row.instrs.val, ∃ x, opt.ir.instr_subst_uses x edit.aliases = ok x' ∧
            (x ∈ original.instrs.val ∨ x = edit.newCall) := by
  obtain ⟨resolution, _, lengths, rewritten⟩ := RewriteSubst.apply_subst_rows edit.substitute
  obtain ⟨filtered, typed⟩ := projection_rows values edit.projectionPass start erased
  have replacedLength : edit.replaced.val.length = edit.caller.blocks.val.length := by
    rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, List.length_set, edit.current_blocks]
  refine ⟨by rw [← lengths]; simp only; rw [filtered.1, replacedLength], typed, fun j row at_ => ?_⟩
  have inside : j < edit.replaced.val.length := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    rw [← lengths] at this
    simp only at this
    rw [filtered.1] at this
    exact this
  obtain ⟨replacedRow, replacedAt⟩ : ∃ r, edit.replaced.val[j]? = some r := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨filteredRow, filteredAt, kept, _⟩ := filtered.2 j replacedRow replacedAt
  obtain ⟨shape, instrs⟩ := kept inside
  obtain ⟨rewrittenRow, rewrittenAt, block⟩ := rewritten j filteredRow filteredAt
  rw [at_] at rewrittenAt
  cases Option.some.inj rewrittenAt
  obtain ⟨original, originalAt, rowShape, members⟩ := edit.replaced_rows replacedAt
  obtain ⟨_, params, instructionRows, term⟩ := block
  refine ⟨original, originalAt, ?_, ?_, ?_⟩
  · rw [params, shape, rowShape]
  · rw [shape, rowShape] at term
    exact term
  · intro x' member
    obtain ⟨index, atIndex⟩ := List.getElem?_of_mem member
    have lengthsEq := instructionRows.1
    have insideF : index < filteredRow.instrs.val.length := by
      rw [lengthsEq]; exact (List.getElem?_eq_some_iff.mp atIndex).1
    obtain ⟨x, xAt⟩ : ∃ x, filteredRow.instrs.val[index]? = some x := ⟨_, List.getElem?_eq_getElem insideF⟩
    obtain ⟨x'', x''At, subst⟩ := instructionRows.2 index x xAt
    rw [atIndex] at x''At
    cases Option.some.inj x''At
    refine ⟨x, subst, ?_⟩
    have inFiltered := List.mem_of_getElem? xAt
    rw [instrs] at inFiltered
    exact members x (List.mem_filter.mp inFiltered).1

end BeamcProofs.Opt.Extracted.Sroa
