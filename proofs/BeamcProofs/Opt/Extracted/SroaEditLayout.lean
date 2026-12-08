import BeamcProofs.Opt.Extracted.SroaPosEdit
import BeamcProofs.Opt.Extracted.SroaCallLowering
import BeamcProofs.Opt.FullPassSound.Shared.FunctionEdit
/-
  One call edit as a function edit.

  A call edit keeps every instruction of the caller except the dropped
  projections of the redirected tuple (`CallEdit.keep`). Each edited row is
  the compaction of its caller row under that bitmap, rewritten by the
  edit's substitution (`CallEdit.compacted_row`). So the edit is a
  `FunctionEdit` of the program (`CallEdit.functionEdit`), whose PC layout
  moves every retained caller PC to its edited PC and shifts later functions
  of the module by the dropped count.
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound

section Lists

variable {α : Type}

theorem compact_all (p : α → Bool) (xs : List α) :
    Compaction.compact (fun k => (xs[k]?).all p) xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [Compaction.compact, List.getElem?_cons_succ, ih, List.getElem?_cons_zero, Option.all_some,
      List.filter_cons]

theorem position_all (p : α → Bool) (xs : List α) {k : Nat} (le : k ≤ xs.length) :
    Compaction.position (fun i => (xs[i]?).all p) k = keptBefore p xs k := by
  induction k with
  | zero => simp [Compaction.position, keptBefore]
  | succ k ih =>
    obtain ⟨x, at_⟩ : ∃ x, xs[k]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [Compaction.position_next, ih (by omega), keptBefore_succ p at_, at_]
    simp

end Lists

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

/-- The positions a call edit keeps: all but the dropped projections. -/
def CallEdit.keep (edit : CallEdit before after gi fi wid arity tuple) (row k : Nat) : Bool :=
  match edit.caller.blocks.val[row]? with
  | some original => ((edit.source row original)[k]?).all (KeptBy tuple)
  | none => true

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

theorem CallEdit.keep_at {row : Nat} {original : ssa.SsaBlock} (at_ : edit.caller.blocks.val[row]? = some original) :
    edit.keep row = fun k => ((edit.source row original)[k]?).all (KeptBy tuple) := by
  funext k
  simp [CallEdit.keep, at_]

theorem CallEdit.position_at {row : Nat} {original : ssa.SsaBlock}
    (at_ : edit.caller.blocks.val[row]? = some original) {k : Nat} (within : k ≤ original.instrs.val.length) :
    Compaction.position (edit.keep row) k = keptBefore (KeptBy tuple) (edit.source row original) k := by
  rw [edit.keep_at at_]
  exact position_all _ _ (by rw [edit.source_length]; exact within)

/-- **Each edited row is its caller row, compacted and substituted.** -/
theorem CallEdit.compacted_row {row : Nat} {original : ssa.SsaBlock}
    (at_ : edit.caller.blocks.val[row]? = some original) :
    ∃ next, edit.updated.blocks.val[row]? = some next ∧ next.params = original.params ∧
      opt.ir.term_subst_uses original.term edit.aliases = ok next.term ∧
      next.instrs.val.length = Compaction.position (edit.keep row) original.instrs.val.length ∧
      ∀ (k : Nat) (x : ssa.SsaInstr), (edit.source row original)[k]? = some x → KeptBy tuple x = true →
        ∃ x', next.instrs.val[Compaction.position (edit.keep row) k]? = some x' ∧
          opt.ir.instr_subst_uses x edit.aliases = ok x' := by
  obtain ⟨next, nextAt, _⟩ := edit.updated_row at_
  obtain ⟨original', originalAt', params, term, length, instrs⟩ := edit.row_shape nextAt
  rw [at_] at originalAt'
  cases Option.some.inj originalAt'
  have count := edit.source_length row original
  refine ⟨next, nextAt, params, term, ?_, ?_⟩
  · rw [edit.position_at at_ le_rfl, ← count, keptBefore_length, length]
  · intro k x atX kept
    have inside : k < original.instrs.val.length := by
      rw [← count]; exact (List.getElem?_eq_some_iff.mp atX).1
    rw [edit.position_at at_ inside.le]
    exact instrs _ x (filter_at _ atX kept)

/-- **A call edit is a function edit** of the program it runs in, keeping
every caller position but the dropped projections. -/
def CallEdit.functionEdit (p0 : ssa.SsaProgram) :
    FunctionEdit { p0 with functions := before } { p0 with functions := after } gi where
  original := edit.caller
  updated := edit.updated
  sourceAt := edit.callerAt
  output := by rw [← edit.after_program p0]
  header := by
    have shape := edit.updated_shape
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shape]
  keep := edit.keep
  block_count := edit.updated_rows_length
  row_width := by
    intro row block found
    obtain ⟨next, nextAt, _, _, width, _⟩ := edit.compacted_row found
    exact ⟨next, nextAt, width⟩

end Edit

end BeamcProofs.Opt.Extracted.Sroa
