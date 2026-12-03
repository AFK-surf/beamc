import BeamcProofs.Opt.Extracted.SpecretLayout
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.LocalFixpoint

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (open_row read_row)

abbrev FactRow := alloc.vec.Vec witness.ValFact
abbrev FactTable := alloc.vec.Vec FactRow

/-- The checked candidate is committed by the actual pointwise meet loop.
Each iteration writes only the selected function and value slot. -/
inductive Meets (fi : Usize) (candidate : FactRow) (initial : FactTable) :
    Nat → FactTable → Prop where
  | start : Meets fi candidate initial 0 initial
  | append {i : Usize} {before : FactTable} {row : FactRow} {old proposed merged : witness.ValFact} :
      Meets fi candidate initial i.val before →
      before.val[fi.val]? = some row → row.val[i.val]? = some old →
      candidate.val[i.val]? = some proposed → opt.fold.meet old proposed = ok merged →
      Meets fi candidate initial (i.val + 1) (before.set fi (row.set i merged))

theorem meets {fi nv : Usize} {candidate : FactRow} {initial final : FactTable}
    (run : opt.fold.local_fixpoint_loop3 fi initial nv candidate 0#usize = ok final) :
    Meets fi candidate initial nv.val final := by
  unfold opt.fold.local_fixpoint_loop3 at run
  refine loop_partial _ (fun (table, i) => i.val ≤ nv.val ∧ Meets fi candidate initial i.val table)
    (Meets fi candidate initial nv.val) ?_ _ ⟨Nat.zero_le _, .start⟩ _ run
  rintro ⟨table, i⟩ ⟨within, history⟩
  constructor
  · intro result stop
    simp only [opt.fold.local_fixpoint_loop3.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i complete
      cases Result.ok_injective stop
      have same : i.val = nv.val := le_antisymm within (by simpa using complete)
      exact same ▸ history
  · rintro ⟨result, j⟩ next
    simp only [opt.fold.local_fixpoint_loop3.body] at next
    split at next
    · rename_i inside
      obtain ⟨row, rowRead, next⟩ := (bind_eq_ok _ _ _).mp next
      obtain ⟨old, readOld, next⟩ := (bind_eq_ok _ _ _).mp next
      obtain ⟨proposed, readNew, next⟩ := (bind_eq_ok _ _ _).mp next
      obtain ⟨merged, combine, next⟩ := (bind_eq_ok _ _ _).mp next
      obtain ⟨⟨row', put⟩, opened, next⟩ := (bind_eq_ok _ _ _).mp next
      obtain ⟨atRow, rfl⟩ := open_row opened
      have eq := Option.some.inj (atRow.symm.trans (read_row rowRead))
      subst row'
      obtain ⟨⟨_, put⟩, atEntry, next⟩ := (bind_eq_ok _ _ _).mp next
      obtain ⟨_, rfl⟩ := open_row atEntry
      obtain ⟨_, inc, next⟩ := (bind_eq_ok _ _ _).mp next
      cases Result.ok_injective next
      have step := add1_ok _ _ inc
      have bound : i.val < nv.val := inside
      refine ⟨by omega, ?_⟩
      rw [step]
      exact .append history (read_row rowRead) (read_row readOld) (read_row readNew) combine
    · cases Result.ok_injective next

theorem Meets.other_function {fi : Usize} {candidate : FactRow} {before after : FactTable} {n j : Nat}
    (run : Meets fi candidate before n after) (other : j ≠ fi.val) :
    after.val[j]? = before.val[j]? := by
  induction run with
  | start => rfl
  | append _ _ _ _ _ prior =>
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm other)]
    exact prior

end BeamcProofs.Opt.Extracted.LocalFixpoint
