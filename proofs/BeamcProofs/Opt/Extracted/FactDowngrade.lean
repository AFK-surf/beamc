import BeamcCore.Opt.Stages
import BeamcProofs.Opt.Extracted.Dce

namespace BeamcProofs.Opt.Extracted.FactDowngrade

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem clear_spec)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (bind_eq_ok)

/-- A mutable lookup into a row changes only that row. -/
theorem other_row {α : Type} {rows : alloc.vec.Vec α} {target : Usize}
    {row replacement : α} {update : α → alloc.vec.Vec α} {other : Nat}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) rows target =
      ok (row, update)) (distinct : target.val ≠ other) :
    (update replacement).val[other]? = rows.val[other]? := by
  obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ read
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne distinct]

private theorem downgrade_values {before : opt.facts.Facts} {target : Usize} {other : Nat}
    {vals rets : alloc.vec.Vec (alloc.vec.Vec witness.ValFact)}
    {exec : alloc.vec.Vec opt.util.BitSet} {accepted : opt.util.BitSet}
    (different : target.val ≠ other)
    (ran : opt.facts.Facts.downgrade_loop0 before target 0#usize = ok (vals, rets, exec, accepted)) :
    vals.val[other]? = before.vals.val[other]? ∧ rets = before.rets ∧
      exec = before.exec ∧ accepted = before.accepted := by
  unfold opt.facts.Facts.downgrade_loop0 at ran
  refine loop_partial _
    (fun state : opt.facts.Facts × Usize => state.1.vals.val[other]? = before.vals.val[other]? ∧
      state.1.rets = before.rets ∧ state.1.exec = before.exec ∧ state.1.accepted = before.accepted)
    (fun result => result.1.val[other]? = before.vals.val[other]? ∧ result.2.1 = before.rets ∧
      result.2.2.1 = before.exec ∧ result.2.2.2 = before.accepted)
    ?_ _ ⟨rfl, rfl, rfl, rfl⟩ _ ran
  rintro ⟨facts, counter⟩ ⟨sameVal, sameRet, sameExec, sameAccepted⟩
  constructor
  · intro result stopped
    simp only [opt.facts.Facts.downgrade_loop0.body] at stopped
    obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨sameVal, sameRet, sameExec, sameAccepted⟩
  · intro next advanced
    simp only [opt.facts.Facts.downgrade_loop0.body] at advanced
    obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
    split at advanced
    · obtain ⟨⟨_, _⟩, row, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact ⟨(other_row row different).trans sameVal, sameRet, sameExec, sameAccepted⟩
    · cases Result.ok_injective advanced

private theorem downgrade_returns {target : Usize} {other : Nat}
    {before after : alloc.vec.Vec (alloc.vec.Vec witness.ValFact)}
    (different : target.val ≠ other)
    (ran : opt.facts.Facts.downgrade_loop1 before target 0#usize = ok after) :
    after.val[other]? = before.val[other]? := by
  unfold opt.facts.Facts.downgrade_loop1 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec (alloc.vec.Vec witness.ValFact) × Usize =>
      state.1.val[other]? = before.val[other]?)
    (fun result => result.val[other]? = before.val[other]?) ?_ _ rfl _ ran
  rintro ⟨rets, counter⟩ prior
  constructor
  · intro result stopped
    simp only [opt.facts.Facts.downgrade_loop1.body] at stopped
    obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact prior
  · intro next advanced
    simp only [opt.facts.Facts.downgrade_loop1.body] at advanced
    obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
    split at advanced
    · obtain ⟨⟨_, _⟩, row, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact (other_row row different).trans prior
    · cases Result.ok_injective advanced

/-- Downgrading a witness changes only the facts of the selected function. -/
theorem downgrade_other {p : ssa.SsaProgram} {before after : opt.facts.Facts} {target : Usize}
    (ran : opt.facts.Facts.downgrade before p target = ok after)
    {other : Nat} (different : target.val ≠ other) :
    before.vals.val[other]? = after.vals.val[other]? ∧
      before.rets.val[other]? = after.rets.val[other]? ∧
      before.exec.val[other]? = after.exec.val[other]? ∧
      bmem before.accepted other = bmem after.accepted other := by
  simp only [opt.facts.Facts.downgrade] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _, _⟩, valRun, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, retRun, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨expanded, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, execRow, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, cleared, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨sameVal, sameRet, sameExec, sameAccepted⟩ := downgrade_values different valRun
  have nextRet := (downgrade_returns different retRun).trans (congrArg (fun rows => rows.val[other]?) sameRet)
  have nextExec := (other_row (replacement := expanded) execRow different).trans
    (congrArg (fun rows => rows.val[other]?) sameExec)
  rw [sameAccepted] at cleared
  obtain ⟨_, actual, bits⟩ := clear_spec before.accepted target
  cases Result.ok_injective (cleared.symm.trans actual)
  exact ⟨sameVal.symm, nextRet.symm, nextExec.symm, by simp [bits, Ne.symm different]⟩

end BeamcProofs.Opt.Extracted.FactDowngrade
