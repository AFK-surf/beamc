import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok add1_ok vidx_ok)

/-- The returned fact for a direct call's kth destination is the actual
callee's kth return fact, defaulting to Any for missing rows and entries. -/
def directReturnFact (rets : Slice (alloc.vec.Vec witness.ValFact)) (callee index : Nat) : witness.ValFact :=
  ((rets.val[callee]? >>= fun row => row.val[index]?).getD .Any)

private theorem directs_append {destinations : alloc.vec.Vec ssa.ValId}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {callee index next : Usize}
    {before after : alloc.vec.Vec witness.ValFact}
    (run : opt.facts.transfer_loop0.body destinations rets callee before index = ok (.cont (after, next))) :
    next.val = index.val + 1 ∧ after.val = before.val ++ [directReturnFact rets callee.val index.val] := by
  simp only [opt.facts.transfer_loop0.body] at run
  split at run
  swap
  · cases Result.ok_injective run
  rw [bind_eq_ok] at run
  obtain ⟨out, actual, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨advance, counting, run⟩ := run
  cases Result.ok_injective run
  refine ⟨add1_ok _ _ counting, ?_⟩
  split at actual
  · rename_i existsRow
    change callee.val < rets.val.length at existsRow
    rw [bind_eq_ok] at actual
    obtain ⟨row, read, actual⟩ := actual
    have spec := Slice.index_usize_spec rets callee existsRow
    rw [read, WP.spec_ok] at spec
    have located : rets.val[callee.val]? = some row := by
      rw [List.getElem?_eq_getElem existsRow, ← spec]
    unfold directReturnFact
    rw [located]
    change after.val = before.val ++ [row.val[index.val]?.getD .Any]
    split at actual
    · rw [bind_eq_ok] at actual
      obtain ⟨fact, learned, actual⟩ := actual
      obtain ⟨within, value⟩ := vidx_ok _ _ _ learned
      rw [List.getElem?_eq_getElem within, ← value, Option.getD_some]
      exact push_ok _ _ _ actual
    · rename_i absent
      change ¬ index.val < row.val.length at absent
      rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt absent), Option.getD_none]
      exact push_ok _ _ _ actual
  · rename_i absent
    change ¬ callee.val < rets.val.length at absent
    unfold directReturnFact
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt absent)]
    exact push_ok _ _ _ actual

/-- The exact production direct-call loop aligns each returned fact with its
original destination index and introduces no other facts. -/
theorem direct_return_facts {destinations : alloc.vec.Vec ssa.ValId}
    {rets : Slice (alloc.vec.Vec witness.ValFact)} {callee : Usize}
    {out : alloc.vec.Vec witness.ValFact}
    (run : opt.facts.transfer_loop0 destinations rets (alloc.vec.Vec.new witness.ValFact) callee 0#usize =
      ok out) :
    ∀ {slot : Nat} {fact : witness.ValFact},
      out.val[slot]? = some fact → fact = directReturnFact rets callee.val slot := by
  let known (results : alloc.vec.Vec witness.ValFact) :=
    ∀ (slot : Nat) (fact : witness.ValFact), results.val[slot]? = some fact → fact = directReturnFact rets callee.val slot
  intro slot fact present
  unfold opt.facts.transfer_loop0 at run
  have final : known out := by
    refine Extracted.loop_partial _
      (fun (state : alloc.vec.Vec witness.ValFact × Usize) => state.1.val.length = state.2.val ∧ known state.1)
      known ?_ _ ?_ _ run
    swap
    · exact ⟨rfl, by intro slot fact present; simp at present⟩
    rintro ⟨before, index⟩ ⟨count, valid⟩
    constructor
    · intro after done
      change opt.facts.transfer_loop0.body destinations rets callee before index = ok (.done after) at done
      simp only [opt.facts.transfer_loop0.body] at done
      split at done
      · simp [bind_eq_ok] at done
      · cases Result.ok_injective done
        exact valid
    · rintro ⟨after, next⟩ step
      have actual : opt.facts.transfer_loop0.body destinations rets callee before index = ok (.cont (after, next)) := step
      obtain ⟨advance, appended⟩ := directs_append actual
      refine ⟨?_, ?_⟩
      · rw [appended, List.length_append, count, advance]
        rfl
      · intro slot fact present
        rw [appended, List.getElem?_append, count] at present
        split at present
        · exact valid slot fact present
        · rename_i enough
          cases difference : slot - index.val with
          | zero =>
            change ¬ slot < index.val at enough
            have same : slot = index.val := by omega
            simp only [difference, List.getElem?_cons_zero, Option.some.injEq] at present
            exact present.symm.trans (congrArg (directReturnFact rets callee.val) same.symm)
          | succ offset => simp [difference] at present
  exact final slot fact present

end BeamcProofs.Opt.FullPassSound.Fold
