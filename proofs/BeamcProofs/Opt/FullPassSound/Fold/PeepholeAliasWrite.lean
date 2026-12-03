import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliases

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Gvn (replacementId)

private theorem replacement_after_identity_push {table next : alloc.vec.Vec ssa.ValId}
    {id identity : ssa.ValId} (self : identity.val = table.val.length)
    (added : next.val = table.val ++ [identity]) :
    replacementId next.slice id = replacementId table.slice id := by
  change (next.val[id.val]?).getD id = (table.val[id.val]?).getD id
  rw [added, List.getElem?_append]
  split
  · rfl
  · rename_i outside
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outside)]
    by_cases atNew : id.val = table.val.length
    · have equal : identity = id := UScalar.eq_of_val_eq (self.trans atNew.symm)
      simp [atNew, equal]
    · have past : id.val - table.val.length ≠ 0 := by omega
      rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]

private theorem peephole_pad_identity {initial final : alloc.vec.Vec ssa.ValId}
    (destination : ssa.ValId)
    (padded : opt.fold.subst_set_loop initial (UScalar.cast .Usize destination) initial.len = ok final) :
    ∀ id, replacementId final.slice id = replacementId initial.slice id := by
  unfold opt.fold.subst_set_loop at padded
  refine Extracted.loop_partial _ (fun (table, cursor) => table.val.length = cursor.val ∧
      ∀ id, replacementId table.slice id = replacementId initial.slice id)
    (fun table => ∀ id, replacementId table.slice id = replacementId initial.slice id)
    ?_ _ ⟨rfl, fun _ => rfl⟩ _ padded
  rintro ⟨table, cursor⟩ ⟨lengthAt, kept⟩
  constructor
  · intro result finished
    simp only [opt.fold.subst_set_loop.body] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · cases Result.ok_injective finished
      exact kept
  · rintro ⟨result, next⟩ step
    simp only [opt.fold.subst_set_loop.body, lift, bind_ok] at step
    split at step
    swap
    · cases Result.ok_injective step
    rename_i working
    have fits : cursor.val < 2 ^ 32 := by
      change cursor.val ≤ (UScalar.cast .Usize destination).val at working
      rw [cast_usize] at working
      have bounded : destination.val < 2 ^ 32 := by scalar_tac
      exact working.trans_lt bounded
    rw [bind_eq_ok] at step
    obtain ⟨stored, appended, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨advanced, counted, step⟩ := step
    cases Result.ok_injective step
    have contents := push_ok _ _ _ appended
    have index : (UScalar.cast .U32 cursor).val = table.val.length := by
      rw [lengthAt]
      scalar_tac
    refine ⟨?_, fun id => (replacement_after_identity_push index contents (id := id)).trans (kept id)⟩
    rw [contents, List.length_append, lengthAt, add1_ok _ _ counted]
    rfl

/-- The actual substitution update changes only its destination. The
identity padding path preserves the meaning of every other slot. -/
theorem peephole_alias_write {before after : alloc.vec.Vec ssa.ValId} {destination representative : ssa.ValId}
    (write : opt.fold.subst_set before destination representative = ok after) :
    replacementId after.slice destination = representative ∧
      ∀ id, id ≠ destination → replacementId after.slice id = replacementId before.slice id := by
  simp only [opt.fold.subst_set, lift, bind_ok] at write
  have finish {table : alloc.vec.Vec ssa.ValId}
      (keep : ∀ id, replacementId table.slice id = replacementId before.slice id)
      (commit : (do
        let (_, restore) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
          table (UScalar.cast .Usize destination)
        ok (restore representative)) = ok after) :
      replacementId after.slice destination = representative ∧
        ∀ id, id ≠ destination → replacementId after.slice id = replacementId before.slice id := by
    rw [bind_eq_ok] at commit
    obtain ⟨⟨old, restore⟩, atSlot, commit⟩ := commit
    obtain ⟨within, _, rfl⟩ := vidx_mut_ok _ _ _ _ atSlot
    change (UScalar.cast .Usize destination).val < table.val.length at within
    rw [cast_usize] at within
    cases Result.ok_injective commit
    constructor
    · change ((table.set (UScalar.cast .Usize destination) representative).val[destination.val]?).getD
        destination = representative
      rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_self within]
      rfl
    · intro id different
      have elsewhere : id.val ≠ destination.val := fun eq => different (UScalar.eq_of_val_eq eq)
      change ((table.set (UScalar.cast .Usize destination) representative).val[id.val]?).getD id = _
      rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne (Ne.symm elsewhere)]
      exact keep id
  split at write
  · rw [bind_eq_ok] at write
    obtain ⟨table, padded, writes⟩ := write
    exact finish (peephole_pad_identity destination padded) writes
  · exact finish (fun _ => rfl) write

end BeamcProofs.Opt.FullPassSound.Fold
