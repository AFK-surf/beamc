import BeamcProofs.Opt.FullPassSound.Fold.PeepholeProduction
import BeamcProofs.Opt.FullPassSound.Fold.Cloning

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize sidx_ok deref_val add1_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem origin_clone (entry : opt.fold.Origin) :
    opt.fold.Origin.Insts.CoreCloneClone.clone entry = ok entry := by
  cases entry <;>
    simp only [opt.fold.Origin.Insts.CoreCloneClone.clone, ssa.ValId.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneI64.clone, core.clone.impls.CloneU64.clone, lift, bind_ok,
      clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl)]

/-- The extracted lookup clones the stored origin or returns Unknown
for a missing index. -/
theorem peephole_origin_value (origins : Slice opt.fold.Origin) (id : ssa.ValId) :
    opt.fold.origin origins id = ok (origins.val[id.val]?.getD .Unknown) := by
  simp only [opt.fold.origin, lift, bind_ok]
  let index : Usize := UScalar.cast .Usize id
  have indexAt : index.val = id.val := cast_usize id
  change (if index < origins.len then _ else _) = _
  split
  · rename_i inside
    have bounded : index.val < origins.val.length := inside
    have read : Slice.index_usize origins index = ok origins.val[index.val] := by
      unfold Slice.index_usize
      rw [show origins[index]? = origins.val[index.val]? from rfl, List.getElem?_eq_getElem bounded]
    have found : origins.val[id.val]? = some origins.val[index.val] := by
      rw [← indexAt, List.getElem?_eq_getElem bounded]
    rw [read, bind_ok, origin_clone, found]
    rfl
  · rename_i outside
    change ¬ index.val < origins.val.length at outside
    rw [← indexAt, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outside)]
    rfl

theorem peephole_origin_lookup {origins : Slice opt.fold.Origin} {id : ssa.ValId} {entry : opt.fold.Origin}
    (reads : opt.fold.origin origins id = ok entry) :
    entry = origins.val[id.val]?.getD .Unknown :=
  Result.ok_injective (reads.symm.trans (peephole_origin_value origins id))

private theorem origin_resize (origins : alloc.vec.Vec opt.fold.Origin) (count : Usize)
    {updated : alloc.vec.Vec opt.fold.Origin}
    (ran : alloc.vec.Vec.resize opt.fold.Origin.Insts.CoreCloneClone origins count .Unknown = ok updated) :
    updated.val = origins.val.resize count.val .Unknown := by
  have spec := alloc.vec.Vec.resize_spec opt.fold.Origin.Insts.CoreCloneClone origins count .Unknown rfl
  rw [ran] at spec
  exact (WP.spec_ok updated).mp spec

private theorem default_origin_after_resize (values : List opt.fold.Origin) (count id : Nat)
    (grows : values.length ≤ count) :
    (values.resize count .Unknown)[id]?.getD .Unknown = values[id]?.getD .Unknown := by
  have resized : values.resize count .Unknown =
      values ++ List.replicate (count - values.length) .Unknown := by
    simp [List.resize, List.take_of_length_le grows]
  rw [resized]
  by_cases present : id < values.length
  · rw [List.getElem?_append_left present]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt present),
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt present), List.getElem?_replicate]
    split <;> rfl

/-- The production origin update changes exactly one slot, even when the
table grows to make room for a newly allocated integer slot. -/
theorem peephole_origin_set {origins updated : alloc.vec.Vec opt.fold.Origin}
    {id : ssa.ValId} {entry : opt.fold.Origin}
    (ran : opt.fold.set_origin origins id entry = ok updated) :
    ∀ slot, updated.val[slot]?.getD .Unknown =
      if slot = id.val then entry else origins.val[slot]?.getD .Unknown := by
  simp only [opt.fold.set_origin, lift, bind_ok] at ran
  rw [bind_eq_ok] at ran
  obtain ⟨extended, extendedAt, ran⟩ := ran
  rw [bind_eq_ok] at ran
  obtain ⟨⟨old, update⟩, lookup, ran⟩ := ran
  obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ lookup
  cases Result.ok_injective ran
  intro slot
  rw [alloc.vec.Vec.set_val_eq, cast_usize]
  by_cases same : slot = id.val
  · subst slot
    rw [cast_usize] at inside
    rw [List.getElem?_set_self inside, ite_eq_left rfl]
    rfl
  · rw [List.getElem?_set_ne (Ne.symm same), ite_eq_right same]
    split at extendedAt
    · rename_i needsSpace
      rw [bind_eq_ok] at extendedAt
      obtain ⟨count, increment, resized⟩ := extendedAt
      have grows : origins.val.length ≤ count.val := by
        change origins.val.length ≤ (UScalar.cast .Usize id).val at needsSpace
        rw [add1_ok _ _ increment]
        omega
      rw [origin_resize _ _ resized, default_origin_after_resize _ _ _ grows]
    · obtain rfl := Result.ok_injective extendedAt
      rfl

theorem PeepholeExecution.initial_origin_unknown {input output fi initial final}
    (run : PeepholeExecution input output fi initial final) (id : Nat) :
    run.initialState.origins.val[id]?.getD .Unknown = .Unknown := by
  rw [origin_resize _ _ run.originTable, default_origin_after_resize]
  · rfl
  · exact Nat.zero_le _

end BeamcProofs.Opt.FullPassSound.Fold
