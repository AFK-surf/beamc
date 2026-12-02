import BeamcProofs.Opt.FullPassSound.Licm.PreheaderSlots
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Extracted.CoreToFullSsa (slot)

private theorem FreshParameterSlots.id_at {f grown : ssa.SsaFunction}
    {params fresh : alloc.vec.Vec ssa.ValId} (allocated : FreshParameterSlots f grown params fresh)
    (fits : grown.val_types.val.length ≤ 2 ^ 32) {index : Nat} {id : ssa.ValId}
    (found : fresh.val[index]? = some id) :
    id.val = f.val_types.val.length + index := by
  have inParams := (List.getElem?_eq_some_iff.mp found).1
  rw [allocated.width] at inParams
  have sumBound := Nat.add_lt_add_left inParams f.val_types.val.length
  rw [← allocated.typeCount] at sumBound
  rw [allocated.slotIds index id found, Nat.mod_eq_of_lt (sumBound.trans_le fits)]

/-- When the allocated value table fits the production ID representation,
forwarding registers are mutually distinct and disjoint from all old slots. -/
theorem FreshParameterSlots.disjoint {f grown : ssa.SsaFunction}
    {params fresh : alloc.vec.Vec ssa.ValId} (allocated : FreshParameterSlots f grown params fresh)
    (fits : grown.val_types.val.length ≤ 2 ^ 32) (entry : List ssa.ValId) :
    (fresh.val.map (slot entry)).Nodup ∧
    ∀ id, id.val < f.val_types.val.length → slot entry id ∉ fresh.val.map (slot entry) := by
  constructor
  · apply List.Nodup.map (Extracted.CoreToFullSsa.slot_injective entry)
    apply List.nodup_iff_injective_getElem.mpr
    intro i j same
    have first := allocated.id_at fits (List.getElem?_eq_getElem i.isLt)
    have second := allocated.id_at fits (List.getElem?_eq_getElem j.isLt)
    apply Fin.ext
    change fresh.val[i.val] = fresh.val[j.val] at same
    rw [same] at first
    omega
  · intro id old member
    obtain ⟨value, present, encoded⟩ := List.mem_map.mp member
    have same := Extracted.CoreToFullSsa.slot_injective entry encoded
    subst value
    obtain ⟨index, bound, atIndex⟩ := List.mem_iff_getElem.mp present
    have exactID := allocated.id_at fits (List.getElem?_eq_some_iff.mpr ⟨bound, atIndex⟩)
    omega

/-- The temporary arguments of an appended preheader are above the
entire original type-indexed register interval. -/
theorem FreshParameterSlots.physical_range {f grown : ssa.SsaFunction}
    {params fresh : alloc.vec.Vec ssa.ValId} (allocated : FreshParameterSlots f grown params fresh)
    (fits : grown.val_types.val.length ≤ 2 ^ 32) (entry : List ssa.ValId)
    (entryBounded : ∀ id ∈ entry, id.val < f.val_types.val.length)
    {physical : Nat} (forwarded : physical ∈ fresh.val.map (slot entry)) :
    entry.length + f.val_types.val.length ≤ physical := by
  obtain ⟨id, member, address⟩ := List.mem_map.mp forwarded
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
  have raw := allocated.id_at fits atIndex
  cases atEntry : entry.idxOf? id with
  | some position =>
    obtain ⟨bound, present, _⟩ := List.idxOf?_eq_some_iff.mp atEntry
    have belongs := List.getElem_mem bound
    rw [present] at belongs
    have inside := entryBounded id belongs
    omega
  | none =>
    rw [← address, slot, atEntry, raw]
    change entry.length + f.val_types.val.length ≤ entry.length + (f.val_types.val.length + index)
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _

end BeamcProofs.Opt.FullPassSound.Licm
