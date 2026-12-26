import BeamcProofs.Spec.FloatFinite
import BeamcProofs.Sim.ApplyFreeWitness

/-!
# `StartsFloatFinite` can hold where a store is read, and does not hold of every world

The runtime of `ApplyFreeWitness.lean`, whose world is one stored term: builtin 1 stores its second argument, every
other request returns what is stored.
-/

namespace BeamcProofs.Sim.FloatFinite

open BeamcProofs.Spec
open BeamcProofs.Sim.ApplyFree.StoreWitness (runtime)

namespace StoreWitness

/-- The double infinity, as a term. -/
def bad : FullVal := .floatBits 0x7FF0000000000000

theorem bad_not : ¬ bad.FloatFinite := by
  intro h
  have := (ff_leaf_float _).mp h
  revert this
  unfold FiniteBits
  decide

/-- The invariant is "what is stored is `FloatFinite`". -/
theorem kept : WorldStoreFloatFinite runtime (·.FloatFinite) where
  builtin w c m f args hw free ha := by
    unfold Runtime.bifStep
    rw [free]
    simp only [runtime, BifRequest.at]
    split
    · exact ⟨.atom 1, ha _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
    · exact ⟨hw, hw⟩
  send w _ _ _ hw _ _ := ⟨fun _ h => (by cases h), hw⟩
  look _ _ _ _ _ h := by cases h
  fetch w _ hw := ⟨fun _ h => (by cases h), fun _ h => (by cases h), hw⟩
  pending _ _ _ h := by cases h

/-- It holds from a clean store and not from every world. -/
theorem starts : StartsFloatFinite runtime .nil := ⟨_, kept, .nil⟩

theorem not_starts_bad : ¬ StartsFloatFinite runtime bad := by
  rintro ⟨ok, h, hw⟩
  exact bad_not (h.builtin bad 0 0 2 [.nil, .nil] hw rfl (by simp)).1

/-- A write and then a read of the float it stored. -/
theorem write_then_read :
    let w := (runtime.bifStep .nil 0 0 1 [.nil, .floatBits 0x3FF8000000000000]).2.1
    (runtime.bifStep w 0 0 2 [.nil, .nil]).1 = .returned (.floatBits 0x3FF8000000000000) := rfl

end StoreWitness

end BeamcProofs.Sim.FloatFinite
