import BeamcCore.Lift.Funs
import BeamcProofs.Ssa.VerifyCommon

/-!
# The lifter's shadowed names (`ssa::bifs::export_shadowed`)

`export_shadowed` is `is_override_shadowed ∨ resolves_to_bif`; `is_override_shadowed` (the three
closed-world overrides `erlang:garbage_collect/1,2`, `erlang:hibernate/0`, `abi_names::OVERRIDE_SHADOWED`)
reads `is_closed_world_override` (once the module is `erlang`), so every shadowed name is BIF first to beamrt
(`bifFirst_of_export_shadowed`, `ssa::bifs::bif_first`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftExportShadowed

open Aeneas Aeneas.Std Result
open BeamcProofs.Ssa (bind_eq_ok)

/-- A `Result Bool` that is `ok`. -/
def IsBool (r : Result Bool) : Prop := r = ok true ∨ r = ok false

theorem isBool_true : IsBool (ok true) := .inl rfl

theorem isBool_false : IsBool (ok false) := .inr rfl

theorem isBool_ite {c : Prop} [Decidable c] {x y : Result Bool} (hx : IsBool x) (hy : IsBool y) :
    IsBool (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx
  · rw [if_neg h]; exact hy

theorem exists_of_isBool {r : Result Bool} (h : IsBool r) : ∃ b, r = ok b := by
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- `is_closed_world_override` answers on every name (a chain of string comparisons). -/
theorem override_total (m f : Str) (a : U32) :
    ∃ b, BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok b := by
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.is_closed_world_override
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  repeat' first
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite
    | (unfold IsBool; split <;> simp)

/-- `is_override_shadowed` answers on every name. -/
theorem override_shadowed_total (m f : Str) (a : U32) :
    ∃ b, BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok b := by
  obtain ⟨c, hc⟩ := override_total m f a
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.is_override_shadowed
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rw [hc, bind_ok]
  repeat' first
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite
    | (unfold IsBool; split <;> simp)

/-- **The three shadowed overrides are closed-world overrides**: `is_override_shadowed` reads
`is_closed_world_override` (after comparing the module with `erlang`). -/
theorem override_of_override_shadowed {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok true) :
    BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok true := by
  unfold BeamcCore.Lift.abi_names.is_override_shadowed at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
  · simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
    · exact hb1

/-- An `is_override_shadowed` name is shadowed (`export_shadowed`). -/
theorem export_shadowed_of_override {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok true := by
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed
  rw [h, bind_ok]
  rfl

/-- A BIF-first name (`resolves_to_bif`) is shadowed (`export_shadowed`). -/
theorem export_shadowed_of_resolves {m f : Str} {a : U32}
    (h : BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok true := by
  obtain ⟨c, hc⟩ := override_shadowed_total m f a
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed
  rw [hc, bind_ok]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h
  · rfl

/-- **A shadowed name is BIF first by the compiler's predicate** (`ssa::bifs::bif_first`):
`resolves_to_bif` or a closed-world override. This is a statement about the compiler's tables only;
that beamrt resolves these names BIF first is the tests' half (`beamrt`
`override_shadowed_never_fall_back`, `R-RT-BIFTABLE`). -/
theorem bifFirst_of_export_shadowed {m f : Str} {a : U32}
    (h : BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a = ok true ∨
      BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok true := by
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inl h
  · exact .inr (override_of_override_shadowed hb)

/-- A closed-world override `override_unshadowed` rejects is `is_override_shadowed`. -/
theorem override_shadowed_of_unshadowed_false {m f : Str} {a : U32}
    (hu : BeamcCore.Lift.ssa.program.override_unshadowed m f a = ok false)
    (hc : BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok true) :
    BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok true := by
  unfold BeamcCore.Lift.ssa.program.override_unshadowed at hu
  rw [hc, bind_ok] at hu
  simp only [↓reduceIte] at hu
  obtain ⟨b, hb, hu⟩ := (bind_eq_ok _ _ _).mp hu
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu
    cases Result.ok_injective hu
  · exact hb

end BeamcProofs.Sim.BeamToSsa.LiftExportShadowed
