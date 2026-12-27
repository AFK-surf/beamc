import BeamcProofs.Sim.BeamToSsa.LiftBifSearch
import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-!
# The lift hop's witness: which of its names are builtins

The two imports of `rt.beam` resolve to builtins, and none of its exports has a builtin's name.
-/

namespace BeamcProofs.Top.Rt.Bifs

open Aeneas Aeneas.Std Result BeamcCore.Lift
open BeamcProofs.Sim.BeamToSsa.LiftBifSearch (len_ok resolves_of_search resolves_false_of_search)

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

/-- The names `erlang:get_module_info/1,2`, on the bytes. -/
def isModuleInfo (m f : List U8) (a : U32) : Bool :=
  m.map (·.val) == [101, 114, 108, 97, 110, 103] &&
  f.map (·.val) == [103, 101, 116, 95, 109, 111, 100, 117, 108, 101, 95, 105, 110, 102, 111] &&
  (a.val == 1 || a.val == 2)

theorem bytes_ext {l l' : List U8} (h : l.map (·.val) = l'.map (·.val)) : l = l' :=
  List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) h

/-- The module's own exports: `rt:f/1`, `rt:module_info/0,1`. -/
def isOwn (m f : List U8) (a : U32) : Bool :=
  m.map (·.val) == [114, 116] &&
  ((f.map (·.val) == [102] && a.val == 1) ||
    (f.map (·.val) == [109, 111, 100, 117, 108, 101, 95, 105, 110, 102, 111] && (a.val == 0 || a.val == 1)))

/-- `resolves_to_bif` on those names, without evaluating the builtin table under `cbv`: the kernel searches it once per
name. -/
theorem resolves_rt (m f : Str) (a : U32) :
    ssa.bifs.resolves_to_bif m f a =
      if isModuleInfo m.val f.val a = true then ok true
      else if isOwn m.val f.val a = true then ok false else ssa.bifs.resolves_to_bif m f a := by
  split
  · rename_i h
    simp only [isModuleInfo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, hf⟩, ha⟩ := h
    have em : m = Slice.from [101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8] (len_ok _ (by decide)) :=
      Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hm.trans (by decide)))
    have ef : f = Slice.from [103#u8, 101#u8, 116#u8, 95#u8, 109#u8, 111#u8, 100#u8, 117#u8, 108#u8, 101#u8, 95#u8,
        105#u8, 110#u8, 102#u8, 111#u8] (len_ok _ (by decide)) :=
      Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hf.trans (by decide)))
    rw [em, ef]
    rcases ha with ha | ha
    · rw [show a = 1#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
      exact resolves_of_search (by decide +kernel)
    · rw [show a = 2#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
      exact resolves_of_search (by decide +kernel)
  split
  · rename_i h
    simp only [isOwn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hm, rest⟩ := h
    have em : m = Slice.from [114#u8, 116#u8] (len_ok _ (by decide)) :=
      Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hm.trans (by decide)))
    rw [em]
    rcases rest with ⟨hf, ha⟩ | ⟨hf, ha⟩
    · have ef : f = Slice.from [102#u8] (len_ok _ (by decide)) :=
        Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hf.trans (by decide)))
      rw [ef, show a = 1#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
      exact resolves_false_of_search (by decide +kernel) (by decide +kernel)
    · have ef : f = Slice.from [109#u8, 111#u8, 100#u8, 117#u8, 108#u8, 101#u8, 95#u8, 105#u8, 110#u8, 102#u8, 111#u8]
          (len_ok _ (by decide)) :=
        Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hf.trans (by decide)))
      rw [ef]
      rcases ha with ha | ha
      · rw [show a = 0#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
        exact resolves_false_of_search (by decide +kernel) (by decide +kernel)
      · rw [show a = 1#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
        exact resolves_false_of_search (by decide +kernel) (by decide +kernel)
  · rfl

attribute [scoped cbv_opaque] ssa.bifs.resolves_to_bif
attribute [scoped cbv_eval] resolves_rt

end BeamcProofs.Top.Rt.Bifs
