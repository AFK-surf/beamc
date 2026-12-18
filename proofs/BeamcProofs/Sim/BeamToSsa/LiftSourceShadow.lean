import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftBifSearch

/-!
# Deciding `LiftSourceNames.bifShadowed` on concrete names

`bifShadowed` runs the compiler's `resolves_to_bif` on the linked names. For a concrete linkage the
two table searches (`LiftBifSearch.bifSearch`, `directSearch`) decide it in the kernel.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

open Aeneas Aeneas.Std Result

/-- **A name neither BIF table holds is not shadowed** on the source side. -/
theorem bifShadowed_false {link : Frontend.Linkage} {m f a : Nat} {sm sf : String}
    (hm : link.names[m]? = some sm) (hf : link.names[f]? = some sf)
    (hdm : (beamc_core.utf8Bytes sm).length ≤ 4294967295)
    (hdf : (beamc_core.utf8Bytes sf).length ≤ 4294967295) (ha : a < 2 ^ 32)
    (h1 : LiftBifSearch.bifSearch 10 0 559 (Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm))
      (Slice.from (beamc_core.utf8Bytes sf) (LiftBifSearch.len_ok _ hdf)) ⟨BitVec.ofNat 32 a⟩ = false)
    (h2 : LiftBifSearch.directSearch 4 0 14 (Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm))
      (Slice.from (beamc_core.utf8Bytes sf) (LiftBifSearch.len_ok _ hdf)) ⟨BitVec.ofNat 32 a⟩ = false) :
    LiftSourceNames.bifShadowed link m f a = false := by
  have ha' : a < 2 ^ UScalarTy.U32.numBits := by simpa using ha
  have e : UScalar.ofNatCore (ty := .U32) a ha' = ⟨BitVec.ofNat 32 a⟩ :=
    UScalar.eq_of_val_eq (by simp [UScalar.ofNatCore_val_eq, UScalar.val]; omega)
  unfold LiftSourceNames.bifShadowed
  simp only [hm, hf, dif_pos ha', e, LiftBifSearch.deref_ok sm hdm, LiftBifSearch.deref_ok sf hdf, bind_ok,
    LiftBifSearch.resolves_false_of_search h1 h2, Result.match.ok]

end BeamcProofs.Sim.BeamToSsa.LiftSourceShadow
