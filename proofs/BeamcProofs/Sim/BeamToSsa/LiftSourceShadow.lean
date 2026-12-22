import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftBifSearch
import BeamcProofs.Sim.BeamToSsa.LiftExportShadowed
import BeamcProofs.Ssa.VerifyCommon

/-!
# Deciding `LiftSourceNames.bifShadowed` on concrete names

`bifShadowed` runs the lifter's `export_shadowed` on the linked names. For a concrete linkage the
two table searches (`LiftBifSearch.bifSearch`, `directSearch`) decide its `resolves_to_bif` half in
the kernel; its `is_override_shadowed` half needs only that the module is none of
`is_shadow_module`'s (`erlang`, `prim_tty`, `code`, `init`, `counters`), and its certified-mode
half (`export_shadowed_mode`) that it is neither `prim_inet` nor `code`.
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
      (Slice.from (beamc_core.utf8Bytes sf) (LiftBifSearch.len_ok _ hdf)) ⟨BitVec.ofNat 32 a⟩ = false)
    (h3 : ((Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm)).val ==
      (toStr "erlang").val) = false := by decide +kernel)
    (h4 : ((Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm)).val ==
      (toStr "prim_tty").val) = false := by decide +kernel)
    (h5 : ((Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm)).val ==
      (toStr "code").val) = false := by decide +kernel)
    (h6 : ((Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm)).val ==
      (toStr "init").val) = false := by decide +kernel)
    (h7 : ((Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm)).val ==
      (toStr "counters").val) = false := by decide +kernel)
    (h8 : ((Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm)).val ==
      (toStr "prim_inet").val) = false := by decide +kernel) :
    LiftSourceNames.bifShadowed link m f a = false := by
  have ha' : a < 2 ^ UScalarTy.U32.numBits := by simpa using ha
  have e : UScalar.ofNatCore (ty := .U32) a ha' = ⟨BitVec.ofNat 32 a⟩ :=
    UScalar.eq_of_val_eq (by
      rw [UScalar.ofNatCore_val_eq]
      show a = (BitVec.ofNat 32 a).toNat
      rw [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt ha).symm)
  unfold LiftSourceNames.bifShadowed
  simp only [hm, hf, dif_pos ha', e]
  split
  · rename_i b hr
    have hx := Result.match.isOk.mp hr
    obtain ⟨dm, hdm', hx⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hx
    obtain ⟨df, hdf', hx⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hx
    rw [LiftBifSearch.deref_ok sm hdm] at hdm'
    rw [LiftBifSearch.deref_ok sf hdf] at hdf'
    cases Result.ok_injective hdm'
    cases Result.ok_injective hdf'
    have notOverride : BeamcCore.Lift.abi_names.is_override_shadowed
        (Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm))
        (Slice.from (beamc_core.utf8Bytes sf) (LiftBifSearch.len_ok _ hdf)) ⟨BitVec.ofNat 32 a⟩ =
        ok false := by
      unfold BeamcCore.Lift.abi_names.is_override_shadowed BeamcCore.Lift.abi_names.is_shadow_module
      simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]
    have notCertified : BeamcCore.Lift.abi_names.is_certified_shadowed
        (Slice.from (beamc_core.utf8Bytes sm) (LiftBifSearch.len_ok _ hdm))
        (Slice.from (beamc_core.utf8Bytes sf) (LiftBifSearch.len_ok _ hdf)) ⟨BitVec.ofNat 32 a⟩ =
        ok false := by
      unfold BeamcCore.Lift.abi_names.is_certified_shadowed
        BeamcCore.Lift.abi_names.is_certified_shadow_module
      simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, h5, h8, Bool.false_eq_true, ↓reduceIte]
    unfold BeamcCore.Lift.ssa.bifs.export_shadowed_mode BeamcCore.Lift.ssa.bifs.export_shadowed at hx
    rw [notOverride, bind_ok] at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx
    rw [LiftBifSearch.resolves_false_of_search h1 h2, bind_ok] at hx
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, notCertified, ite_self] at hx
    exact (Result.ok_injective hx).symm
  · rfl

open LiftGuard BeamcCore.Opt in
/-- **The export of a one-module projection at a name that is not shadowed** is the module's own
source export (`project_module_at` with `bifShadowed = false`). -/
theorem exports_single {link : Frontend.Linkage} {plan : LiftSourceNames.Plan}
    {literals : Nat → List (Option Spec.FullVal)} {raw : SourceProgram}
    {names : LiftSourceNames.ModuleNames} {m : beamc_core.beam.BeamModule}
    {mc : ssa.program.ModCtx} {source : SourceProgram} {mod f a : Nat}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names))
    (moduleAt : plan.prog.modules.val[0]? = some m)
    (contextAt : plan.ctx.mods.val[0]? = some mc)
    (atomEq : mc.mod_atom.val = mod)
    (named : Frontend.atomId link m 0 = some mod)
    (sourceProjected : projectSource link m (literals 0) = some source)
    (forward : ((LiftIndirect.closureNames m mc).map Prod.fst).Nodup)
    (backward : ((LiftIndirect.closureNames m mc).map Prod.snd).Nodup)
    (notShadowed : LiftSourceNames.bifShadowed link mod f a = false) :
    raw.tables.exports mod f a = source.tables.exports mod f a := by
  subst atomEq
  obtain ⟨_, exports, _⟩ := LiftSourceNames.project_module_at projected moduleAt contextAt named
    sourceProjected forward backward
  rw [exports f a, notShadowed]
  exact if_neg Bool.false_ne_true

end BeamcProofs.Sim.BeamToSsa.LiftSourceShadow
