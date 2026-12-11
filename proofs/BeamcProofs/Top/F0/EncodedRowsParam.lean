/-
F0 closure table, row 17 (`encodedRows`), in the form of the field (rule R15): the theorems
`f0_encodedRows` / `f0_encodedRows_a64` conclude exactly the type of the `encodedRows` parameter of
`f0_end_to_end` (`Top/F0/EndToEnd.lean`), with `retAddr := retAddrF0` and `retained := retainedF0`
(the `[W]` witnesses of `BackendParts`), from `fnsPipeline` (the parameter's own type) and
`img = Image.ofCompiled tablesF0`.

`retAddrF0 f` is the encode validator's walk of the function `f` (`returnsF0`, by its index in
`stF0.low`, found by its `FuncId`; the F0 ids are distinct, `idxF0_get`); the per-index instance
is `F0.EncodedRows.f0_encodedRows`.
-/
import BeamcProofs.Top.F0.EncodedRows

namespace BeamcProofs.Top.F0.EncodedRowsParam

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt BeamcCore.Mach BeamcProofs.Sim BeamcProofs.Sim.SsaToMach
open BeamcProofs.Top BeamcProofs.Top.F0.RunData BeamcProofs.Top.F0.CompiledData
open BeamcProofs.Top.F0.EncodedRows

/-- The index of `f` among the functions of `stF0.low`, by `FuncId`. -/
def idxF0 (f : ssa.SsaFunction) : Nat :=
  (stF0.low.functions.val.map (·.ssa.id.val)).idxOf f.id.val

/-- The F0 ids are distinct: each function of `stF0.low` is found at its own index. -/
theorem idxF0_get : ∀ i (hi : i < stF0.low.functions.val.length),
    idxF0 stF0.low.functions.val[i].ssa = i := by
  decide

/-- `retAddr` on F0, x86-64: the walk's return addresses of `f` (`noRow`: none). -/
def retAddrF0 (f : ssa.SsaFunction) : Nat → Option Nat := ret (returnsF0.getD (idxF0 f) [])

/-- `retained` on F0, x86-64: a safepoint is retained exactly when it has a return address. -/
def retainedF0 (f : ssa.SsaFunction) (j : Nat) : Bool := (retAddrF0 f j).isSome

/-- `retAddr` on F0, AArch64. -/
def retAddrF0A64 (f : ssa.SsaFunction) : Nat → Option Nat := ret (returnsF0A64.getD (idxF0 f) [])

/-- `retained` on F0, AArch64. -/
def retainedF0A64 (f : ssa.SsaFunction) (j : Nat) : Bool := (retAddrF0A64 f j).isSome

/-- **Row 17, the field** (x86-64): the type of `f0_end_to_end`'s `encodedRows` with
`retAddr := retAddrF0`, `retained := retainedF0`. -/
theorem f0_encodedRows {img : Image} {fns : ssa.SsaFunction → Option FunctionMaps}
    (hImg : img = Image.ofCompiled tablesF0)
    (fnsPipeline : ∀ f fm, fns f = some fm → ∃ i : Nat, ∃ g : mach.PhysMachFunction,
      stF0.low.functions.val[i]? = some fm.low ∧ fm.low.ssa = f ∧ stF0.mach.functions.val[i]? = some g ∧
      fm.maps = g.safepoints ∧ fm.frame = g.frame_size) :
    ∀ f fm, fns f = some fm →
      SsaToMach.P_B2 img.stackMap (retAddrF0 f) (retainedF0 f) fm.maps.val fm.frame.val := by
  intro f fm hf
  obtain ⟨i, g, hl, hs, hg, hm, hfr⟩ := fnsPipeline f fm hf
  obtain ⟨hli, hlv⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨hi, hgv⟩ := List.getElem?_eq_some_iff.mp hg
  have hidx : idxF0 f = i := by rw [← hs, ← hlv]; exact idxF0_get i hli
  subst hImg
  have h := BeamcProofs.Top.F0.EncodedRows.f0_encodedRows i hi
  rw [hgv] at h
  rw [hm, hfr]
  unfold retainedF0 retAddrF0
  rw [hidx]
  exact h

/-- **Row 17, the field** (AArch64), on `stF0A64` (whose `low` is `stF0.low`, `stF0A64_low`). -/
theorem f0_encodedRows_a64 {img : Image} {fns : ssa.SsaFunction → Option FunctionMaps}
    (hImg : img = Image.ofCompiled tablesF0A64)
    (fnsPipeline : ∀ f fm, fns f = some fm → ∃ i : Nat, ∃ g : mach.PhysMachFunction,
      stF0A64.low.functions.val[i]? = some fm.low ∧ fm.low.ssa = f ∧
      stF0A64.mach.functions.val[i]? = some g ∧
      fm.maps = g.safepoints ∧ fm.frame = g.frame_size) :
    ∀ f fm, fns f = some fm →
      SsaToMach.P_B2 img.stackMap (retAddrF0A64 f) (retainedF0A64 f) fm.maps.val fm.frame.val := by
  intro f fm hf
  obtain ⟨i, g, hl, hs, hg, hm, hfr⟩ := fnsPipeline f fm hf
  rw [stF0A64_low] at hl
  obtain ⟨hli, hlv⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨hi, hgv⟩ := List.getElem?_eq_some_iff.mp hg
  have hidx : idxF0 f = i := by rw [← hs, ← hlv]; exact idxF0_get i hli
  subst hImg
  have h := BeamcProofs.Top.F0.EncodedRows.f0_encodedRows_a64 i hi
  rw [hgv] at h
  rw [hm, hfr]
  unfold retainedF0A64 retAddrF0A64
  rw [hidx]
  exact h

end BeamcProofs.Top.F0.EncodedRowsParam
