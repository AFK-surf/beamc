/-
`Image.ofProgram` (`Top/Pipeline.lean`), how the proofs read a compiled program, in a form that runs.

It picks the export table and the local fun table with `Classical.choose`, so it cannot run itself.
`image` is the same reading with the two lookups run, and `image_eq` proves that it is
`Image.ofProgram`. `DiffFuzzMain/ImageRunner.lean` runs it (`U-ENCODE-ENDS`, `META-EXTRACT-ENCODE`). Not
imported by the top theorems; built with `BeamcProofsExtra`.
-/
import BeamcProofs.Top.Pipeline

open Aeneas Aeneas.Std Aeneas.Std.Result
open BeamcProofs.Top

namespace BeamcProofs.DiffFuzz.ImageRun

abbrev Program := BeamcCore.Verify.encode.CompiledProgram

/-- `k` at the bounds of the export table in `.rodata` (`meta::table`). -/
def atExportTable {β : Type} (out : Program) (k : Std.Usize × Std.Usize → Option β) : Option β :=
  match (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE).match with
  | .ok (.Ok ab) => k ab
  | _ => none

/-- The tables of `out` with the export rows `exports`. -/
def tablesWith (out : Program) (exports : Option (List (Nat × Nat × Nat × Nat))) : CompiledTables where
  text := out.text.val
  stackMaps := out.stack_maps.val
  redsSites := some (out.reds_sites.val.map fun s => (s.1.val, s.2.val))
  exports := exports
  atoms := some out.atom_table.val
  relocs := out.relocs.val
  funcs := out.funcs.val.map fun f => (f.xentry.val, f.mod_atom.val, f.arity.val)
  xret := (out.symbols.val.find? fun s =>
    s.name == "beamc_xret" && (match s.section with | .Text => true | _ => false)).map (·.offset.val)
  dataSyms S := (out.symbols.val.find? fun s =>
    s.name == S && Image.isDataSym S && (match s.section with | .Text => false | _ => true)).map
      fun s => (Image.secIdx s.section, s.offset.val)

def exportsAt (out : Program) (ab : Std.Usize × Std.Usize) : Option (List (Nat × Nat × Nat × Nat)) :=
  exportRows ((out.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val))

def tables (out : Program) : CompiledTables := tablesWith out (atExportTable out (exportsAt out))

theorem tables_eq (out : Program) : tables out = CompiledTables.ofProgram out := by
  refine congrArg (tablesWith out)
    (show atExportTable out (exportsAt out) = (CompiledTables.ofProgram out).exports from ?_)
  unfold atExportTable CompiledTables.ofProgram
  dsimp only
  by_cases h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab)
  · rw [dif_pos h]
    have hr : (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE).match =
        .ok (.Ok h.choose) := Result.match.isOk.mpr h.choose_spec
    rw [hr]
    rfl
  · rw [dif_neg h]
    split
    · next a hr => exact absurd ⟨a, Result.match.isOk.mp hr⟩ h
    · rfl

/-- `tailIndexedRowsOf`, runnable. -/
def tailRows (t : List Std.U8) (lf : Bool) : Option (List ((Nat × Nat × Nat) × Nat)) :=
  if hb : t.length ≤ Usize.max then
    match (BeamcCore.Orch.closure_rows.table_rows (Slice.from t hb) lf).match with
    | .ok (some p) => some ((rowsOf t p.1.val p.2.val).zip (rowIndicesOf t p.1.val p.2.val))
    | _ => none
  else none

theorem tailRows_eq : tailRows = tailIndexedRowsOf := by
  funext t lf
  unfold tailRows tailIndexedRowsOf
  by_cases hb : t.length ≤ Usize.max
  · rw [dif_pos hb, dif_pos hb]
    by_cases h : ∃ p : Std.Usize × Std.Usize,
        BeamcCore.Orch.closure_rows.table_rows (Slice.from t hb) lf = ok (some p)
    · rw [dif_pos h]
      have hr : (BeamcCore.Orch.closure_rows.table_rows (Slice.from t hb) lf).match =
          .ok (some h.choose) := Result.match.isOk.mpr h.choose_spec
      rw [hr]
    · rw [dif_neg h]
      split
      · next a hr => exact absurd ⟨a, Result.match.isOk.mp hr⟩ h
      · rfl
  · rw [dif_neg hb, dif_neg hb]

/-- The local fun rows behind the export table at `ab`, its reflection tail read by `rows`. -/
def funRowsAt (rows : List Std.U8 → Bool → Option (List ((Nat × Nat × Nat) × Nat))) (out : Program)
    (ab : Std.Usize × Std.Usize) : Option (List ((Nat × Nat × Nat) × Nat)) :=
  match rdLe32 out.rodata.val (ab.1.val + 4) with
  | none => none
  | some fmt =>
    if fmt / 2 ^ 31 = 1 then
      rows (out.rodata.val.drop (ab.1.val + (fmt % 2 ^ 31 - fmt % 8))) (fmt % 8 = 1)
    else none

def funRows (out : Program) : Option (List ((Nat × Nat × Nat) × Nat)) :=
  atExportTable out (funRowsAt tailRows out)

theorem funRows_eq (out : Program) : funRows out = localFunIndexedRows out := by
  unfold funRows
  rw [tailRows_eq]
  unfold atExportTable localFunIndexedRows
  by_cases h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab)
  · rw [dif_pos h]
    have hr : (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE).match =
        .ok (.Ok h.choose) := Result.match.isOk.mpr h.choose_spec
    rw [hr]
    unfold funRowsAt
    rfl
  · rw [dif_neg h]
    split
    · next a hr => exact absurd ⟨a, Result.match.isOk.mp hr⟩ h
    · rfl

def funs (out : Program) : BeamcProofs.Spec.FunSignatures := fun m index => do
  let rows ← funRows out
  let row ← rows.find? fun r => r.1.2.2 == m && r.2 == index
  let cf ← out.funcs.val.find? fun cf => cf.xentry.val != 0 && cf.xentry.val == row.1.1
  pure ⟨cf.arity.val - row.1.2.1, row.1.2.1⟩

theorem funs_eq (out : Program) : funs out = programFuns out := by
  funext m index
  unfold funs programFuns
  rw [funRows_eq]

/-- `programPrims`, runnable. -/
def prims (out : Program) : List Nat :=
  match (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match with
  | .ok (.Ok ab) => primRowsOf ((out.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val))
  | _ => []

theorem prims_eq (out : Program) : prims out = programPrims out := by
  unfold prims programPrims
  by_cases h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab)
  · rw [dif_pos h]
    have hr : (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match =
        .ok (.Ok h.choose) := Result.match.isOk.mpr h.choose_spec
    rw [hr]
  · rw [dif_neg h]
    split
    · next a hr => exact absurd ⟨a, Result.match.isOk.mp hr⟩ h
    · rfl

/-- `programPrimPayloads`, runnable. -/
def primPayloads (out : Program) : List (Option (Nat × List Nat)) :=
  match (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match with
  | .ok (.Ok ab) => primPayloadsOf ((out.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val))
  | _ => []

theorem primPayloads_eq (out : Program) : primPayloads out = programPrimPayloads out := by
  unfold primPayloads programPrimPayloads
  by_cases h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab)
  · rw [dif_pos h]
    have hr : (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match =
        .ok (.Ok h.choose) := Result.match.isOk.mpr h.choose_spec
    rw [hr]
  · rw [dif_neg h]
    split
    · next a hr => exact absurd ⟨a, Result.match.isOk.mp hr⟩ h
    · rfl

/-- `programPrimBsPayloads`, runnable. -/
def primBsPayloads (out : Program) : List (Option (List BeamcProofs.Spec.BinSegment)) :=
  match (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match with
  | .ok (.Ok ab) => primBsPayloadsOf ((out.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val))
  | _ => []

theorem primBsPayloads_eq (out : Program) : primBsPayloads out = programPrimBsPayloads out := by
  unfold primBsPayloads programPrimBsPayloads
  by_cases h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab)
  · rw [dif_pos h]
    have hr : (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match =
        .ok (.Ok h.choose) := Result.match.isOk.mpr h.choose_spec
    rw [hr]
  · rw [dif_neg h]
    split
    · next a hr => exact absurd ⟨a, Result.match.isOk.mp hr⟩ h
    · rfl

/-- `programPrimRaiseClasses`, runnable. -/
def primRaiseClasses (out : Program) : List (Option (BitVec 64)) :=
  match (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match with
  | .ok (.Ok ab) => primRaiseClassesOf ((out.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val))
  | _ => []

theorem primRaiseClasses_eq (out : Program) : primRaiseClasses out = programPrimRaiseClasses out := by
  unfold primRaiseClasses programPrimRaiseClasses
  by_cases h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE = ok (.Ok ab)
  · rw [dif_pos h]
    have hr : (BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_PRIM_TABLE).match =
        .ok (.Ok h.choose) := Result.match.isOk.mpr h.choose_spec
    rw [hr]
  · rw [dif_neg h]
    split
    · next a hr => exact absurd ⟨a, Result.match.isOk.mp hr⟩ h
    · rfl

/-- `Image.ofProgram`, runnable. -/
def image (out : Program) : Image :=
  { Image.ofCompiled (tables out) with
    funs := funs out
    localFuns := (funRows out).getD []
    prims := prims out
    primPayloads := primPayloads out
    primBsPayloads := primBsPayloads out
    primRaiseClasses := primRaiseClasses out
    litProg := some out }

theorem image_eq (out : Program) : image out = Image.ofProgram out := by
  unfold image Image.ofProgram
  rw [tables_eq, funs_eq, funRows_eq, prims_eq, primPayloads_eq, primBsPayloads_eq,
      primRaiseClasses_eq]

end BeamcProofs.DiffFuzz.ImageRun
