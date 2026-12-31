/-
F0 closure table, row 17 (`encodedRows`, P-B2) on the F0 sample, under `F0-RUN-TRACE`: in the
image `imgF0 = Image.ofCompiled tablesF0` (`Top/ImageOf.lean`, data `Top/F0/CompiledData.lean`,
generated from the compiler by `crates/beamc-driver/tests/f0_compiled_data.rs`), every safepoint
of every function the selector produced (`stF0.mach`, `Top/F0/RunData.lean`) has, at its return
address, a stack-map row with the function's frame size and the safepoint's roots. x86-64
(`stF0`, `tablesF0`) and AArch64 (`stF0A64`, `tablesF0A64`).

The return addresses are the `retAddr` witness of `BackendParts` (`returnsF0`, as the encode
validator's walk found them); a safepoint is retained exactly when it has one. The proof is a
checker (`fnOk`), shown sound for `P_B2`, evaluated in the kernel on the data (`decide`).
-/
import BeamcProofs.Sim.SsaToMach.GCBridge
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Top.F0.CompiledData
import BeamcProofs.Top.Obligations

namespace BeamcProofs.Top.F0.EncodedRows

open Aeneas Aeneas.Std beamc_core BeamcCore.Mach BeamcProofs.Sim.SsaToMach BeamcProofs.Top
open BeamcProofs.Top.F0.RunData BeamcProofs.Top.F0.CompiledData

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

deriving instance DecidableEq for abi.GcLocKind
deriving instance DecidableEq for abi.GcRootKind
deriving instance DecidableEq for abi.StackMapRoot
deriving instance DecidableEq for abi.StackMapEntry

/-- The walk's marker of a safepoint with no row (`u32::MAX`). -/
def noRow : Nat := 4294967295

/-- The return address of safepoint `j` from the walk's list (`none`: no row emitted). -/
def ret (returns : List Nat) (j : Nat) : Option Nat :=
  match returns[j]? with
  | some a => if a = noRow then none else some a
  | none => none

/-- Every safepoint with a return address has a row there with frame size `frame` and the
safepoint's roots. -/
def fnOk (lookup : Nat → Option abi.StackMapEntry) (returns : List Nat)
    (sps : List mach.MachSafepoint) (frame : Nat) : Bool :=
  (List.range sps.length).all fun j =>
    match ret returns j, sps[j]? with
    | some pc, some sp =>
      match lookup pc with
      | some e => e.frame_size.val == frame && decide (e.roots.val = sp.roots.val)
      | none => false
    | _, _ => true

/-- `fnOk` is sound for `P_B2`, with `retAddr` the walk's return addresses and a safepoint
retained exactly when it has one. -/
theorem p_b2_of_fnOk {lookup : Nat → Option abi.StackMapEntry} {returns : List Nat}
    {sps : List mach.MachSafepoint} {frame : Nat} (h : fnOk lookup returns sps frame = true) :
    P_B2 lookup (ret returns) (fun j => (ret returns j).isSome) sps frame := by
  intro j pc hj hr
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have hsp : sps[j]? = some sps[j] := List.getElem?_eq_getElem hj
  simp only [hr, hsp] at hj'
  refine ⟨fun _ => ?_, fun hn => by simp [hr] at hn⟩
  cases hl : lookup pc with
  | none => simp [hl] at hj'
  | some e =>
    simp only [hl, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj'
    exact ⟨e, rfl, hj'.1, List.Perm.of_eq hj'.2⟩

/-- Row 17 on the F0 sample, x86-64. -/
theorem f0_encodedRows : ∀ i (hi : i < stF0.mach.functions.val.length),
    P_B2 (Image.ofCompiled tablesF0).stackMap (ret (returnsF0.getD i []))
      (fun j => (ret (returnsF0.getD i []) j).isSome)
      stF0.mach.functions.val[i].safepoints.val stF0.mach.functions.val[i].frame_size.val := by
  intro i hi
  apply p_b2_of_fnOk
  revert i
  decide

/-- Row 17 on the F0 sample, AArch64. -/
theorem f0_encodedRows_a64 : ∀ i (hi : i < stF0A64.mach.functions.val.length),
    P_B2 (Image.ofCompiled tablesF0A64).stackMap (ret (returnsF0A64.getD i []))
      (fun j => (ret (returnsF0A64.getD i []) j).isSome)
      stF0A64.mach.functions.val[i].safepoints.val stF0A64.mach.functions.val[i].frame_size.val := by
  intro i hi
  apply p_b2_of_fnOk
  revert i
  decide

/-- Non-vacuity: every safepoint of the sample has a return address with a row (none omitted),
four rows in all. -/
theorem f0_encodedRows_nonvacuous :
    stF0.mach.functions.val.map (·.safepoints.val.length) = returnsF0.map (·.length) ∧
    returnsF0.all (·.all (· ≠ noRow)) = true ∧ tablesF0.stackMaps.length = 4 ∧
    stF0A64.mach.functions.val.map (·.safepoints.val.length) = returnsF0A64.map (·.length) ∧
    returnsF0A64.all (·.all (· ≠ noRow)) = true ∧ tablesF0A64.stackMaps.length = 4 := by
  decide

/-- The written object, read back from its bytes (`tablesObjF0`), against the image, x86-64: its
`.text` section is the image's code followed by the writer's no-op padding to `TEXT_ALIGN` (64
bytes of alignment, `0x90`), and its stack-map rows are the image's, so `stackMap` agrees. The text
is unrelocated on both sides (`META-IMAGE` / `TCB-LINK` unchanged). `DriverAgrees` takes the
padding as its `∃ pad` (`f0_obj_driverAgrees`). -/
theorem f0_obj_agrees_upto_padding :
    tablesObjF0.text.take tablesF0.text.length = tablesF0.text ∧
    (tablesObjF0.text.drop tablesF0.text.length).all (fun b => b == 0x90#u8) = true ∧
    tablesObjF0.text.length % 64 = 0 ∧ tablesF0.text.length < tablesObjF0.text.length + 64 ∧
    (Image.ofCompiled tablesObjF0).stackMap = (Image.ofCompiled tablesF0).stackMap := by
  have hs : tablesObjF0.stackMaps = tablesF0.stackMaps := by decide
  exact ⟨by decide, by decide, by decide, by decide, by simp only [Image.ofCompiled, hs]⟩

/-- The same on AArch64: the padding is `nop` instructions (`0xD503201F`, little-endian). -/
theorem f0_obj_agrees_upto_padding_a64 :
    tablesObjF0A64.text.take tablesF0A64.text.length = tablesF0A64.text ∧
    tablesObjF0A64.text.drop tablesF0A64.text.length =
      (List.replicate ((tablesObjF0A64.text.length - tablesF0A64.text.length) / 4)
        [0x1f#u8, 0x20#u8, 0x03#u8, 0xd5#u8]).flatten ∧
    tablesObjF0A64.text.length % 64 = 0 ∧
    (Image.ofCompiled tablesObjF0A64).stackMap = (Image.ofCompiled tablesF0A64).stackMap := by
  have hs : tablesObjF0A64.stackMaps = tablesF0A64.stackMaps := by decide
  exact ⟨by decide, by decide, by decide, by simp only [Image.ofCompiled, hs]⟩

/-- The written object's export rows, decoded from its packed export table, are the image's, so
its `entries` agree (F0 rows.md, 5a). -/
theorem f0_obj_entries :
    (Image.ofCompiled tablesObjF0).entries = (Image.ofCompiled tablesF0).entries := by
  have he : tablesObjF0.exports = tablesF0.exports := by decide
  simp only [Image.ofCompiled, he]

/-- The same on AArch64. -/
theorem f0_obj_entries_a64 :
    (Image.ofCompiled tablesObjF0A64).entries = (Image.ofCompiled tablesF0A64).entries := by
  have he : tablesObjF0A64.exports = tablesF0A64.exports := by decide
  simp only [Image.ofCompiled, he]

/-- The written object's atoms, as the runtime reads them from its `beamc_atom_table`, are the
image's, name for name (F0 rows.md, 5b). Stated on `CompiledTables`, so it holds whatever `Image`
reads from the field: with `Image.ofCompiled`'s `atoms := t.atoms.getD []` it gives
`(Image.ofCompiled tablesObjF0).atoms = (Image.ofCompiled tablesF0).atoms` by rewriting. -/
theorem f0_obj_atoms : tablesObjF0.atoms = tablesF0.atoms := rfl

/-- The same on AArch64. -/
theorem f0_obj_atoms_a64 : tablesObjF0A64.atoms = tablesF0A64.atoms := rfl

/-- Non-vacuity: both sides carry the 35 atom names of the F0 image, not `none` or `[]`. -/
theorem f0_obj_atoms_nonvacuous :
    tablesObjF0.atoms.map List.length = some 35 ∧ tablesObjF0A64.atoms.map List.length = some 35 := by
  decide

/-- `ATOMS-ENCODED` on F0, x86-64: the image's atoms are the lifted program's atom table, name for
name (the instance of #1126's `atomsEncoded : img.atoms = st.core.atom_table.val` at
`Image.ofCompiled tablesF0` and `stF0`, after `Image.ofCompiled`'s `getD`), by `decide` on two
exports of runs on `tests/fixtures/f0/f0.beam` (R16): `tablesF0.atoms` is the Rust certified build's
`CompiledProgram::atom_table` (`compile_program_certified`, x86-64, exported by
`crates/beamc-driver/tests/f0_compiled_data.rs`, checked byte for byte on every run of that test);
`stF0.core` is the extracted `lift_program` evaluated on `rawF0` (`proofs/scripts/f0-rundata.sh`,
whose `--check` also compares the Rust trace's `ATOMS` with `stF0.mach.atom_table`). The general
statement, for any program, is the soundness of `check_atoms` (`encode/verify/meta.rs`). -/
theorem f0_atoms_encoded : tablesF0.atoms = some stF0.core.atom_table.val := by decide

/-- The same on AArch64 (`tablesF0A64`: the AArch64 certified build; `stF0A64.core = stF0.core`). -/
theorem f0_atoms_encoded_a64 : tablesF0A64.atoms = some stF0A64.core.atom_table.val := by decide

/-- **`DriverAgrees` on the real object, x86-64**: the object `write_object` writes, read back from
its bytes (`tablesObjF0`: `.text`, stack-map rows, export rows, `.rela.text`), agrees with the
compiler's image (`tablesF0`) in every field: its text is the image's followed by the writer's
padding, its stack-map rows and export entries are the image's, and its relocations are the
image's with no extra row. -/
theorem f0_obj_driverAgrees :
    DriverAgrees
      { Image.ofCompiled tablesObjF0 with
        redsSites := (Image.ofCompiled tablesF0).redsSites
        funcs := (Image.ofCompiled tablesF0).funcs }
      (Image.ofCompiled tablesF0) := by
  refine ⟨⟨tablesObjF0.text.drop tablesF0.text.length, ?_⟩, f0_obj_agrees_upto_padding.2.2.2.2,
    f0_obj_entries, by simp only [Image.ofCompiled, f0_obj_atoms], ⟨[], ?_, by simp, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  · show tablesObjF0.text = tablesF0.text ++ tablesObjF0.text.drop tablesF0.text.length
    conv_lhs => rw [← List.take_append_drop tablesF0.text.length tablesObjF0.text]
    rw [f0_obj_agrees_upto_padding.1]
  · show tablesObjF0.relocs = tablesF0.relocs ++ []
    rw [List.append_nil]
    rfl

/-- The same on AArch64. -/
theorem f0_obj_driverAgrees_a64 :
    DriverAgrees
      { Image.ofCompiled tablesObjF0A64 with
        redsSites := (Image.ofCompiled tablesF0A64).redsSites
        funcs := (Image.ofCompiled tablesF0A64).funcs }
      (Image.ofCompiled tablesF0A64) := by
  refine ⟨⟨tablesObjF0A64.text.drop tablesF0A64.text.length, ?_⟩, f0_obj_agrees_upto_padding_a64.2.2.2,
    f0_obj_entries_a64, by simp only [Image.ofCompiled, f0_obj_atoms_a64], ⟨[], ?_, by simp, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  · show tablesObjF0A64.text = tablesF0A64.text ++ tablesObjF0A64.text.drop tablesF0A64.text.length
    conv_lhs => rw [← List.take_append_drop tablesF0A64.text.length tablesObjF0A64.text]
    rw [f0_obj_agrees_upto_padding_a64.1]
  · show tablesObjF0A64.relocs = tablesF0A64.relocs ++ []
    rw [List.append_nil]
    rfl

/-- Row 5, the encoder's part, x86-64: every export of the selected program (`stF0.mach.exports`)
has an entry in the image, the x-entry the runtime starts a process at. -/
theorem f0_entries_exports : ∀ e ∈ stF0.mach.exports.val,
    ((Image.ofCompiled tablesF0).entries e.1.val e.2.1.val e.2.2.1.val).isSome := by
  decide

end BeamcProofs.Top.F0.EncodedRows
