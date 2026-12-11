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
is unrelocated on both sides (`META-IMAGE` / `TCB-LINK` unchanged). `DriverAgrees` asks
`obj.text = img.text`, which the real object does not meet because of the padding. -/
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

/-- Row 5, the encoder's part, x86-64: every export of the selected program (`stF0.mach.exports`)
has an entry in the image, the x-entry the runtime starts a process at. -/
theorem f0_entries_exports : ∀ e ∈ stF0.mach.exports.val,
    ((Image.ofCompiled tablesF0).entries e.1.val e.2.1.val e.2.2.1.val).isSome := by
  decide

end BeamcProofs.Top.F0.EncodedRows
