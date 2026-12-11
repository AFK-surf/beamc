import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MachToIsa.A64LocalCheck

/-!
# The local layout of the F0 sample's AArch64 code

`f0_local_layout_a64`: every function of `stF0A64.mach` has an `A64LocalLayout` (no deferred
moves) over the certified image's text (`imgF0A64.text = tablesF0A64.text`), with the addresses
read from the encoder's steps (`stepsF0A64` `off` + `funcOffsetsF0A64`, untrusted: the checker
reads and decodes the words there) and owning the ops the encoder emitted through `emit_op`
(`STEP_OP`, `kind = 0`, one op per step); every other op is classified as a no-`MachStep` op
or an op of a site step (`kind ≠ 0`, `f0_ops_classified_a64`), which its site's lemma covers
(kind 8 still open). By evaluation of `checkA64LocalLayout` (`decide`) and its soundness, as on
x86-64 (`Top/F0/LocalLayoutX86`).
-/

namespace BeamcProofs.Top.F0.LocalLayoutA64

open Aeneas Aeneas.Std beamc_core BeamcProofs.Sim RunData CompiledData

/-- The encoder's steps of function `f` on AArch64. -/
def stepsOf (f : Nat) : List BeamcCore.Verify.encode.verify.Step :=
  ((stepsF0A64.val[f]?).map (·.val)).getD []

/-- Function `f`'s text offset. -/
def funcStart (f : Nat) : Nat := (funcOffsetsF0A64[f]?).getD 0

/-- The end of function `f`'s code: the next function's offset, or the end of the text. -/
def funcEnd (f : Nat) : Nat := (funcOffsetsF0A64[f + 1]?).getD tablesF0A64.text.length

/-- The address of op `k` of function `f`: the offset of the first step starting at or after
`k` (the function's end past its last step). As on x86-64 (`LocalLayoutX86.addrF0`), a real
code address only at an owned op and at a step's first op, not at an op inside a site step. -/
def addrF0 (f k : Nat) : Nat :=
  funcStart f + (((stepsOf f).find? (fun st => decide (k ≤ st.first.val))).map (·.off.val)).getD
    (funcEnd f - funcStart f)

/-- The ops function `f`'s layout owns: those emitted through `emit_op` (`kind = 0`), one op per
step. -/
def ownF0 (f k : Nat) : Bool :=
  (stepsOf f).any (fun st => st.first.val == k && st.count.val == 1 && st.kind.val == 0)

/-- Function `f`'s ops on AArch64. -/
def opsF0 (f : Nat) : List mach.MachOp :=
  ((stF0A64.mach.functions.val[f]?).map (·.ops.val)).getD []

set_option maxRecDepth 100000 in
theorem f0_check_a64_0 : checkA64LocalLayout (opsF0 0) tablesF0A64.text (addrF0 0) (ownF0 0) = true := by
  decide

set_option maxRecDepth 100000 in
theorem f0_check_a64_1 : checkA64LocalLayout (opsF0 1) tablesF0A64.text (addrF0 1) (ownF0 1) = true := by
  decide

set_option maxRecDepth 100000 in
theorem f0_check_a64_2 : checkA64LocalLayout (opsF0 2) tablesF0A64.text (addrF0 2) (ownF0 2) = true := by
  decide

theorem f0_functions_a64 : stF0A64.mach.functions.val.length = 3 := by decide

/-- **`opsF0` is the program's function list** on AArch64: op list `f` of any `Prog` whose
functions are `stF0A64.mach`'s is `opsF0 f` (the `fn` premise of the local `machEv` edges). -/
theorem funcs_opsF0 {P : MachEv.Prog} (hP : P.funcs = stF0A64.mach.functions.val.map (·.ops.val))
    {f : Nat} (hf : f < stF0A64.mach.functions.val.length) : P.funcs[f]? = some (opsF0 f) := by
  unfold opsF0
  rw [hP, List.getElem?_map, List.getElem?_eq_getElem hf]
  rfl

/-- **The local layout of every F0 function on AArch64**, over the certified image's text. -/
theorem f0_local_layout_a64 {f : Nat} (hf : f < stF0A64.mach.functions.val.length) :
    A64LocalLayout (opsF0 f) imgF0A64.text (addrF0 f) (fun _ => none) (fun k => ownF0 f k = true) := by
  have h3 := f0_functions_a64
  have : f = 0 ∨ f = 1 ∨ f = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact a64LocalLayout_of_check f0_check_a64_0
  · exact a64LocalLayout_of_check f0_check_a64_1
  · exact a64LocalLayout_of_check f0_check_a64_2

/-- Op `k` of function `f` lies in a step the encoder emitted through a setup site (`kind ≠ 0`). -/
def siteF0 (f k : Nat) : Bool :=
  (stepsOf f).any (fun st => decide (st.first.val ≤ k) && decide (k < st.first.val + st.count.val) &&
    decide (st.kind.val ≠ 0))

/-- **Every op of every F0 function on AArch64 is classified**: no `MachStep` op, or owned by
the local layout, or in a site step (`kind ≠ 0`). This is only a classification: a site step
counts once its site lemma covers it. Kinds 7 and 1 have P4's witnesses (#1178); the five
`a64_pairs` steps (kind 8) have none yet (P4's F0 pair instances; `ENC-A64-BRANCH`). -/
theorem f0_ops_classified_a64 :
    ∀ f, f < stF0A64.mach.functions.val.length → ∀ k, k < (opsF0 f).length →
      nonLocalOp ((opsF0 f)[k]?.getD .Trap) = true ∨ ownF0 f k = true ∨ siteF0 f k = true := by
  rw [f0_functions_a64]
  decide

end BeamcProofs.Top.F0.LocalLayoutA64
