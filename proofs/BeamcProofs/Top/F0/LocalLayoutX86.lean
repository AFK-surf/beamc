import BeamcProofs.Top.F0.RunData
import BeamcProofs.Sim.MachToIsa.X86LocalCheck
import BeamcProofs.Sim.MachEv

/-!
# The local layout of the F0 sample's x86-64 code

`f0_local_layout_x86`: every function of `stF0.mach` has an `X86LocalLayout` over the certified
image's text (`imgF0.text = tablesF0.text`), with the addresses read from the encoder's steps
(`stepsF0` `off` + `funcOffsetsF0`, untrusted: the checker reads and decodes the bytes there) and
owning the ops the encoder emitted through `emit_op` (`STEP_OP`, `kind = 0`); the ops of site steps (`kind ≠ 0`) are taken by their sites' edges (`f0_ops_covered_x86`). By evaluation of
`checkX86LocalLayout` (`decide`) and its soundness.
-/

namespace BeamcProofs.Top.F0.LocalLayoutX86

open Aeneas Aeneas.Std beamc_core BeamcProofs.Sim RunData CompiledData

/-- The encoder's steps of function `f`. -/
def stepsOf (f : Nat) : List BeamcCore.Verify.encode.verify.Step :=
  ((stepsF0.val[f]?).map (·.val)).getD []

/-- Function `f`'s text offset. -/
def funcStart (f : Nat) : Nat := (funcOffsetsF0[f]?).getD 0

/-- The end of function `f`'s code: the next function's offset, or the end of the text. -/
def funcEnd (f : Nat) : Nat := (funcOffsetsF0[f + 1]?).getD tablesF0.text.length

/-- The address of op `k` of function `f`: the offset of the first step starting at or after
`k` (the function's end past its last step).

It is the op's real code address only at an owned op (`ownF0`, a step of its own) and at a step's
first op. At an op inside a site step (`siteF0`, `kind ≠ 0`, not the step's first) it is the `off`
of the *next* step, not an address inside the site's bytes: `X86Match (addrF0 f) m s` must not be
used at such a `m.pc` (the site's edge takes the whole step from its first op). -/
def addrF0 (f k : Nat) : Nat :=
  funcStart f + (((stepsOf f).find? (fun st => decide (k ≤ st.first.val))).map (·.off.val)).getD
    (funcEnd f - funcStart f)

/-- The ops function `f`'s layout owns: those the encoder emitted through `emit_op` (`kind = 0`,
`STEP_OP`), one op per step. -/
def ownF0 (f k : Nat) : Bool :=
  (stepsOf f).any (fun st => st.first.val == k && st.count.val == 1 && st.kind.val == 0)

/-- Function `f`'s ops. -/
def opsF0 (f : Nat) : List mach.MachOp :=
  ((stF0.mach.functions.val[f]?).map (·.ops.val)).getD []

set_option maxRecDepth 100000 in
theorem f0_check_x86_0 : checkX86LocalLayout (opsF0 0) tablesF0.text (addrF0 0) (ownF0 0) = true := by
  decide

set_option maxRecDepth 100000 in
theorem f0_check_x86_1 : checkX86LocalLayout (opsF0 1) tablesF0.text (addrF0 1) (ownF0 1) = true := by
  decide

set_option maxRecDepth 100000 in
theorem f0_check_x86_2 : checkX86LocalLayout (opsF0 2) tablesF0.text (addrF0 2) (ownF0 2) = true := by
  decide

theorem f0_functions_x86 : stF0.mach.functions.val.length = 3 := by decide

/-- **`opsF0` is the program's function list** (the bridge to the F0 hop's `progS`, #1155, whose
`funcs` is `stF0.mach.functions.val.map (·.ops.val)` by definition, so `hP` is `rfl` there): op
list `f` of such a `Prog` is `opsF0 f`, the `fn` premise of the local `machEv` edges (#1162). -/
theorem funcs_opsF0 {P : MachEv.Prog} (hP : P.funcs = stF0.mach.functions.val.map (·.ops.val))
    {f : Nat} (hf : f < stF0.mach.functions.val.length) : P.funcs[f]? = some (opsF0 f) := by
  unfold opsF0
  rw [hP, List.getElem?_map, List.getElem?_eq_getElem hf]
  rfl

/-- **The local layout of every F0 function on x86-64**, over the certified image's text. -/
theorem f0_local_layout_x86 {f : Nat} (hf : f < stF0.mach.functions.val.length) :
    X86LocalLayout (opsF0 f) imgF0.text (addrF0 f) (fun k => ownF0 f k = true) := by
  have h3 := f0_functions_x86
  have : f = 0 ∨ f = 1 ∨ f = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact x86LocalLayout_of_check f0_check_x86_0
  · exact x86LocalLayout_of_check f0_check_x86_1
  · exact x86LocalLayout_of_check f0_check_x86_2

/-- Op `k` of function `f` lies in a step the encoder emitted through a setup site (`kind ≠ 0`,
`STEP_SITES`: a call, yield, compare or return site, taken by its site's edge). -/
def siteF0 (f k : Nat) : Bool :=
  (stepsOf f).any (fun st => decide (st.first.val ≤ k) && decide (k < st.first.val + st.count.val) &&
    decide (st.kind.val ≠ 0))

/-- **Every op of every F0 function is taken**: it is no `MachStep` op (its own edge), or the
local layout owns it, or it lies in a site step. -/
theorem f0_ops_covered_x86 :
    ∀ f, f < 3 → ∀ k, k < (opsF0 f).length →
      nonLocalOp ((opsF0 f)[k]?.getD .Trap) = true ∨ ownF0 f k = true ∨ siteF0 f k = true := by
  decide

end BeamcProofs.Top.F0.LocalLayoutX86

