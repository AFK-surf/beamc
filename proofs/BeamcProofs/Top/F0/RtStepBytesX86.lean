import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.F0.RunData

/-!
# `F0-RT-STEP-BYTES-X86`: the byte facts of F0's `STEP_RT` steps on x86-64

The certified F0 run has two `STEP_RT` steps on x86-64, the `CallRt Yield` of `module_info/0`
(function 1, step 15) and of `module_info/1` (function 2, step 18). `StepEncodedF0` puts them in
its `noEffect` class, which asks no byte fact. `f0_x86_rtStep_bytes` gives them one: whenever
`verify_encoded_layout_certified` accepts an x86-64 `out` for `stF0.mach` with the steps
`stepsF0`, each `STEP_RT` step of F0 is a `CallRt`, and at its validated step address the text
holds `call rel32` with field 0, the field carries an `X86PcRel32` relocation to the symbol of
the op's runtime thunk, and the next op is 5 bytes on (`layout_rtCall_certified` instantiated).
-/

namespace BeamcProofs.Top.F0.RtStepBytesX86

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.EncodeVerify
open BeamcProofs.Top.F0.RunData (stF0 stepsF0)

/-- F0's `STEP_RT` steps on x86-64 are exactly step 15 of function 1 and step 18 of function 2,
and each is a one-op step on a `CallRt` at the step's index. -/
theorem f0_x86_rtSteps_table : ∀ i, i < 3 →
    (List.range (fnSteps stepsF0 i).length).all (fun j =>
      match (fnSteps stepsF0 i)[j]? with
      | some st => st.kind.val != 4 ||
          (((i == 1 && j == 15) || (i == 2 && j == 18)) && st.first.val == j &&
            (match (fnOps stF0.mach i)[j]? with
             | some (.CallRt _ _) => true
             | _ => false))
      | none => true) = true := by
  intro i hi
  interval_cases i <;> decide +kernel

theorem fnSteps_stepsF0_ge {i : Nat} (hi : 3 ≤ i) : fnSteps stepsF0 i = [] := by
  unfold fnSteps
  have : stepsF0.val.length = 3 := by decide +kernel
  rw [List.getElem?_eq_none (by simpa using (by omega : stepsF0.val.length ≤ i))]
  rfl

/-- **`F0-RT-STEP-BYTES-X86`.** -/
theorem f0_x86_rtStep_bytes {out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64) (hw : w.steps = stepsF0)
    (h : encode.verify.verify_encoded_layout_certified stF0.mach out w =
      ok (.Ok (reds, addrs, rets))) :
    ∀ i j (st : EncStep), (fnSteps stepsF0 i)[j]? = some st → st.kind.val = 4 →
      ((i = 1 ∧ j = 15) ∨ (i = 2 ∧ j = 18)) ∧ st.first.val = j ∧
      ∃ sym sp, (fnOps stF0.mach i)[j]? = some (.CallRt sym sp) ∧
        ∃ g S, encode.thunk_calls.runtime_call sym sp = ok (.CallFunc g sp) ∧
          abi_names.native_thunk.thunk_symbol g = ok (some S) ∧
          X86BytesAt out.text.val (stepAddr addrs i j) (call32Bytes 0) ∧
          RelocAtX86 out.relocs.val (stepAddr addrs i j + 1) S ∧
          VerifyLocalX86.encAddr out addrs i (j + 1) = stepAddr addrs i j + 5 := by
  intro i j st hst hk
  have hi : i < 3 := by
    by_contra hge
    rw [fnSteps_stepsF0_ge (by omega)] at hst
    simp at hst
  have hj : j < (fnSteps stepsF0 i).length := (List.getElem?_eq_some_iff.mp hst).1
  have hrow := List.all_eq_true.1 (f0_x86_rtSteps_table i hi) j (List.mem_range.2 hj)
  rw [hst] at hrow
  simp only [hk, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hrow
  obtain ⟨⟨hij, hfirst⟩, hop⟩ := hrow
  split at hop
  · next sym sp hopk =>
    have hil : i < stF0.mach.functions.val.length := by
      have : stF0.mach.functions.val.length = 3 := by decide +kernel
      omega
    obtain ⟨g, S, hg, hS, hb, hr, hn⟩ :=
      EncInX86.layout_rtCall_certified ht h i hil j sym sp hopk
    have hv : w.steps.val[i]? = some (stepsF0.val[i]'(by
        have : stepsF0.val.length = 3 := by decide +kernel
        omega)) := by
      rw [hw]; exact List.getElem?_eq_getElem _
    have hjv : j < (stepsF0.val[i]'(by
        have : stepsF0.val.length = 3 := by decide +kernel
        omega)).val.length := by
      unfold fnSteps at hj
      simpa [List.getElem?_map, List.getElem?_eq_getElem (by
        have : stepsF0.val.length = 3 := by decide +kernel
        omega : i < stepsF0.val.length)] using hj
    have he := VerifyLocalX86.encAddr_eq_stepAddr
      (EncodeVerify.Certified.verify_certified_narrowKinds _ _ _ _ h).2 hv hjv
    rw [EncInX86.encAddr_eq] at hb hr hn
    rw [he] at hb hr hn
    exact ⟨hij, hfirst, sym, sp, hopk, g, S, hg, hS, hb, hr, hn⟩
  · exact absurd hop (by simp)

end BeamcProofs.Top.F0.RtStepBytesX86
