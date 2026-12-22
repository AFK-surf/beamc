import BeamcProofs.Top.NativeStmtX86
import BeamcProofs.Top.NativeEncodedInX86Cert

/-!
# `BackendParts.encodedOps` for every certified run (x86-64, owner K2)

`encodedOps_of_run`: in a certified run on linux-x86-64, every effect op the selector produced
is implemented by the bytes of the run's image at its validated address (`x86Block`, with
`opAddr := encAddr out addrs` for the encoding `finish_checked` validated). Front B's
`encodedOps_x86_of_certified` (#1463) at that encoding; its one premise `hreg` is the strict
check's (`CertBridge.hreg_of_strict`), and the image's text is the encoding's (`finish_checked`).
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Top

/-- **`encodedOps` of a certified run** (x86-64): the `BackendParts.encodedOps` field at
`block := x86Block`, for some op-address function. -/
theorem encodedOps_of_run {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img) :
    ∃ opAddr : Nat → Nat → Nat, ∀ i f k op, st.mach.functions.val[i]? = some f →
      f.ops.val[k]? = some op → EffectOp op → x86Block img.text (opAddr i k) op := by
  obtain ⟨eR, extra, e1, cs, -, final, hfin, rfl, -⟩ := run
  obtain ⟨mc, -, hstrict⟩ := cs.strictChecked certified_certifiedMode cutSwitch_certifiedMode
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, htext, -, -, -, -, -, -, -, -, ht⟩ :=
    finish_checked_ok _ _ _ _ _ _ _ hfin
  simp only [ite_true] at hv
  have etext : (Image.ofProgram final).text = out.text.val := by
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, htext]
  refine ⟨encAddr out steps, fun i f k op hf hk he => ?_⟩
  rw [etext]
  exact EncInX86.encodedOps_x86_of_certified ht hv (Sim.F0.CertBridge.hreg_of_strict hstrict rfl)
    i f k op hf hk he

end BeamcProofs.Top.General
