import BeamcProofs.Sim.F0.CertBridgeFunc

/-!
# No saved CSR without a frame (cert reject 65), in Lean (`csr_mask_frame_ok`, V2)

`check_func_cert` rejects (reason 65, `cert.rs:1772-1776`) a function whose saved-CSR mask is
nonzero while its frame is empty. `check_func_cert_ok` already exposes that branch
(`x.frame = 0 → mf.saved_csr_mask = 0`); with `mf` sitting in the Lean program as function `g`
(`MfIn`), a frameless function saves no CSR: `P.frameSize g = 0 → P.saved arch g = []`. This is the
`noSave0` premise of `CallGeo.saveNotRoot` (`saveNotRoot_x86_of_fits`, #1869).
-/

namespace BeamcProofs.Sim.F0.CertBridge

open Aeneas Aeneas.Std
open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open Result

/-- A zero mask saves no CSR. -/
theorem savedCsrs_zero (csrs : List Nat) : savedCsrs csrs 0 = [] := by
  induction csrs with
  | nil => rfl
  | cons r rs ih => simp [savedCsrs, ih]

/-- **`csr_mask_frame_ok`**: an accepted function without a frame saves no CSR. -/
theorem csr_mask_frame_ok {prog : BeamcCore.Mach.lower_rt.LowProgram} {fi : Usize}
    {target : Target} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {cert : BeamcCore.MachVerify.mach_verify.cert.FuncCert}
    (h : mach_verify.cert.check_func_cert prog fi target mf cert = .ok (.Ok ()))
    {csrs : List Nat} {P : Prog} {g : Nat} (hin : MfIn csrs P g mf) (arch : Arch) :
    P.frameSize g = 0 → P.saved arch g = [] := by
  intro h0
  obtain ⟨lf, x, -, -, hmf, -, -, hfr, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hm0⟩, -, -⟩ :=
    check_func_cert_ok h
  have hx : x.frame.val = 0 := by rw [hfr, ← hin.frame, h0]
  have hm : mf.saved_csr_mask.val = 0 := hm0 hx
  unfold Prog.saved
  rw [hin.mask, hm, savedCsrs_zero]

end BeamcProofs.Sim.F0.CertBridge
