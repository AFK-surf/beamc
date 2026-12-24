import BeamcProofs.CertCheck.Eval
import BeamcProofs.Top.F0.CutCerts

/-!
# The CUT checker accepts the F0 sample (x86-64)

`accepted_f0`: `check_program_cut`, the whole check of a CUT build (its header, the structural and the frame checks and
every function's path checks), accepts the really compiled program `stF0` with the producer's certificates. It is
evaluated in the kernel, one theorem per host word width.
-/

namespace BeamcProofs.Top.F0.CutAccepted

open Aeneas Aeneas.Std Result BeamcCore.CertCheck
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.Top.F0.CutCerts (certsF0)
open BeamcProofs.Top.F0.RunData (stF0)

set_option maxRecDepth 1048576
set_option maxHeartbeats 20000000
set_option cbv.maxSteps 200000000

theorem accepted_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certsF0 = ok (3#usize, 0#u8) := by
  conv_lhs => cbv
  rfl

theorem accepted_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certsF0 = ok (3#usize, 0#u8) := by
  conv_lhs => cbv
  rfl

/-- **The checker accepts the compiled sample.** -/
theorem accepted_f0 : certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certsF0 =
    ok (3#usize, opt_verify.VALID) := by
  rw [show opt_verify.VALID = 0#u8 by simp [opt_verify.VALID]]
  exact System.Platform.numBits_eq.elim accepted_32 accepted_64

end BeamcProofs.Top.F0.CutAccepted
