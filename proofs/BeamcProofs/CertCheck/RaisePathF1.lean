import BeamcProofs.CertCheck.RaiseData

/-!
# Path 1 of `f` of `RaiseProgram` is accepted (`CUT-WITNESS`; P1)

Used by `RaiseEvalF.lean`; a file of its own so that the paths build in parallel.
-/

namespace BeamcProofs.CertCheck.RaiseProgram.F

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.ArenaTab BeamcProofs.CertCheck.VecFold
open BeamcProofs.CertCheck.Witness (vec none32 step)
open BeamcProofs.CertCheck.ArenaTab (tabOf)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

theorem path1_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path fAr1 fSsa fSegs fCert 1#usize 0#usize bifs abi 74#u64 =
      ok (0#u8, fAr2, 81#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path1_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path fAr1 fSsa fSegs fCert 1#usize 0#usize bifs abi 74#u64 =
      ok (0#u8, fAr2, 81#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path1_ok :
    certcheck_mach.path_check.path fAr1 fSsa fSegs fCert 1#usize 0#usize bifs abi 74#u64 =
      ok (0#u8, fAr2, 81#u64) :=
  System.Platform.numBits_eq.elim path1_ok_32 path1_ok_64

end BeamcProofs.CertCheck.RaiseProgram.F
