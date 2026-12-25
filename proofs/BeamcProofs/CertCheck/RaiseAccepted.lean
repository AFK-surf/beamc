import BeamcProofs.CertCheck.RaiseEvalF
import BeamcProofs.CertCheck.RaiseEvalG

/-!
# `check_program_cut` accepts `RaiseProgram` (`CUT-WITNESS`; P1)
-/

namespace BeamcProofs.CertCheck.RaiseProgram

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.ArenaTab BeamcProofs.CertCheck.VecFold
open BeamcProofs.CertCheck.Witness (vec none32 step)
open BeamcProofs.CertCheck.ArenaTab (tabOf)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

theorem calls_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.cut_calls low .LinuxX86_64 machProg =
      ok (2#usize, 0#u8) := by
  conv_lhs => cbv
  first | done | rfl

theorem calls_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.cut_calls low .LinuxX86_64 machProg =
      ok (2#usize, 0#u8) := by
  conv_lhs => cbv
  first | done | rfl

theorem calls_ok :
    certcheck_mach.path_check.cut_calls low .LinuxX86_64 machProg =
      ok (2#usize, 0#u8) :=
  System.Platform.numBits_eq.elim calls_ok_32 calls_ok_64

section Program
attribute [local cbv_opaque] certcheck_mach.path_check.check_function_cut certcheck_mach.path_check.cut_calls

theorem programCut_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs =
      ok (2#usize, 0#u8) := by
  have h0 := G.functionCut_ok
  have h1 := F.functionCut_ok
  have h2 := calls_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv at h2 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  step_by h2
  conv_lhs => cbv
  first | done | rfl

theorem programCut_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs =
      ok (2#usize, 0#u8) := by
  have h0 := G.functionCut_ok
  have h1 := F.functionCut_ok
  have h2 := calls_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv at h2 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  step_by h2
  conv_lhs => cbv
  first | done | rfl

/-- **`check_program_cut` accepts the program.** -/
theorem programCut_ok :
    certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs =
      ok (2#usize, 0#u8) :=
  System.Platform.numBits_eq.elim programCut_ok_32 programCut_ok_64

end Program

end BeamcProofs.CertCheck.RaiseProgram
