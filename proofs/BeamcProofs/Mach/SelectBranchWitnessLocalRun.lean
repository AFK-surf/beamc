import BeamcProofs.Mach.SelectBranchWitnessLocal32

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2500000

private theorem localClean :
    mach.peephole.peephole_local clean.deref tables 6#u32 mach.X86_REGS .LinuxX86_64 = ok clean := by
  rcases System.Platform.numBits_eq with h | h
  · exact localCleanOn32 h
  · unfold mach.peephole.peephole_local
    rw [tracked, bind_ok]
    conv_lhs => cbv
    rfl

theorem localCleanTwice :
    mach.peephole.peephole_local_twice clean.deref tables 6#u32 mach.X86_REGS .LinuxX86_64 =
      ok clean := by
  unfold mach.peephole.peephole_local_twice
  rw [localClean, bind_ok]
  change (if clean.len < clean.len then _ else _) = _
  rw [ite_eq_right (lt_irrefl _)]

end BeamcProofs.Mach.SelectRefinement.BranchWitness
