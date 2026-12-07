import BeamcProofs.Mach.SelectBranchWitnessTracked
import BeamcProofs.Mach.SelectBranchWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2500000

theorem localCleanOn32 (width : System.Platform.numBits = 32) :
    mach.peephole.peephole_local clean.deref tables 6#u32 mach.X86_REGS .LinuxX86_64 = ok clean := by
  unfold mach.peephole.peephole_local
  rw [tracked, bind_ok]
  conv_lhs => cbv
  rfl

end BeamcProofs.Mach.SelectRefinement.BranchWitness
