import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Mach.SelectLocalWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option cbv.maxSteps 2000000

theorem localRaw :
    mach.peephole.peephole_local raw.deref tables 4#u32 mach.X86_REGS .LinuxX86_64 = ok raw := by
  selector_eval

theorem localClean :
    mach.peephole.peephole_local clean.deref tables 4#u32 mach.X86_REGS .LinuxX86_64 = ok clean := by
  selector_eval

end BeamcProofs.Mach.SelectRefinement.LocalWitness
