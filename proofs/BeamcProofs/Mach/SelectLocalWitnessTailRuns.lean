import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Mach.SelectLocalWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option cbv.maxSteps 2000000

theorem tailsRaw :
    mach.peephole.merge_tails raw.deref tables 4#u32 .LinuxX86_64 = ok ((raw, false), 4#u32) := by
  selector_eval

theorem tailsClean :
    mach.peephole.merge_tails clean.deref tables 4#u32 .LinuxX86_64 = ok ((clean, false), 4#u32) := by
  selector_eval

theorem actual_elision : mach.peephole.elide_fallthrough_jmps raw.deref = ok raw := by
  selector_eval

theorem actual_forwarding :
    mach.forward_spill_loads raw.deref mach.X86_REGS (vec ([] : List (U32 × U64))).deref
      4#u32 tables = ok raw := by
  selector_eval

end BeamcProofs.Mach.SelectRefinement.LocalWitness
