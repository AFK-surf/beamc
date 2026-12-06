import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Mach.SelectLocalWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option cbv.maxSteps 2000000

theorem threadRaw :
    mach.peephole.thread_jumps raw.deref tables 4#u32 = ok (false, raw.deref, tables) := by
  selector_eval

theorem threadClean :
    mach.peephole.thread_jumps clean.deref tables 4#u32 = ok (false, clean.deref, tables) := by
  selector_eval

theorem simplifyRaw :
    mach.peephole.simplify_cfg raw.deref tables 4#u32 = ok (clean, true) := by
  selector_eval

theorem simplifyClean :
    mach.peephole.simplify_cfg clean.deref tables 4#u32 = ok (clean, false) := by
  selector_eval

end BeamcProofs.Mach.SelectRefinement.LocalWitness
