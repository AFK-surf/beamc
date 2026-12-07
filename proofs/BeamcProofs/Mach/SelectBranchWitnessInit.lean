import BeamcProofs.Mach.SelectFunction
import BeamcProofs.Mach.SelectBranchWitnessContext

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 2500000

theorem initRun :
    selectFunctionInit subtractProgram 0#usize .LinuxX86_64 subtractWitnesses flags false =
      ok (initial, subtractLive, offsets, vec []) := by
  simp only [selectFunctionInit, atFunction, bind_ok, subtractLiveRun, subtractWebsRun, allocateSubtract]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> (conv_rhs => cbv)

end BeamcProofs.Mach.SelectRefinement.BranchWitness
