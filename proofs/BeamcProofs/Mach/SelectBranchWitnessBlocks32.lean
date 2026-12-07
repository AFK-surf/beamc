import BeamcProofs.Mach.SelectBranchWitnessBlockOutput

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2500000

/-- Kernel reduction of the fixture on a 32-bit host. -/
theorem blockOutputOn32 (width : System.Platform.numBits = 32) :
    selectBlockOutput prologue = ok blockOutput := by
  conv_lhs => cbv
  conv_rhs => cbv

end BeamcProofs.Mach.SelectRefinement.BranchWitness
