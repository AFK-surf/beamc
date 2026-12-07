import BeamcProofs.Mach.SelectBranchWitnessBlocks32

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2500000

theorem blockOutputRun : selectBlockOutput prologue = ok blockOutput := by
  rcases System.Platform.numBits_eq with h | h
  · exact blockOutputOn32 h
  · conv_lhs => cbv
    conv_rhs => cbv

end BeamcProofs.Mach.SelectRefinement.BranchWitness
