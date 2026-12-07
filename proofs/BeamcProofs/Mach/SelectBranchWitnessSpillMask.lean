import BeamcProofs.Mach.SelectBranchWitnessSpillMask32

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2500000

attribute [local cbv_opaque] mach.register_allowed_loop
open scoped BeamcProofs.Mach.SelectRefinement.BranchWitness

private abbrev ri := mach.X86_REGS

theorem spillMask :
    mach.spill_forwarding_registers ri.alloc ri.falloc ri.s0 ri.s1 ri.fs0 =
      ok anyMask := by
  rcases System.Platform.numBits_eq with h | h
  · exact spillMaskOn32 h
  · conv_lhs => cbv
    conv_rhs => cbv

end BeamcProofs.Mach.SelectRefinement.BranchWitness
