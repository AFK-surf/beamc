import BeamcProofs.Mach.SelectBranchWitnessTracked

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2500000

attribute [local cbv_opaque] mach.register_allowed_loop
open scoped BeamcProofs.Mach.SelectRefinement.BranchWitness

private abbrev ri := mach.X86_REGS

theorem spillMaskOn32 (width : System.Platform.numBits = 32) :
    mach.spill_forwarding_registers ri.alloc ri.falloc ri.s0 ri.s1 ri.fs0 =
      ok anyMask := by
  conv_lhs => cbv
  conv_rhs => cbv

end BeamcProofs.Mach.SelectRefinement.BranchWitness
