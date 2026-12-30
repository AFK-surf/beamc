import BeamcProofs.Mach.SelectBranchWitnessAlloc
import BeamcProofs.Mach.SelectBranchWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

private def clear : alloc.vec.Vec Bool := vec [false, false, false, false]

def plan : mach.Plan :=
  { consts := vec [none, none, none, none]
    lit_idx := vec [none, none, none, none]
    skip_def := clear
    small := clear
    bs_raw_into := vec [core.num.U32.MAX, core.num.U32.MAX, core.num.U32.MAX, core.num.U32.MAX]
    unbox_noop := clear
    raw_pos := clear
    fused := vec [core.num.Usize.MAX, core.num.Usize.MAX, core.num.Usize.MAX]
    npred := vec [0#u32, 1#u32, 1#u32]
    last_pred := vec [core.num.Usize.MAX, 0#usize, 0#usize]
    box_skip := clear
    box_zero_alloc := clear
    box_src := vec [core.num.U32.MAX, core.num.U32.MAX, core.num.U32.MAX, core.num.U32.MAX] }

theorem planRun :
    mach.make_plan subtractFunc webs subtractLocs .LinuxX86_64 subtractProgram.literals.deref false =
      ok plan := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> (conv_rhs => cbv)

end BeamcProofs.Mach.SelectRefinement.BranchWitness
