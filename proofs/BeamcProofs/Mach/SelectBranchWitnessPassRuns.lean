import BeamcProofs.Mach.SelectBranchWitnessSpillMask
import BeamcProofs.Mach.SelectBranchWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 2500000

theorem actual_elision : mach.peephole.elide_fallthrough_jmps raw.deref = ok raw := by
  selector_eval

theorem actual_forwarding :
    mach.forward_spill_loads raw.deref mach.X86_REGS (vec ([] : List (U32 × U64))).deref
      6#u32 tables = ok raw := by
  unfold mach.forward_spill_loads
  rw [spillMask, bind_ok]
  selector_eval

theorem barriers :
    mach.target_barriers .LinuxX86_64 clean = ok (vec finalRows (by unfold finalRows; scalar_tac)) := by
  selector_eval

end BeamcProofs.Mach.SelectRefinement.BranchWitness
