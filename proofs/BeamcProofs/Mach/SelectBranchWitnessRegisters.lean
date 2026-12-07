import BeamcProofs.Mach.SelectBranchWitnessContext

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2400000

private def phantoms : alloc.vec.Vec Bool := vec [false, false, false, false]

theorem phantomRun : mach.phantom_values subtractFunc plan = ok phantoms := by
  selector_eval

theorem recolorRun :
    mach.recolor subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment subtractLocs
      phantoms.deref = ok (subtractAssignment, subtractLocs) := by
  selector_eval

theorem savedCsrRun :
    mach.saved_csr_mask_for_locs .LinuxX86_64 subtractLocs = ok 0#u8 := by
  selector_eval

theorem entryRedsRun : mach.can_elide_entry_reds subtractFunc plan.consts.deref = ok false := by
  selector_eval

theorem savesRun :
    mach.plan_save_area subtractFunc subtractLive plan.consts.deref webs .LinuxX86_64 subtractLocs
      subtractAssignment.frame_size false = ok (initial.save_off, 0#u32) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> (conv_rhs => cbv)

end BeamcProofs.Mach.SelectRefinement.BranchWitness
