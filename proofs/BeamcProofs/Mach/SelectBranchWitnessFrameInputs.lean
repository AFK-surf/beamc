import BeamcProofs.Mach.SelectBranchWitnessContext

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2400000

theorem stackAllocRun : mach.stack_alloc_bytes subtractFunc = ok 0#u32 := by
  selector_eval

theorem frameRun : mach.frame_size_for_csr .LinuxX86_64 0#u32 0#u8 = ok 8#u32 := by
  selector_eval

theorem mapPointsRun :
    mach.map_safepoints ⟨subtractFunc, vec []⟩ .LinuxX86_64 plan.consts.deref plan.raw_pos.deref
      phantoms.deref webs 0#u32 subtractLocs initial.save_off.deref 8#u32 0#u8 false = ok (.Ok (vec [])) := by
  selector_eval

theorem webLocRun :
    mach.web_locations webs subtractLocs subtractFunc.val_types.len = ok (vec []) := by
  selector_eval

theorem offsetsRun :
    mach.safepoint_block_offsets subtractFunc.blocks.len
      ((vec [] : alloc.vec.Vec lower_rt.Safepoint).deref) =
      ok (vec [0#u32, 0#u32, 0#u32, 0#u32]) := by
  selector_eval

theorem blockLiveRun : lower_rt.BlockLive.empty = ok initial.det := rfl

end BeamcProofs.Mach.SelectRefinement.BranchWitness
