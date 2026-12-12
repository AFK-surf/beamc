import BeamcProofs.Mach.SelectBranchWitnessFrameInputs
import BeamcProofs.Mach.SelectBranchWitnessPrologue
import BeamcProofs.Mach.SelectBranchWitnessRegisters
import BeamcProofs.Mach.SelectBranchWitnessSelected
import BeamcProofs.Mach.SelectBranchWitnessPipeline
import BeamcProofs.Mach.SelectBranchWitnessPassRuns
import BeamcProofs.Mach.SafepointOwners

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 2500000

def machine : mach.PhysMachFunction :=
  { id := 0#u32, mod_atom := 0#u32, fun_atom := 1#u32, arity := 3#u16
    nparams := 3#u32, nrets := 1#u32, frame_size := 0#u32, saved_csr_mask := 0#u8, num_labels := 6#u32
    ops := vec finalRows (by unfold finalRows; scalar_tac)
    jump_tables := vec [], safepoints := vec [], safepoint_owners := vec []
    regalloc := subtractAssignment, regalloc_source := .Witness, prims := vec [] }

private theorem frameBound : (8#u32 : U32) ≤ mach.MAX_FRAME_BYTES := by
  unfold mach.MAX_FRAME_BYTES
  scalar_tac

private theorem stackAdd :
    subtractAssignment.frame_size + 0#u32 = ok (0#u32 : U32) := by selector_eval

theorem webMultiply : 32#u32 * webs.count = ok (0#u32 : U32) := by selector_eval

theorem saturatingZero :
    core.num.U32.saturating_add 0#u32 0#u32 = 0#u32 := by
  conv_lhs => cbv
  rfl

private theorem firstRet : Slice.index_usize mach.X86_REGS.rets 0#usize = ok 0#u8 := by selector_eval

private theorem propagateRun :
    mach.append_propagation mergedOps false 3#u32 0#u8 8#u32 = ok mergedOps := rfl

private theorem omitRun :
    mach.omit_safepoints mergedOps.deref_mut.1 (vec []) (vec ([] : List U32)).deref =
      ok (mergedOps.deref_mut.1, vec []) := by
  selector_eval

theorem frameOpsRun :
    mach.finish_frame_ops .LinuxX86_64 0#u32 0#u8 8#u32 mergedOps = ok (0#u32, raw) := by
  selector_eval

private theorem blockCount : UScalar.cast .U32 subtractFunc.blocks.len = 3#u32 := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem paramCount : UScalar.cast .U32 subtractFunc.param_types.len = 3#u32 := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem retCount : UScalar.cast .U32 subtractFunc.ret_types.len = 1#u32 := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

/-- The actual entry point consumes the certified initialization and
    postprocessing results in the order of the extracted binds. -/
theorem selected_function :
    mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses flags false =
      ok (.Ok machine) := by
  simp only [mach.select_function, mach.select_function_with_match_ctx,
    atFunction, subtractLiveRun, subtractWebsRun, allocateSubtract,
    bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind (mach.make_plan subtractFunc webs subtractLocs .LinuxX86_64
    subtractProgram.literals.deref false) _ = _
  rw [planRun, bind_ok, phantomRun, bind_ok, recolorRun, bind_ok]
  change Std.bind (mach.saved_csr_mask_for_locs .LinuxX86_64 subtractLocs) _ = _
  rw [savedCsrRun, bind_ok, entryRedsRun, bind_ok]
  rw [savesRun, bind_ok]
  change Std.bind (subtractAssignment.frame_size + 0#u32) _ = _
  rw [stackAdd, bind_ok, stackAllocRun, bind_ok]
  simp only [lift, saturatingZero, bind_ok, webMultiply, frameRun, mach.require,
    ite_eq_left (decide_eq_true frameBound)]
  change Std.bind (mach.map_safepoints ⟨subtractFunc, vec []⟩ .LinuxX86_64 plan.consts.deref
    plan.raw_pos.deref phantoms.deref webs 0#u32 subtractLocs initial.save_off.deref 8#u32 0#u8 false) _ = _
  simp only [mapPointsRun, bind_ok, webLocRun,
    mach.reg_info, blockCount, blockLiveRun]
  rw [BeamcProofs.Mach.safepoint_owner_table_empty, bind_ok]
  change Std.bind (mach.emit_function_prologue initial) _ = _
  rw [prologueRun, bind_ok]
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue 0#usize)) _ = _
  rw [bind_ok]
  change Std.bind (mach.safepoint_block_offsets subtractFunc.blocks.len
    ((vec [] : alloc.vec.Vec lower_rt.Safepoint).deref)) _ = _
  rw [offsetsRun, bind_ok]
  change Std.bind (mach.select_function_blocks prologue subtractLive offsets 0#usize) _ = _
  simp only [selectBlocksRun, bind_ok, selectedMerge, firstRet, selectedPropagation,
    selectedPropagationLabel, propagateRun, selectedSkipped, selectedRejoin, selectedTables,
    selectedLabels, selectedPrimitives, selectedOwners]
  change Std.bind (mach.safepoint_owners_match (alloc.vec.Vec.new U64).deref
    (alloc.vec.Vec.new lower_rt.Safepoint).deref) _ = _
  rw [BeamcProofs.Mach.safepoint_owners_match_empty, bind_ok]
  simp only [ite_true]
  change Std.bind (mach.omit_safepoints mergedOps.deref_mut.1 (vec [])
    (vec ([] : List U32)).deref) _ = _
  rw [omitRun, bind_ok]
  change Std.bind (mach.retained_safepoint_owners (alloc.vec.Vec.new U64).deref
    (alloc.vec.Vec.new U32).deref) _ = _
  rw [BeamcProofs.Mach.retained_safepoint_owners_empty, bind_ok]
  rw [if_neg (by decide)]
  change Std.bind (mach.finish_frame_ops .LinuxX86_64 0#u32 0#u8 8#u32 mergedOps) _ = _
  rw [frameOpsRun, bind_ok]
  change Std.bind (mach.peephole.elide_fallthrough_jmps raw.deref) _ = _
  rw [actual_elision, bind_ok]
  change Std.bind (mach.forward_spill_loads raw.deref mach.X86_REGS
    (vec ([] : List (U32 × U64))).deref 6#u32 tables) _ = _
  rw [actual_forwarding, bind_ok]
  change Std.bind (mach.peephole.run raw.deref tables 6#u32 mach.X86_REGS .LinuxX86_64) _ = _
  rw [actual_peephole, bind_ok]
  change Std.bind (mach.target_barriers .LinuxX86_64 clean) _ = _
  simp only [barriers, bind_ok, paramCount, retCount]
  rfl

end BeamcProofs.Mach.SelectRefinement.BranchWitness
