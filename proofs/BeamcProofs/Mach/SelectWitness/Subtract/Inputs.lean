import BeamcProofs.Mach.SelectWitness.Fixtures

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation BeamcProofs.Mach.SelectRefinement.WitnessFixture

def SubtractFixture.subtractEntry : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.from [0#u32, 1#u32, 2#u32] (by scalar_tac), alloc.vec.Vec.new _,
    .Branch 0#u32 1#u32 (alloc.vec.Vec.new _) 2#u32 (alloc.vec.Vec.new _)⟩

open SubtractFixture

private def subtractYes : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Sub 3#u32 1#u32 2#u32 none] (by scalar_tac),
    .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac))⟩

private def subtractNo : ssa.SsaBlock :=
  ⟨2#u32, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))⟩

def SubtractFixture.subtractFunc : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 3#u16, .UnboxedWorker,
    alloc.vec.Vec.from [.Bool, .I64, .I64] (by scalar_tac),
    alloc.vec.Vec.from [.I64] (by scalar_tac),
    alloc.vec.Vec.from [subtractEntry, subtractYes, subtractNo] (by scalar_tac),
    alloc.vec.Vec.from [.Bool, .I64, .I64, .I64] (by scalar_tac)⟩

def subtractProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "subtract_if"] (by scalar_tac),
    alloc.vec.Vec.from [⟨subtractFunc, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

def subtractAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from
    [(0#u32, .Reg 1#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 2#u8), (3#u32, .Reg 1#u8)]
    (by scalar_tac)⟩

def subtractWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [subtractAssignment] (by scalar_tac)

def SubtractFixture.subtractLive : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from [0#u32, 0#u32, 2#u32, 3#u32] (by scalar_tac),
    alloc.vec.Vec.from [1#u32, 2#u32, 1#u32] (by scalar_tac)⟩

private def subtractLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 1#u8), some (.Reg 0#u8), some (.Reg 2#u8), some (.Reg 1#u8)]
    (by scalar_tac)

theorem SubtractFixture.subtractLiveRun : lower_rt.compute_liveness subtractFunc = ok subtractLive := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem SubtractFixture.subtractWebsRun : lower_rt.bs_webs_lv subtractFunc subtractLive = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem subtractInterference : mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs Target.LinuxX86_64 subtractLocs true 0#usize
    ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private def subtractEmptyLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [none, none, none, none] (by scalar_tac)

private theorem validateSubtract :
    mach.validate_regalloc_w subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment =
      ok (.Ok subtractLocs) := by
  have idCheck : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      subtractAssignment.func subtractFunc.id = ok false := by conv_lhs => cbv
  have frameAligned : subtractAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have frameFits : ¬ subtractAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold subtractAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have init : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      subtractFunc.val_types.len none = ok subtractEmptyLocs := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have divided : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have covered : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sized : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sorted : mach.validate_regalloc_w_loop0 subtractFunc.val_types subtractAssignment.frame_size
      subtractAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc subtractFunc.val_types.len
      subtractEmptyLocs (-1)#i64 true false 0#usize = ok (subtractLocs, true, false) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have defs : mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractLocs true 0#usize =
      ok true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have zero : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, idCheck, frameAligned, zero, frameFits, bind_ok,
    Bool.false_eq_true, ite_false, init, sorted, lift, divided, covered, sized, resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractLocs true 0#usize) _ = _
  rw [defs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs Target.LinuxX86_64 subtractLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, subtractInterference, bind_ok]
  rfl

theorem SubtractFixture.allocateSubtract :
    mach.select_regalloc subtractFunc subtractLive webs .LinuxX86_64 subtractWitnesses =
      ok (.Ok (subtractAssignment, subtractLocs, .Witness)) := by
  have found : mach.find_witness subtractWitnesses subtractFunc.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have read : Slice.index_usize subtractWitnesses 0#usize = ok subtractAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment subtractLocs =
        ok (subtractAssignment, subtractLocs) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, read, validateSubtract, compact]
  rfl

private def subtractFinal : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from
    [(0#u32, .Reg 1#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 2#u8), (3#u32, .Reg 0#u8)]
    (by scalar_tac)⟩

def SubtractFixture.subtractFinalLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [some (.Reg 1#u8), some (.Reg 0#u8), some (.Reg 2#u8), some (.Reg 0#u8)]
    (by scalar_tac)

private theorem subtractFinalInterference : mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs Target.LinuxX86_64 subtractFinalLocs true 0#usize
    ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private theorem validateFinal :
    mach.validate_regalloc_w subtractFunc subtractLive webs .LinuxX86_64 subtractFinal =
      ok (.Ok subtractFinalLocs) := by
  have idCheck : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      subtractFinal.func subtractFunc.id = ok false := by conv_lhs => cbv
  have frameAligned : subtractFinal.frame_size % 8#u32 = ok 0#u32 := by rfl
  have frameFits : ¬ subtractFinal.frame_size > mach.MAX_SPILL_BYTES := by
    unfold subtractFinal mach.MAX_SPILL_BYTES
    scalar_tac
  have init : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      subtractFunc.val_types.len none = ok subtractEmptyLocs := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have divided : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have covered : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sized : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sorted : mach.validate_regalloc_w_loop0 subtractFunc.val_types subtractFinal.frame_size
      subtractFinal.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc subtractFunc.val_types.len
      subtractEmptyLocs (-1)#i64 true false 0#usize = ok (subtractFinalLocs, true, false) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have defs : mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractFinalLocs true 0#usize =
      ok true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have zero : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, idCheck, frameAligned, zero, frameFits, bind_ok,
    Bool.false_eq_true, ite_false, init, sorted, lift, divided, covered, sized, resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 subtractFunc.blocks subtractFinalLocs true 0#usize) _ = _
  rw [defs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 subtractFunc.id subtractFunc.mod_atom subtractFunc.fun_atom
    subtractFunc.arity subtractFunc.conv subtractFunc.param_types subtractFunc.ret_types subtractFunc.blocks
    subtractFunc.val_types subtractLive webs Target.LinuxX86_64 subtractFinalLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, subtractFinalInterference, bind_ok]
  rfl

attribute [local cbv_opaque] mach.try_recolor

private theorem trySubtractFinal (ri : mach.RegInfo) (phantom : Slice Bool)
    (value : ssa.ValId) (reg : U8) (tries : Usize) :
    mach.try_recolor subtractFunc subtractLive webs .LinuxX86_64 ri subtractFinalLocs phantom
      value reg 0#u32 tries = ok (some (subtractFinal, subtractFinalLocs), tries) := by
  have witnessRun : mach.witness_of subtractFunc 0#u32 subtractFinalLocs = ok subtractFinal := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.try_recolor, witnessRun, bind_ok, validateFinal]

section

-- The only recoloring candidate for this fixture puts the subtraction result
-- in r0. The kernel checks the applied equality against the original call.
open Lean Meta in
local cbv_simproc ↓ trySubtractRecolor (mach.try_recolor _ _ _ _ _ _ _ _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let proof := mkAppN (mkConst ``trySubtractFinal) #[args[4]!, args[6]!, args[7]!, args[8]!, args[10]!]
  let some (_, _, rhs) := (← inferType proof).eq? | return .rfl
  return .step rhs proof

theorem SubtractFixture.recolorSubtract (phantom : Slice Bool) :
    mach.recolor subtractFunc subtractLive webs .LinuxX86_64 subtractAssignment subtractLocs phantom =
      ok (subtractFinal, subtractFinalLocs) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals
    (conv_lhs => cbv)
    (conv_lhs => cbv)
    rfl

end

def subtractMach : mach.PhysMachFunction :=
  { id := 0#u32, mod_atom := 0#u32, fun_atom := 1#u32, arity := 3#u16
    nparams := 3#u32, nrets := 1#u32, frame_size := 0#u32, saved_csr_mask := 0#u8, num_labels := 6#u32
    ops := alloc.vec.Vec.from
      [.MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .CmpRI 1#u8 0#i32,
        .Jcc .Ne 1#u32, .Ret, .Trap, .Label 1#u32,
        .AluRR .Sub 0#u8 2#u8, .Ret, .Trap]
      (by scalar_tac)
    jump_tables := alloc.vec.Vec.new _, safepoints := alloc.vec.Vec.new _
    regalloc := subtractFinal, regalloc_source := .Witness, prims := alloc.vec.Vec.new _ }

def SubtractFixture.subtractPlan : mach.Plan :=
  let falseRows := fixtureVec [false, false, false, false]
  let noFuse := core.num.Usize.MAX
  let noRaw := core.num.U32.MAX
  { consts := fixtureVec [none, none, none, none]
    lit_idx := fixtureVec [none, none, none, none]
    skip_def := falseRows
    small := falseRows
    bs_raw_into := fixtureVec [noRaw, noRaw, noRaw, noRaw]
    unbox_noop := falseRows
    raw_pos := falseRows
    fused := fixtureVec [noFuse, noFuse, noFuse]
    npred := fixtureVec [0#u32, 1#u32, 1#u32]
    last_pred := fixtureVec [noFuse, 0#usize, 0#usize]
    box_skip := falseRows
    box_zero_alloc := falseRows
    box_src := fixtureVec [noRaw, noRaw, noRaw, noRaw] }

theorem SubtractFixture.subtractPlanRun :
    mach.make_plan subtractFunc webs subtractLocs .LinuxX86_64 subtractProgram.literals.deref false =
      ok subtractPlan := by fixture_run

end BeamcProofs.Mach.SelectRefinement
