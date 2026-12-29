import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectFunction

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation BeamcProofs.Mach.SelectRefinement.WitnessFixture

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

def SwitchFixture.switchArms : List (I32 × U32) :=
  [(31#i32, 1#u32), (47#i32, 2#u32), (63#i32, 3#u32)]

open SwitchFixture

def SwitchFixture.switchCases : alloc.vec.Vec ssa.SwitchCase :=
  alloc.vec.Vec.from
    [⟨.Small 1#i64, 1#u32, alloc.vec.Vec.new _⟩,
     ⟨.Small 2#i64, 2#u32, alloc.vec.Vec.new _⟩,
     ⟨.Small 3#i64, 3#u32, alloc.vec.Vec.new _⟩] (by scalar_tac)

def SwitchFixture.switchTerm : ssa.SsaTerm :=
  .Switch 0#u32 .Exact switchCases 4#u32 (alloc.vec.Vec.new _)

private def switchEntry : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.from [0#u32] (by scalar_tac), alloc.vec.Vec.new _, switchTerm⟩

private def switchReturn (id : U32) (value : I64) : ssa.SsaBlock :=
  ⟨id, alloc.vec.Vec.new _, alloc.vec.Vec.from [.ConstSmall id value] (by scalar_tac),
    .Return (alloc.vec.Vec.from [id] (by scalar_tac))⟩

def SwitchFixture.switchFunc : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 1#u32, 1#u16, .Boxed, alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [switchEntry, switchReturn 1#u32 10#i64, switchReturn 2#u32 20#i64,
      switchReturn 3#u32 30#i64, switchReturn 4#u32 40#i64] (by scalar_tac),
    alloc.vec.Vec.from [.Term, .Term, .Term, .Term, .Term] (by scalar_tac)⟩

def switchProgram : lower_rt.LowProgram :=
  ⟨alloc.vec.Vec.from ["m", "dispatch"] (by scalar_tac),
    alloc.vec.Vec.from [⟨switchFunc, alloc.vec.Vec.new _⟩] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

def SwitchFixture.switchAssignment : witness.FuncRegAllocWitness :=
  ⟨0#u32, 0#u32, alloc.vec.Vec.from
    [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 0#u8),
      (3#u32, .Reg 0#u8), (4#u32, .Reg 0#u8)] (by scalar_tac)⟩

def switchWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [switchAssignment] (by scalar_tac)

private def switchNothrow : Slice Bool := Slice.from [true] (by scalar_tac)

def SwitchFixture.switchLive : lower_rt.Liveness :=
  ⟨alloc.vec.Vec.from (List.replicate 6 0#u32) (by simp; scalar_tac), alloc.vec.Vec.new _⟩

theorem SwitchFixture.switchLiveRun : lower_rt.compute_liveness switchFunc = ok switchLive := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

theorem SwitchFixture.switchWebsRun : lower_rt.bs_webs_lv switchFunc switchLive = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem SwitchFixture.switchAtFunction :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      switchProgram.functions 0#usize = ok ⟨switchFunc, alloc.vec.Vec.new _⟩ :=
  BeamcProofs.Sim.vec_index_at _ _ _ rfl

private def switchLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from (List.replicate 5 (some (.Reg 0#u8))) (by simp; scalar_tac)

private def switchEmptyLocs : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from (List.replicate 5 none) (by simp; scalar_tac)

private theorem switchInterference : mach.validate_regalloc_w_loop2 switchFunc.id switchFunc.mod_atom switchFunc.fun_atom
    switchFunc.arity switchFunc.conv switchFunc.param_types switchFunc.ret_types switchFunc.blocks
    switchFunc.val_types switchLive webs Target.LinuxX86_64 switchLocs true 0#usize
    ⟨regMarks 0#u32 0#u32 0#u32, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv

private theorem validateSwitch :
    mach.validate_regalloc_w switchFunc switchLive webs .LinuxX86_64 switchAssignment =
      ok (.Ok switchLocs) := by
  have idCheck : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      switchAssignment.func switchFunc.id = ok false := by conv_lhs => cbv
  have frameAligned : switchAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have frameFits : ¬ switchAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold switchAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have init : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      switchFunc.val_types.len none = ok switchEmptyLocs := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have divided : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have covered : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sized : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have sorted : mach.validate_regalloc_w_loop0 switchFunc.val_types switchAssignment.frame_size
      switchAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc switchFunc.val_types.len
      switchEmptyLocs (-1)#i64 true false 0#usize = ok (switchLocs, true, false) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have defs : mach.validate_regalloc_w_loop1 switchFunc.blocks switchLocs true 0#usize =
      ok true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have zero : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, idCheck, frameAligned, zero, frameFits, bind_ok,
    Bool.false_eq_true, ite_false, init, sorted, lift, divided, covered, sized, resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 switchFunc.blocks switchLocs true 0#usize) _ = _
  rw [defs, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 switchFunc.id switchFunc.mod_atom switchFunc.fun_atom
    switchFunc.arity switchFunc.conv switchFunc.param_types switchFunc.ret_types switchFunc.blocks
    switchFunc.val_types switchLive webs Target.LinuxX86_64 switchLocs true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [clearRegMarks, switchInterference, bind_ok]
  rfl

theorem SwitchFixture.allocateSwitch :
    mach.select_regalloc switchFunc switchLive webs .LinuxX86_64 switchWitnesses =
      ok (.Ok (switchAssignment, switchLocs, .Witness)) := by
  have found : mach.find_witness switchWitnesses switchFunc.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have read : Slice.index_usize switchWitnesses 0#usize = ok switchAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills switchFunc switchLive webs .LinuxX86_64 switchAssignment switchLocs =
        ok (switchAssignment, switchLocs) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, read, validateSwitch, compact]
  rfl

def SwitchFixture.switchRun := mach.select_function switchProgram 0#usize .LinuxX86_64
  switchWitnesses switchNothrow false

private def switchPlan : mach.Plan :=
  let falseRows := fixtureVec [false, false, false, false, false]
  let noFuse := core.num.Usize.MAX
  let noRaw := core.num.U32.MAX
  { consts := fixtureVec [none, some 175#u64, some 335#u64, some 495#u64, some 655#u64]
    lit_idx := fixtureVec [none, none, none, none, none]
    skip_def := fixtureVec [false, true, true, true, true]
    small := falseRows
    bs_raw_into := fixtureVec [noRaw, noRaw, noRaw, noRaw, noRaw]
    unbox_noop := falseRows
    raw_pos := falseRows
    fused := fixtureVec [noFuse, noFuse, noFuse, noFuse, noFuse]
    npred := fixtureVec [0#u32, 1#u32, 1#u32, 1#u32, 1#u32]
    last_pred := fixtureVec [noFuse, 0#usize, 0#usize, 0#usize, 0#usize]
    box_skip := falseRows
    box_zero_alloc := falseRows
    box_src := fixtureVec [noRaw, noRaw, noRaw, noRaw, noRaw] }

theorem SwitchFixture.switchPlanRun :
    mach.make_plan switchFunc webs switchLocs .LinuxX86_64 switchProgram.literals.deref false =
      ok switchPlan := by fixture_run

def SwitchFixture.switchStart : mach.Sel :=
  { answerBlockSel with
    prog := switchProgram, f := switchFunc, locs := switchLocs, plan := switchPlan
    ops := alloc.vec.Vec.new _, next_label := 5#u32, compact_cold := false, entry_match_ctx := 0#u64
    save_off := alloc.vec.Vec.from (List.replicate 64 (-1)#i32) (by simp; scalar_tac) }

def SwitchFixture.switchOffsets : Slice U32 :=
  Slice.from ([0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32]) (by scalar_tac)

theorem SwitchFixture.switchInitRun :
    selectFunctionInit switchProgram 0#usize .LinuxX86_64 switchWitnesses switchNothrow false =
      ok (switchStart, switchLive, switchOffsets, alloc.vec.Vec.new _) := by
  simp only [selectFunctionInit, switchAtFunction, bind_ok, switchLiveRun, switchWebsRun, allocateSwitch]
  conv_lhs =>
    arg 1
    change ok (switchAssignment, switchLocs, mach.RegAllocSource.Witness)
  rw [bind_ok, switchPlanRun, bind_ok]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

def SwitchFixture.switchGrowHot : List mach.MachOp :=
  [.Lea 10#u8 4#u8 (-40)#i32, .Load 11#u8 15#u8 abi.CTX_OFF_STACK_LIMIT,
   .CmpRR 10#u8 11#u8, .Jcc .Ult 6#u32, .Label 7#u32]

def SwitchFixture.switchPrologue : mach.Sel :=
  { switchStart with
    ops := fixtureVec (switchGrowHot ++ [.FrameEnter 8#u32, .MovRR 0#u8 7#u8])
      (by change 7 ≤ Usize.max; scalar_tac)
    cold := fixtureVec [.Label 6#u32, .GrowStack 8#u32, .Jmp 7#u32]
    next_label := 8#u32
    propagate := 5#u32 }

theorem SwitchFixture.switchPrologueChosen :
    mach.emit_function_prologue switchStart = ok (.Ok 0#usize, switchPrologue) := by
  fixture_run

end BeamcProofs.Mach.SelectRefinement
