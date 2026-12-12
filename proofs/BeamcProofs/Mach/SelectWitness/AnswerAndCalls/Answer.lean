import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectBlock
import BeamcProofs.Mach.SelectCalls

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

private def markFirst (v : U32) : alloc.vec.Vec U32 := zeroMarks.set 0#usize v

private theorem readMark :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) zeroMarks 0#usize =
      ok 0#u32 := by
  apply BeamcProofs.Sim.vec_index_at
  calc
    zeroMarks.val[(0#usize : Usize).val]? =
        (List.replicate 2113 (0#u32 : U32))[(0#usize : Usize).val]? :=
      congrArg (fun xs : List U32 => xs[(0#usize : Usize).val]?) (alloc.vec.Vec.from_val _ _)
    _ = some 0#u32 :=
      List.getElem?_replicate_of_lt (show (0#usize : Usize).val < 2113 by scalar_tac)

private theorem writeMark :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) zeroMarks 0#usize =
      ok (0#u32, markFirst) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  have h := readMark
  rw [alloc.vec.Vec.index_slice_index] at h
  rw [h]
  change Std.bind (ok (0#u32 : U32)) _ = _
  rw [bind_ok]
  rfl

attribute [local cbv_opaque] zeroMarks markFirst

private def emptyLocations : alloc.vec.Vec (Option witness.PhysLoc) :=
  alloc.vec.Vec.from [none] (by scalar_tac)

private def oneValue : Slice ssa.ValId := Slice.from [0#u32] (by scalar_tac)

private theorem stampOneStep :
    mach.stamp_vals_loop.body locations oneValue ⟨zeroMarks, 2#u32⟩ true 0#usize =
      ok (cont (⟨markFirst 2#u32, 2#u32⟩, true, 1#usize)) := by
  have atValue : Slice.index_usize oneValue 0#usize = ok 0#u32 :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have atLoc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option witness.PhysLoc))
      locations (UScalar.cast .Usize (0#u32 : U32)) = ok (some (.Reg 0#u8)) :=
    BeamcProofs.Sim.vec_index_at _ _ _ (by rw [BeamcProofs.Ssa.cast_usize]; rfl)
  have atId : mach.loc_id (.Reg 0#u8) = ok 0#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have bound : (0#usize : Usize) < Slice.len oneValue := by
    change (0#usize : Usize) < 1#usize
    scalar_tac
  have distinct : (0#u32 : U32) ≠ 2#u32 := by decide
  have incr : (0#usize : Usize) + 1#usize = ok 1#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.stamp_vals_loop.body, bound, ite_true, atValue, bind_ok, lift, atLoc,
    atId, readMark, distinct, ite_false, writeMark, incr]
  change Std.bind (ok ((⟨markFirst 2#u32, 2#u32⟩ : mach.Stamp), true)) _ = _
  rw [bind_ok]
  rfl

@[local cbv_eval] private theorem stampOne :
    mach.stamp_vals ⟨zeroMarks, 2#u32⟩ locations oneValue =
      ok (true, ⟨markFirst 2#u32, 2#u32⟩) := by
  unfold mach.stamp_vals mach.stamp_vals_loop
  rw [loop.eq_1]
  change Std.bind (mach.stamp_vals_loop.body _ _ _ _ _) _ = _
  rw [stampOneStep, bind_ok]
  change loop _ ((⟨markFirst 2#u32, 2#u32⟩ : mach.Stamp), true, (1#usize : Usize)) = _
  rw [loop.eq_1]
  have stop : ¬ (1#usize : Usize) < Slice.len oneValue := by
    change ¬ (1#usize : Usize) < 1#usize
    scalar_tac
  simp only [mach.stamp_vals_loop.body, stop, ite_false, bind_ok]

open Lean Meta in
local cbv_simproc ↓ stampWitness (mach.stamp_vals _ _ _) := fun e => do
  let proof := mkConst ``stampOne
  let some (_, lhs, rhs) := (← inferType proof).eq? | return .rfl
  if ← withTransparency .all (isDefEq e lhs) then return .step rhs proof
  return .rfl

private theorem liveRun : lower_rt.compute_liveness func = ok live := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem websRun : lower_rt.bs_webs_lv func live = ok webs := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem locRun : mach.validate_regalloc_w_loop0 func.val_types answerAssignment.frame_size
    answerAssignment.assignments mach.X86_REGS.alloc mach.X86_REGS.falloc func.val_types.len
    emptyLocations (-1)#i64 true false 0#usize = ok (locations, true, false) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

private theorem defsRun :
    mach.validate_regalloc_w_loop1 func.blocks locations true 0#usize = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem interfRun : mach.validate_regalloc_w_loop2 func.id func.mod_atom func.fun_atom
    func.arity func.conv func.param_types func.ret_types func.blocks func.val_types
    live webs Target.LinuxX86_64 locations true 0#usize ⟨zeroMarks, 0#u32⟩ = ok true := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv)

private theorem validateFixture :
    mach.validate_regalloc_w func live webs .LinuxX86_64 answerAssignment = ok (.Ok locations) := by
  have hfunc : core.cmp.PartialEq.ne.trait_default ssa.FuncId.Insts.CoreCmpPartialEqFuncId
      answerAssignment.func func.id = ok false := by
    conv_lhs => cbv
  have hframe : answerAssignment.frame_size % 8#u32 = ok 0#u32 := by rfl
  have hsize : ¬ answerAssignment.frame_size > mach.MAX_SPILL_BYTES := by
    unfold answerAssignment mach.MAX_SPILL_BYTES
    scalar_tac
  have hloc : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      BeamcCore.Mach.witness.PhysLoc.Insts.CoreCloneClone) (alloc.vec.Vec.new (Option witness.PhysLoc))
      func.val_types.len none = ok emptyLocations := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have div : (UScalar.cast .Usize mach.MAX_SPILL_BYTES) / 8#usize = ok 2048#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have add0 : (64#usize : Usize) + 2048#usize = ok 2112#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have add1 : (2112#usize : Usize) + 1#usize = ok 2113#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have same : ((0#u32 : U32) != 0#u32) = false := by decide
  simp only [mach.validate_regalloc_w, mach.reg_info, hfunc, hframe, same, hsize, bind_ok,
    Bool.false_eq_true, ite_false, hloc, locRun, lift, div, add0, add1,
    resizeMarks]
  change Std.bind (mach.validate_regalloc_w_loop1 func.blocks locations true 0#usize) _ = _
  rw [defsRun, bind_ok]
  change Std.bind (mach.validate_regalloc_w_loop2 func.id func.mod_atom func.fun_atom
    func.arity func.conv func.param_types func.ret_types func.blocks func.val_types
    live webs Target.LinuxX86_64 locations true 0#usize ⟨zeroMarks, 0#u32⟩) _ = _
  rw [interfRun, bind_ok]
  rfl

def answerWitnesses : Slice witness.FuncRegAllocWitness :=
  Slice.from [answerAssignment] (by scalar_tac)

private theorem chosenFixture :
    mach.select_regalloc func live webs .LinuxX86_64 answerWitnesses =
      ok (.Ok (answerAssignment, locations, .Witness)) := by
  have found : mach.find_witness answerWitnesses func.id = ok (some 0#usize) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have atZero : Slice.index_usize answerWitnesses 0#usize = ok answerAssignment :=
    BeamcProofs.Sim.slice_index_ok' _ _ _ rfl
  have compact :
      mach.compact_witness_spills func live webs .LinuxX86_64 answerAssignment locations =
        ok (answerAssignment, locations) := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  simp only [mach.select_regalloc, found, bind_ok, atZero, validateFixture, compact]
  rfl

private def answerRaw : alloc.vec.Vec mach.MachOp :=
  fixtureVec [.Label 0#u32, .MovRI 0#u8 687#u64, .Ret]

private def answerClean : alloc.vec.Vec mach.MachOp :=
  fixtureVec [.MovRI 0#u8 687#u64, .Ret]

private def noTables : Slice mach.JumpTable := Slice.from [] (by scalar_tac)

private theorem answerPeephole :
    mach.peephole.run answerRaw.deref noTables 4#u32 mach.X86_REGS .LinuxX86_64 =
      ok (answerClean, noTables, 4#u32) := by
  apply peepholeStable
  all_goals selector_eval

section

attribute [local cbv_opaque] mach.peephole.run

open Lean Meta in
local cbv_simproc ↓ replayAnswerPeephole (mach.peephole.run _ _ _ _ _) := fun e => do
  let proof := mkConst ``answerPeephole
  let some (_, lhs, rhs) := (← inferType proof).eq? | return .rfl
  if ← withTransparency .all (isDefEq e lhs) then return .step rhs proof
  return .rfl

/-- The production selector returns the exact physical function, including its checked allocation. -/
theorem select_answer : mach.select_function answerProgram 0#usize .LinuxX86_64 answerWitnesses
    (Slice.from [true] (by scalar_tac)) true = ok (.Ok answerMach) := by
  have atFn : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      answerProgram.functions 0#usize = ok ⟨func, alloc.vec.Vec.new _⟩ :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  simp only [mach.select_function, mach.select_function_with_match_ctx, mach.select_function_mode,
    atFn, bind_ok, liveRun, websRun, chosenFixture,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

end

/-- The selected immediate is the production encoding of 42. -/
theorem answer_small_encoding :
    beamc_core.abi.encode_small 42#i64 = ok (some 687#u64) := by
  conv_lhs => cbv
  rfl

/-- At the emitted immediate instruction the Mach step writes the encoded result to r0. -/
theorem answer_return_write (m : BeamcProofs.Sim.MState) (atMove : m.pc = 0) :
    BeamcProofs.Sim.MachStep answerMach.ops.val m
      (m.set 0 (687#u64 : U64).bv).adv := by
  apply BeamcProofs.Sim.MachStep.movRI (d := 0#u8) (imm := 687#u64)
  · rw [atMove]
    rfl
  · change (0 : Nat) < 32
    decide

private def answerBlockCode : List mach.MachOp :=
  [.FrameEnter 8#u32, .Label 0#u32, .MovRI 0#u8 687#u64, .FrameExit 8#u32, .Ret]

private def answerBlockEntry : mach.SelectionState :=
  (Aeneas.Std.Option.ofResult (mach.Sel.into_state answerBlockSel)).get (by rfl)

private def answerBlockBody : mach.SelectionState :=
  { answerBlockEntry with
    ops := alloc.vec.Vec.from
      [.FrameEnter 8#u32, .Label 0#u32, .MovRI 0#u8 687#u64] (by scalar_tac) }

private def answerBlockExit : mach.SelectionState :=
  { answerBlockBody with
    cur_k := 1#usize
    ops := alloc.vec.Vec.from answerBlockCode (by simp [answerBlockCode]; scalar_tac) }

private theorem answerBlockEntryParts :
    mach.Sel.into_parts answerBlockSel =
      ok (⟨answerProgram, func, mach.X86_REGS, answerBlockSel.nothrow⟩, answerBlockEntry) := rfl

private theorem answerBlockOrdinary :
    mach.select_instruction_with_state answerProgram func answerBlockSel.nothrow
      answerBlockEntry block.instrs.deref 0#usize = ok (answerBlockBody, .Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem answerBlockSelected :
    mach.select_block answerBlockSel 0#usize block = ok (answerBlockExit, .Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

open BeamcProofs.Sim (MState MachStep machLTS)
open BeamcProofs.Spec.Mach (Star)

/-- The production selector lowers the nonempty answer block, and its emitted
    immediate executes before the return sequence. -/
theorem answer_block_refines (m : MState) (atMove : m.pc = 2) :
    ∃ out last, block.instrs.val = [.ConstSmall 0#u32 42#i64] ∧
      mach.select_block answerBlockSel 0#usize block = ok (out, .Ok ()) ∧
      Star (machLTS out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      out.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = (687#u64 : U64).bv := by
  let wrote := (m.set 0 (687#u64 : U64).bv).adv
  let R := fun (s : mach.SelectionState) (k : Usize) (st : MState) =>
    (k = 0#usize ∧ s = answerBlockEntry ∧ st = m) ∨
      (k = 1#usize ∧ s = answerBlockBody ∧ st = wrote)
  let exitRel := fun (s : mach.SelectionState) (st : MState) =>
    s.ops.val[st.pc]? = some (.FrameExit 8#u32) ∧
      s.ops.val[st.pc + 1]? = some .Ret ∧ st.regs 0 = (687#u64 : U64).bv
  have readFused : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize)
      answerBlockSel.plan.fused 0#usize = ok core.num.Usize.MAX :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  have boundRun : mach.entry_bs_bound answerBlockSel 0#usize = ok none := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have ordinary : ((0#usize : Usize) != core.num.Usize.MAX) = true := by
    rcases System.Platform.numBits_eq with h | h <;> conv_lhs => cbv
  have advance : (0#usize : Usize) + 1#usize = ok 1#usize := by
    rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl
  have withinZero : (0#usize : Usize) < block.instrs.deref.len := by
    change (0#usize : Usize) < 1#usize
    scalar_tac
  have pastOne : ¬ (1#usize : Usize) < block.instrs.deref.len :=
    lt_irrefl (1#usize : Usize)
  have move : MachStep answerBlockExit.ops.val m wrote := by
    apply MachStep.movRI (d := 0#u8) (imm := 687#u64)
    · rw [atMove]
      rfl
    · change (0 : Nat) < 32
      decide
  have exit : exitRel answerBlockExit wrote := by
    have pc : wrote.pc = 3 := by simp [wrote, MState.adv, MState.set, atMove]
    constructor
    · rw [pc]
      rfl
    · constructor
      · rw [pc]
        rfl
      · simp [wrote, MState.adv, MState.set]
  obtain ⟨last, trace, atExit, atRet, value⟩ :=
    sel_block_refines (initial := m) (code := answerBlockExit.ops.val) R exitRel (by
      intro fk bound prelude inputs entry hf hb hp parts
      rw [readFused] at hf
      cases Result.ok_injective hf
      change mach.entry_bs_bound answerBlockSel 0#usize = ok bound at hb
      rw [boundRun] at hb
      cases Result.ok_injective hb
      change prelude = answerBlockSel at hp
      subst prelude
      rw [answerBlockEntryParts] at parts
      cases Result.ok_injective parts
      refine ⟨⟨m, .refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_, ?_, ?_⟩
      · rintro state next k k' st (⟨rfl, rfl, rfl⟩ | ⟨rfl, _, _⟩) within _ step selected
        · rw [advance] at step
          cases Result.ok_injective step
          change mach.select_instruction_with_state answerProgram func answerBlockSel.nothrow
            answerBlockEntry block.instrs.deref 0#usize = ok (next, .Ok ()) at selected
          rw [answerBlockOrdinary] at selected
          cases Result.ok_injective selected
          exact ⟨wrote, .single (e := none) ⟨rfl, move⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
        · exact (pastOne within).elim
      · rintro state k k' st (⟨rfl, _, _⟩ | ⟨rfl, _, _⟩) within skip _
        · exact (skip ordinary).elim
        · exact (pastOne within).elim
      · rintro mid termIn termOut k st (⟨rfl, _, _⟩ | ⟨rfl, _, rfl⟩) done _ _ _
        · exact (done withinZero).elim
        · exact ⟨wrote, .refl _, exit⟩)
      answerBlockSelected
  exact ⟨answerBlockExit, last, rfl, answerBlockSelected, trace, atExit, atRet, value⟩

end BeamcProofs.Mach.SelectRefinement
