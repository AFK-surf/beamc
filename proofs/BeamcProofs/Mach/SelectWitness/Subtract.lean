import BeamcProofs.Mach.SelectWitness.Subtract.Blocks
import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectFunctionCfg
import BeamcProofs.Mach.SelectCfg
import BeamcProofs.Mach.SelectEdges
import BeamcProofs.Mach.SelectArith
import BeamcProofs.Mach.SelectFinal

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation BeamcProofs.Mach.SelectRefinement.WitnessFixture

section

attribute [local cbv_opaque] mach.recolor

open Lean Meta in
local cbv_simproc ↓ recolorSubtractFixture (mach.recolor _ _ _ _ _ _ _) := fun e => do
  let proof := mkApp (mkConst ``recolorSubtract) e.getAppArgs[6]!
  let some (_, _, rhs) := (← inferType proof).eq? | return .rfl
  return .step rhs proof

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags)
open BeamcProofs.Spec.Mach (Star)

/-- From PC zero, both emitted paths reach Ret. Register 7 is the Boolean argument, and
    registers 6 and 2 hold the left and right I64 arguments. -/
theorem subtract_if_returns (m : MState) (entry : m.pc = 0) :
    ∃ last, Star (machLTS subtractMach.ops.val) m [] last ∧
      subtractMach.ops.val[last.pc]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  let a := (m.set 1 (m.regs 7)).adv
  let b := (a.set 0 (a.regs 6)).adv
  let tested := (b.setFlags (some (b.regs 1, 0))).adv
  have enter0 : MachStep subtractMach.ops.val m a := by
    apply MachStep.movRR (d := 1#u8) (s := 7#u8)
    · rw [entry]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have enter1 : MachStep subtractMach.ops.val a b := by
    apply MachStep.movRR (d := 0#u8) (s := 6#u8)
    · show subtractMach.ops.val[m.pc + 1]? = _
      rw [entry]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have compare : MachStep subtractMach.ops.val b tested := by
    apply MachStep.cmpRI (a := 1#u8) (imm := 0#i32)
    · show subtractMach.ops.val[m.pc + 1 + 1]? = _
      rw [entry]
      rfl
    · unfold BeamcProofs.Sim.IsGpr
      decide
  have atJcc : subtractMach.ops.val[tested.pc]? = some (.Jcc .Ne 1#u32) := by
    show subtractMach.ops.val[m.pc + 1 + 1 + 1]? = _
    rw [entry]
    rfl
  have flags : tested.condition .Ne = some (decide (m.regs 7 ≠ 0#64)) := by
    simp [tested, b, a, MState.condition, MState.set, MState.setFlags, MState.adv, cmpCond]
  by_cases zero : m.regs 7 = 0#64
  · let last := tested.adv
    have pass : MachStep subtractMach.ops.val tested last :=
      MachStep.jccNot atJcc (by simp [flags, zero])
    refine ⟨last, stepQuiet enter0 (stepQuiet enter1 (stepQuiet compare (stepQuiet pass
      (.refl _)))), ?_, ?_⟩
    · show subtractMach.ops.val[m.pc + 1 + 1 + 1 + 1]? = _
      rw [entry]
      rfl
    · simp [last, tested, b, a, MState.set, MState.adv, MState.setFlags, zero]
  · let label := tested.goto 6
    let body := label.adv
    let last := ((body.set 0 (body.regs 0 - body.regs 2)).setFlags
      (some (body.regs 0, body.regs 2))).adv
    have found : LabelAt subtractMach.ops.val 1#u32 6 := rfl
    have jump : MachStep subtractMach.ops.val tested label :=
      MachStep.jccTaken atJcc (by simp [flags, zero]) found
    have enterLabel : MachStep subtractMach.ops.val label body := MachStep.label
      (show subtractMach.ops.val[6]? = some (.Label 1#u32) by rfl)
    have sub : MachStep subtractMach.ops.val body last := by
      apply MachStep.aluRR (op := .Sub) (d := 0#u8) (s := 2#u8)
      · rfl
      · unfold BeamcProofs.Sim.IsGpr
        decide
      · unfold BeamcProofs.Sim.IsGpr
        decide
    refine ⟨last, stepQuiet enter0 (stepQuiet enter1 (stepQuiet compare (stepQuiet jump
      (stepQuiet enterLabel (stepQuiet sub (.refl _)))))), rfl, ?_⟩
    simp [last, body, label, tested, b, a, MState.set, MState.adv, MState.setFlags,
      MState.goto, zero]

private def subtractEntryStart : mach.Sel :=
  { subtractBlockStart with
    ops := alloc.vec.Vec.new _
    cold := alloc.vec.Vec.new _
    save_off := alloc.vec.Vec.from (List.replicate 64 (-1)#i32) (by simp; scalar_tac) }

private theorem subtractEntryInit :
    selectFunctionInit subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
      (Slice.from [true] (by scalar_tac)) false =
      ok (subtractEntryStart, subtractLive, subtractSafepointRows, alloc.vec.Vec.new _) := by
  have low : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      subtractProgram.functions 0#usize = ok ⟨subtractFunc, alloc.vec.Vec.new _⟩ :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  simp only [selectFunctionInit, low, bind_ok, subtractLiveRun, subtractWebsRun, allocateSubtract,
    subtractPlanRun]
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private def subtractGrowCheck : List mach.MachOp :=
  stackGrowCheck mach.X86_REGS (-40)#i32 4#u32 5#u32

private def subtractGrowCold : List mach.MachOp :=
  [.Label 4#u32, .GrowStack 8#u32, .Jmp 5#u32]

private def subtractEntryLabelled : mach.Sel :=
  { subtractEntryStart with next_label := 4#u32 }

private def subtractEntryFast : mach.Sel :=
  { subtractEntryLabelled with propagate := 3#u32 }

private theorem subtractEntryLabel : mach.new_label subtractEntryStart = ok (3#u32, subtractEntryLabelled) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private theorem subtractEntryFastRun : mach.emit_entry_fast_return subtractEntryFast = ok subtractEntryFast := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

private def subtractPrologue : mach.Sel :=
  { subtractEntryFast with
    ops := fixtureVec (subtractGrowCheck ++ [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8])
      (by change 8 ≤ Usize.max; scalar_tac)
    cold := fixtureVec subtractGrowCold (by change 3 ≤ Usize.max; scalar_tac)
    next_label := 6#u32 }

private theorem subtractPrologueRun :
    mach.emit_function_prologue subtractEntryStart = ok (.Ok 0#usize, subtractPrologue) := by
  fixture_run

private theorem subtractPrologueRows : subtractPrologue.ops.val =
    subtractGrowCheck ++ [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8] := rfl

private def subtractEntrySelected : mach.Sel :=
  { subtractPrologue with
    ops := fixtureVec (subtractGrowCheck ++ subtractBlockCode)
      (by change 18 ≤ Usize.max; scalar_tac)
    det := subtractLastBlockLive
    cur_b := 1#usize
    cur_k := 1#usize }

private theorem subtractEntrySelectRun :
    mach.select_function_blocks subtractPrologue subtractLive subtractSafepointRows 0#usize =
      ok (.Ok subtractEntrySelected) := by fixture_run

private theorem subtractEntryRawRows : subtractEntrySelected.ops.val =
    subtractGrowCheck ++ subtractBlockCode := rfl

private theorem subtractEntryColdRows : subtractEntrySelected.cold.val = subtractGrowCold := rfl

private theorem subtractOmitStack :
    omitStackGrowth 8#u32 subtractEntrySelected.ops subtractEntrySelected.cold = ok true := by
  fixture_run

private def subtractMerged : alloc.vec.Vec mach.MachOp :=
  fixtureVec subtractBlockCode (by change 13 ≤ Usize.max; scalar_tac)

private theorem subtractMergedRun :
    mach.merge_function_ops 8#u32 0#usize subtractEntrySelected.ops subtractEntrySelected.cold =
      ok subtractMerged := by fixture_run

open BeamcProofs.Sim (effOp)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

private def subtractCopyOps : List mach.MachOp := [.MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8]

private def subtractNormalizedPrelude : List mach.MachOp := [.FrameEnter 8#u32] ++ subtractCopyOps

private def subtractBody := subtractBlockCode.drop 3

private theorem subtractBodyTargets : BodyTargets subtractBlockCode 3 := by
  intro pc k label inside jump hit
  have beforeEnd : pc < subtractBlockCode.length := by
    rcases jump with read | ⟨_, read⟩ <;> exact (List.getElem?_eq_some_iff.mp read).choose
  change pc < 13 at beforeEnd
  interval_cases pc <;> rcases jump with read | ⟨_, read⟩ <;>
    simp [subtractBlockCode] at read
  have labelAt : label = 1#u32 := read.2.symm
  rw [labelAt] at hit
  rcases subtractBlockLabels hit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
  · contradiction
  · contradiction
  · decide

private theorem subtractRawTargets :
    BodyTargets subtractEntrySelected.ops.val subtractPrologue.ops.val.length := by
  rw [subtractEntryRawRows, subtractPrologueRows]
  have n : subtractGrowCheck.length = 5 := rfl
  intro pc k label inside jump hit
  have beforeEnd : pc < (subtractGrowCheck ++ subtractBlockCode).length := by
    rcases jump with read | ⟨_, read⟩ <;> exact (List.getElem?_eq_some_iff.mp read).choose
  change 8 ≤ pc at inside
  change pc < 18 at beforeEnd
  interval_cases pc <;> rcases jump with read | ⟨_, read⟩ <;>
    simp [subtractGrowCheck, stackGrowCheck, subtractBlockCode] at read
  have labelAt : label = 1#u32 := read.2.symm
  rw [labelAt] at hit
  have afterGrow : 5 ≤ k := by
    by_contra! early
    interval_cases k <;> simp [LabelAt, subtractGrowCheck, stackGrowCheck, subtractBlockCode] at hit
  rw [LabelAt, List.getElem?_append_right (by simpa only [n] using afterGrow)] at hit
  rcases subtractBlockLabels hit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨nine, _⟩
  · contradiction
  · contradiction
  · change 8 ≤ k
    rw [n] at nine
    omega

private theorem subtractRawReturn (m : MState) (atBlock : m.pc = subtractPrologue.ops.val.length) :
    ∃ last, Star (machLTS subtractEntrySelected.ops.val) m [] last ∧
      subtractEntrySelected.ops.val[last.pc]? = some (.FrameExit 8#u32) ∧
      subtractEntrySelected.ops.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 1 = 0#64 then m.regs 0 else m.regs 0 - m.regs 2 := by
  let ready := m.goto 3
  obtain ⟨selected, last, selectedAt, _, trace, exitAt, retAt, value⟩ :=
    subtract_if_blocks_return ready rfl
  have writes := subtractBlockCodeRun
  change (do
    let selected ← mach.select_function_blocks subtractBlockStart subtractLive subtractSafepointRows 0#usize
    match selected with
    | .Ok out => ok (some out.ops.val)
    | .Err _ => ok none) = ok (some subtractBlockCode) at writes
  rw [selectedAt, bind_ok] at writes
  have code : selected.ops.val = subtractBlockCode := Option.some.inj (Result.ok_injective writes)
  rw [code] at trace exitAt retAt
  have oldRows : subtractBlockCode = subtractNormalizedPrelude ++ subtractBody := rfl
  have actualRows : subtractEntrySelected.ops.val = subtractPrologue.ops.val ++ subtractBody ++ [] := by
    rw [subtractEntryRawRows, subtractPrologueRows, List.append_nil, oldRows]
    rfl
  obtain ⟨steps, inBody⟩ := relocate_mach_trace oldRows actualRows subtractBodyTargets trace (by change 3 ≤ 3; decide)
  have same : relocatePC subtractNormalizedPrelude.length subtractPrologue.ops.val.length ready = m := by
    cases m
    simp [ready, relocatePC, MState.goto, subtractNormalizedPrelude, subtractCopyOps] at atBlock ⊢
    exact atBlock.symm
  rw [same] at steps
  refine ⟨relocatePC subtractNormalizedPrelude.length subtractPrologue.ops.val.length last,
    steps, merge_suffix_lookup oldRows actualRows inBody exitAt, ?_, value⟩
  have increment : last.pc + 1 - subtractNormalizedPrelude.length + subtractPrologue.ops.val.length =
      last.pc - subtractNormalizedPrelude.length + subtractPrologue.ops.val.length + 1 := by omega
  simpa only [relocatePC, MState.goto, increment] using
    merge_suffix_lookup oldRows actualRows (by omega : subtractNormalizedPrelude.length ≤ last.pc + 1) retAt

/-- The general entry theorem runs the actual three-block selection from the
    incoming argument registers through either return path. -/
theorem subtract_if_merged_from_entry (m : MState) (entry : m.pc = 0) :
    mach.emit_function_prologue subtractEntryStart = ok (.Ok 0#usize, subtractPrologue) ∧
    mach.select_function_blocks subtractPrologue subtractLive subtractSafepointRows 0#usize =
      ok (.Ok subtractEntrySelected) ∧
    mach.merge_function_ops 8#u32 0#usize subtractEntrySelected.ops subtractEntrySelected.cold =
      ok subtractMerged ∧
    ∃ last, Star (functionLTS .LinuxX86_64 4#u8 subtractMerged.val) m [] last ∧
      subtractMerged.val[last.pc]? = some (.FrameExit 8#u32) ∧
      subtractMerged.val[last.pc + 1]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  refine ⟨subtractPrologueRun, subtractEntrySelectRun, subtractMergedRun, ?_⟩
  have rows : subtractPrologue.ops.val = subtractEntryFast.ops.val ++ subtractGrowCheck ++
      [.FrameEnter subtractEntryStart.frame] ++ subtractCopyOps := subtractPrologueRows
  have hotRows : subtractEntrySelected.ops.val = subtractPrologue.ops.val ++ subtractBody := by
    rw [subtractEntryRawRows, subtractPrologueRows]
    rfl
  have coldSize : 3 ≤ subtractEntrySelected.cold.val.length := by rw [subtractEntryColdRows]; decide
  have copies : ∀ op ∈ subtractCopyOps, MoveExecutable op := by
    intro op member
    simp [subtractCopyOps] at member
    rcases member with rfl | rfl <;>
      exact ⟨Or.inl (by unfold BeamcProofs.Sim.IsGpr; decide),
        Or.inl (by unfold BeamcProofs.Sim.IsGpr; decide)⟩
  have stackReg : subtractEntryStart.ri.sp = 4#u8 := by
    simp [subtractEntryStart, subtractBlockStart, answerBlockSel, mach.X86_REGS]
  rw [← stackReg]
  change ∃ last, Star (functionLTS subtractEntryStart.target subtractEntryStart.ri.sp subtractMerged.val)
    m [] last ∧ subtractMerged.val[last.pc]? = some (.FrameExit 8#u32) ∧
    subtractMerged.val[last.pc + 1]? = some .Ret ∧
    last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2
  refine select_function_entry_refines (Q := fun state =>
    state.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2)
    (returnFrame := 8#u32) subtractEntryLabel subtractEntryFastRun rfl subtractPrologueRun
    subtractEntrySelectRun subtractMergedRun subtractOmitStack rows
    (by rw [mach.MAX_FRAME_BYTES]; decide) rfl coldSize hotRows
    subtractRawTargets entry trivial copies ?_ ?_
  · intro ready readyPC initial _
    obtain ⟨last, trace, exitAt, retAt, value⟩ := subtractRawReturn ready readyPC
    have registers := congrArg MState.regs initial
    change ready.regs = _ at registers
    refine ⟨last, trace, exitAt, retAt, ?_⟩
    rw [value, registers]
    simp [subtractEntryStart, subtractBlockStart, answerBlockSel, mach.X86_REGS,
      fragmentState, subtractEntryFast, subtractEntryLabelled, frameEffect, subtractCopyOps,
      applyMoveOps, effOp, MState.goto, MState.adv, MState.set, MState.setFlags]
  · intro state a b related
    exact related

private theorem subtractMergedRows : subtractMerged.val = subtractBlockCode := rfl

section

attribute [local cbv_opaque] mach.emit_function_prologue mach.select_function_blocks

/-- The extracted production selector emits both arms and the
    validated allocation after register targeting and peephole cleanup. -/
theorem select_subtract_if :
    mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
      (Slice.from [true] (by scalar_tac)) false = ok (.Ok subtractMach) := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
      subtractProgram.functions 0#usize = ok ⟨subtractFunc, alloc.vec.Vec.new _⟩ :=
    BeamcProofs.Sim.vec_index_at _ _ _ rfl
  simp only [mach.select_function, read, bind_ok, subtractLiveRun, subtractWebsRun, allocateSubtract,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases System.Platform.numBits_eq with h | h
  all_goals
    have prologue := subtractPrologueRun
    have blocks := subtractEntrySelectRun
    conv_lhs at prologue => cbv
    conv_lhs at blocks => cbv
    conv_lhs => cbv
    simp only [prologue, bind_tc_eq, bind_ok]
    conv_lhs => cbv
    simp only [blocks, bind_tc_eq, bind_ok]
    (conv_lhs => cbv) <;> (first | rfl | (conv_rhs => cbv))

end

/-- End-to-end witness using the actual selected Mach program. -/
theorem subtract_if_selected_returns (m : MState) (entry : m.pc = 0) :
    ∃ (out : mach.PhysMachFunction) (last : MState),
      mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
        (Slice.from [true] (by scalar_tac)) false = ok (.Ok out) ∧
      Star (machLTS out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  obtain ⟨last, trace, retAt, value⟩ := subtract_if_returns m entry
  exact ⟨subtractMach, last, select_subtract_if, trace, retAt, value⟩

/-- The final, peepholed production function starts at PC zero and reaches
either of its ABI returns with the source-level result. -/
theorem subtract_if_selected_from_entry (m : MState) (entry : m.pc = 0) :
    mach.select_function subtractProgram 0#usize .LinuxX86_64 subtractWitnesses
      (Slice.from [true] (by scalar_tac)) false = ok (.Ok subtractMach) ∧
    ∃ last, Star (functionLTS .LinuxX86_64 4#u8 subtractMach.ops.val) m [] last ∧
      subtractMach.ops.val[last.pc]? = some .Ret ∧
      last.regs 0 = if m.regs 7 = 0#64 then m.regs 6 else m.regs 6 - m.regs 2 := by
  obtain ⟨last, trace, retAt, value⟩ := subtract_if_returns m entry
  exact ⟨select_subtract_if, last, local_function_trace trace, retAt, value⟩

end

end BeamcProofs.Mach.SelectRefinement
